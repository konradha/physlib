import Lean
import Physlib

/-! Read *old* public interface objects, check their declarations in the imported *new*
Physlib. `BASELINE_OLEANS` is the old checkout's `.lake/build/lib/lean`; `MODEL_MODULES`
is a newline-separated list of dotted modules. First run in the old checkout with
`EXPORT_MODEL_INTERFACE=1` to write `MODEL_MANIFEST`, then in the new checkout without that flag.
The old environment alone determines which names count. Use the same Lean release in both. -/

open Lean Elab Command Meta

-- Old source-level names must still work in named applications. An old hygienic or anonymous
-- binder was positional; giving it a public name does not break callers. Binder modes must match.
private def compatibleBinders : Expr → Expr → Bool
  | .mdata _ e, f => compatibleBinders e f
  | e, .mdata _ f => compatibleBinders e f
  | .forallE a _ e i, .forallE b _ f j =>
    i == j && (a.isAnonymous || a.hasMacroScopes || a == b) && compatibleBinders e f
  | .forallE .., _ | _, .forallE .. => false
  | _, _ => true

-- Match compilation can add nested helpers; neither they nor their parents are source APIs.
private def underMatcher (env : Environment) : Name → Bool
  | .anonymous => false
  | n@(.str p _) | n@(.num p _) => Meta.isMatcherCore env n || underMatcher env p

run_cmd do
  let some root ← IO.getEnv "BASELINE_OLEANS" | throwError "set BASELINE_OLEANS"
  let some mods ← IO.getEnv "MODEL_MODULES" | throwError "set MODEL_MODULES"
  let some manifest ← IO.getEnv "MODEL_MANIFEST" | throwError "set MODEL_MANIFEST"
  let exportNames := (← IO.getEnv "EXPORT_MODEL_INTERFACE") == some "1"
  let names : Std.HashSet String ← if exportNames then pure {} else do
    let lines := (← IO.FS.readFile manifest).splitOn "\n"
    pure (Std.HashSet.ofList (lines.filter (!·.isEmpty)))
  let mut found : Array String := #[]
  let mut checked := 0
  let mut modules := 0
  for mod in mods.splitOn "\n" do
    if mod.isEmpty then continue
    let file := System.FilePath.mk root / ((mod.replace "." "/") ++ ".olean")
    let (old, _) ← readModuleData file
    for c in old.constants do
      let key := s!"{mod}\t{c.name}"
      if exportNames then
        let env ← getEnv
        if isPrivateName c.name || c.name.isInternal || underMatcher env c.name then continue
        if c.isTheorem && (Meta.declFromEqLikeName env c.name).isSome then continue
        found := found.push key
      else if !names.contains key then continue
      -- Some congruence lemmas are realized on demand, exactly as with `#check name`.
      let n ← liftCoreM <| realizeGlobalConstNoOverload (mkIdent c.name)
      let new ← getConstInfo n
      let oldType := c.instantiateTypeLevelParams (new.levelParams.map Level.param)
      unless c.levelParams.length == new.levelParams.length && compatibleBinders oldType new.type &&
          (← liftTermElabM <| withTransparency .reducible <| isDefEq oldType new.type) do
        logError m!"public type or argument binders changed: {c.name}\nold: {oldType}\nnew: {new.type}"
        continue
      checked := checked + 1
    modules := modules + 1
  unless modules > 0 && checked > 0 do throwError "empty interface comparison"
  if exportNames then
    IO.FS.writeFile manifest (String.intercalate "\n" found.toList ++ "\n")
  else unless checked == names.size do throwError "matched {checked} of {names.size} baseline names"
  logInfo m!"Preserved types, binder modes and callable argument names: {checked} baseline declarations in {modules} modules."
