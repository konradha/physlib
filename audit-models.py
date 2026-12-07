#!/usr/bin/env python3
"""Print MODEL-AXIOMS.md to stdout. Requires already-built integration modules.

Usage: PHYSLIB_ROOT=/path/to/physlib python3 audit-models.py > MODEL-AXIOMS.md
Use --witnesses to audit the separate external counterexamples instead.
An unsuccessful run writes no partial report to stdout. Diagnostics go to stderr.
"""
from collections import defaultdict
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import sys

BASE = 'd0fd66544a9d230412656f15c2f90395c37bba67'
HERE = Path(__file__).resolve().parent
ROOT = Path(os.environ.get('PHYSLIB_ROOT', HERE.parent/'physlib-models')).resolve()
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
EXTRA = 'CanonicalEnsemble.ofFiniteEnergy'
FORBIDDEN = re.compile(r'\b(?:sorry|admit|axiom|native_decide|sorryAx)\b')
PATHSPEC = 'Physlib/**/*.lean'


def run(cmd, data=None):
    p = subprocess.run(cmd, input=data, text=True, cwd=ROOT, stdout=subprocess.PIPE,
                       stderr=subprocess.PIPE)
    if p.stderr:
        print(p.stderr, file=sys.stderr, end='')
    if p.returncode:
        raise SystemExit(f'{cmd} failed ({p.returncode})\n{p.stdout}')
    return p.stdout


def git(*args):
    return run(['git', *args])


def lean(code):
    return run(['lake', 'env', 'lean', '--stdin'], code)


def paths(*args):
    return set(filter(None, git(*args, '-z', '--', PATHSPEC).split('\0')))


def check_axioms(text, expected, context):
    results = re.findall(r"^'([^\n]+)' (?:does not depend on any axioms|"
                         r"depends on axioms:\s*\[([^]]*)\])", text, re.M)
    if [name for name, _ in results] != expected:
        raise SystemExit(f'missing or out-of-order axiom results in {context}: {results!r}')
    for name, axioms in results:
        unexpected = {a.strip() for a in axioms.split(',') if a.strip()} - ALLOWED
        if unexpected:
            raise SystemExit(f'{name}: forbidden axioms {sorted(unexpected)}')


def witnesses():
    report = ['# External counterexample audit\n\n',
              'Reproduce with `python3 audit-models.py --witnesses`. The following ',
              'is verbatim Lean output from appending `#check @name` and `#print axioms name` ',
              'to each named witness source. These are not library modules.\n']
    for filename, names in [
            ('RoundedAcceptance.lean', ['RoundedAcceptance.energy_state_sub',
                                        'RoundedAcceptance.cutoff_zero',
                                        'RoundedAcceptance.not_invariant']),
            ('NHTriangle.lean', ['NHTriangle.witness'])]:
        data = (HERE/filename).read_bytes()
        code = data.decode()
        if match := FORBIDDEN.search(code):
            raise SystemExit(f'{filename}: forbidden token {match[0]!r}')
        text = lean(code + '\n' + ''.join(f'#check @{n}\n#print axioms {n}\n' for n in names))
        check_axioms(text, names, filename)
        report.extend([f'\n## `{filename}`\n\nSource SHA-256 `{sha256(data).hexdigest()}`.\n\n',
                       '```text\n', text, '```\n'])
    sys.stdout.write(''.join(report))


def main():
    added = paths('diff', '--name-only', '--diff-filter=A', BASE) | paths(
        'ls-files', '--others', '--exclude-standard')
    changed = paths('diff', '--name-only', '--diff-filter=M', BASE)
    sources = {p[:-5].replace('/', '.'): p for p in sorted(added | changed)}
    # Refuse a partial earlier review checkout: the complete integration slice
    # includes all three models, the tagged kernels, NH cache and replica moves.
    leaves = {m.rsplit('.', 1)[-1] for m in sources}
    required = {'EdwardsAndersonSweep', 'BiroliMezardTaggedMoves', 'NishikawaHukushimaCache',
                'NishikawaHukushimaMoves', 'ReplicaExchange', 'ConditionalProposal',
                'UniformProposal', 'FiniteReversible', 'Finite', 'PeriodicCubicShell',
                'NishikawaHukushimaNearPair', 'BiroliMezardLegality', 'BiroliMezardTags'}
    if missing := required - leaves:
        raise SystemExit(f'incomplete integration checkout, missing {sorted(missing)}')

    digests, line_ranges, public_proofs = {}, {}, {}
    for mod, path in sources.items():
        data = (ROOT/path).read_bytes()
        digests[mod] = sha256(data).hexdigest()
        for n, line in enumerate(data.decode().splitlines(), start=1):
            if match := FORBIDDEN.search(line):
                raise SystemExit(f'{path}:{n}: forbidden token {match[0]!r}')
        if path in changed:
            patch = git('diff', '--unified=0', BASE, '--', path)
            line_ranges[mod] = [(int(n), int(n)+int(length or 1)) for n, length in
                                re.findall(r'^@@ -\d+(?:,\d+)? \+(\d+)(?:,(\d+))? @@', patch, re.M)]
        # Cross-check source-written lemmas against the environment enumeration.
        # Unlike a loose text search this matches only declaration headers.
        header = r'^\s*(?:@\[[^]]*\]\s*)*(?:(?:public|protected|nonrec)\s+)*(?:lemma|theorem)\s+(\S+)'
        public_proofs[mod] = {n: m[1] for n, line in enumerate(data.decode().splitlines(), 1)
                              if (m := re.match(header, line)) and (mod not in line_ranges or
                                  any(a <= n < b for a,b in line_ranges[mod]))}

    # Do not silently inspect stale oleans or build unrelated targets.
    run(['lake', '--no-build', '-KCI', 'build', *(m+':olean' for m in sources)])
    imports = ''.join(f'import {m}\n' for m in sources)
    inspect = ('import Lean\n' + imports + 'open Lean Elab Command\nrun_cmd do\n'
               '  let env ← getEnv\n  for mod in #[' + ', '.join('`'+m for m in sources) + '''] do
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    for c in env.header.moduleData[idx.toNat]!.constants do
      if !isPrivateName c.name && !c.name.isInternal &&
          (c.isTheorem || c.name == `CanonicalEnsemble.ofFiniteEnergy) then
        let r ← findDeclarationRanges? c.name
        let line := (r.map (fun x => x.selectionRange.pos.line)).getD 0
        logInfo m!"DECL|{mod}|{line}|{c.name}"
''')
    declarations = defaultdict(list)
    for row in lean(inspect).splitlines():
        prefix, mod, num, decl = row.split('|')
        if prefix != 'DECL' or mod not in sources:
            raise SystemExit(f'unrecognized enumeration output: {row}')
        # Automatically generated equation/recursor helpers have no source
        # selection range. Every explicit public lemma must be accounted for below.
        if int(num) == 0 or (mod in line_ranges and
                             not any(a <= int(num) < b for a,b in line_ranges[mod])):
            continue
        declarations[mod].append((int(num), decl))
    names = [name for decls in declarations.values() for _,name in decls]
    for mod, proofs in public_proofs.items():
        for line, short in proofs.items():
            if not any(n == line and (name == short or name.endswith('.'+short))
                       for n,name in declarations[mod]):
                raise SystemExit(f'public lemma at {sources[mod]}:{line} not audited: {short}')
    nproofs = sum(map(len, public_proofs.values()))
    if not {EXTRA, 'CanonicalEnsemble.μProd_zeroEnergy_singleton'} <= set(names) or len(set(names)) != len(names):
        raise SystemExit('missing finite-ensemble declaration or nonunique declaration list')

    marker = 'BEGIN-MODEL-AUDIT|'
    audit = ['import Lean\n', imports, 'open Lean Elab Command\n']
    for mod in sources:
        audit.append(f'run_cmd logInfo "{marker}{mod}"\n')
        for _, name in sorted(declarations[mod]):
            audit.append(f'#check @{name}\n#print axioms {name}\n')
    blocks = lean(''.join(audit)).split(marker)
    if blocks[0].strip() or len(blocks) != 1+len(sources):
        raise SystemExit('missing module boundary in Lean output')

    version = run(['lake', 'env', 'lean', '--version']).strip()
    report = [f'# Integration proof audit\n\n`{version}`. Base `{BASE}`.\n\n',
              f'{len(sources)} modules; {nproofs} explicit public lemmas; {len(names)} declarations ',
              'audited in total. Nonprivate, noninternal source-located theorem constants ',
              '(including theorem-valued instances) in new modules are enumerated from Lean’s module ',
              'table. Each explicit public lemma header is independently matched by source location. For modified ',
              'baseline modules only changed declaration locations are included, plus the ',
              'new finite-energy constructor. Source files passed the forbidden-token scan; ',
              'Lake confirmed the imported artifacts were current. Only `propext`, ',
              '`Classical.choice`, and `Quot.sound` are permitted.\n\n',
              'Reproduce: `PHYSLIB_ROOT=/path/to/physlib python3 audit-models.py > MODEL-AXIOMS.md` ',
              'after building the integration modules with `lake build -KCI`. Each code block ',
              'is the verbatim output of `#check @name` and `#print axioms name`.\n']
    for block, mod in zip(blocks[1:], sources, strict=True):
        got, text = block.split('\n', 1)
        if got != mod:
            raise SystemExit(f'unexpected module {got}, expected {mod}')
        expected = [d for _, d in sorted(declarations[mod])]
        check_axioms(text, expected, mod)
        report.append(f'\n## `{mod}`\n\nSource SHA-256 `{digests[mod]}`; {len(expected)} declarations.\n\n')
        if expected:
            report.extend(['```text\n', text, '```\n'])
    sys.stdout.write(''.join(report))


if __name__ == '__main__':
    if sys.argv[1:] == ['--witnesses']:
        witnesses()
    elif not sys.argv[1:]:
        main()
    else:
        raise SystemExit('usage: audit-models.py [--witnesses]')
