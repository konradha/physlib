#!/usr/bin/env bash
# Run from the isolated branch checkout. Pass the module and fully qualified
# from-that-module declarations to audit; run once per module for its axiom log.
set -euo pipefail
module=$1; shift
scratch=$(mktemp -d); trap 'rm -rf -- "$scratch"' EXIT
lake build -KCI --iofail "$module"
file=${module//./\/}.lean
scripts/lint/required/lint-style.py "$file"
if grep -nE '\b(sorry|admit|axiom|native_decide)\b' "$file"; then exit 1; fi
{
  printf 'import %s\n' "$module"
  for decl in "$@"; do printf '#check @%s\n#print axioms %s\n' "$decl" "$decl"; done
} > "$scratch/audit.lean"
lake env lean "$scratch/audit.lean" | tee "$scratch/audit.log"
python3 - "$scratch/audit.log" "$#" <<'PY'
import re,sys
text=open(sys.argv[1]).read()
if len(re.findall(r'(?:depends on axioms|does not depend on any axioms)',text))!=int(sys.argv[2]):
    raise SystemExit('Missing #print axioms output')
for deps in re.findall(r'depends on axioms:\s*\[([^]]*)\]',text):
    forbidden=set(x.strip() for x in deps.split(','))-{'propext','Classical.choice','Quot.sound'}
    if forbidden: raise SystemExit(f'Unexpected axioms: {forbidden}')
PY
