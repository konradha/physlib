#!/usr/bin/env bash
# Run from the proposed branch, with Physlib's pinned toolchain in PATH. Put logs outside the PR.
set -euo pipefail
logdir=${1:?pass an external log directory}
mkdir -p "$logdir"
failed=0
run() {
  local label=$1; shift
  printf '%s: ' "$label"
  if "$@" >"$logdir/$label.log" 2>&1; then echo PASS; else echo FAIL; tail -25 "$logdir/$label.log"; failed=1; fi
}
run build lake build
run alpha-build lake build PhyslibAlpha
run lint-all lake exe lint_all
run module-doc lake exe module_doc_lint
run auxiliary lake exe auxillary_script_test
run style scripts/lint/required/lint-style.sh
exit "$failed"
