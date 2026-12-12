#!/usr/bin/env bash
# After verify.sh, export the six final theorems and their transitive dependencies.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
proof="$(mktemp "${TMPDIR:-/tmp}/localperfectoid.XXXXXXXX")"
trap 'rm -f "$proof"' EXIT
lake env leanexport LocalPerfectoid -- LocalPerfectoid.solution LocalPerfectoid.solution_two \
  LocalPerfectoid.ScottishBook.uniform_counterexample LocalPerfectoid.ScottishBook.uniform_counterexample_two \
  LocalPerfectoid.ScottishBook.problem28 LocalPerfectoid.ScottishBook.problem28_two >"$proof"
tools="$(lake env lean --print-prefix)/bin"
"$tools/nanoda_bin" nanoda.json <"$proof"
"$tools/leanchecker-paranoid" --from-export "$proof"
