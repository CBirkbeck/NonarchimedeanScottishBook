#!/usr/bin/env bash
# Replay the theorem roots listed in nanoda.json and their dependencies.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
proof="$(mktemp "${TMPDIR:-/tmp}/scottish-book.XXXXXXXX")"
trap 'rm -f "$proof"' EXIT
set --
while IFS= read -r name; do
  set -- "$@" "$name"
done < <(python3 -c 'import json; print(*json.load(open("nanoda.json"))["pp_declars"],sep="\n")')
test "$#" -gt 0
lake env leanexport LocalPerfectoid -- "$@" >"$proof"
tools="$(lake env lean --print-prefix)/bin"
"$tools/nanoda_bin" nanoda.json <"$proof"
"$tools/leanchecker-paranoid" --from-export "$proof"
