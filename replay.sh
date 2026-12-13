#!/usr/bin/env bash
# Replay all sets of theorem roots, reusing the temporary file between batches.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
proof="$(mktemp "${TMPDIR:-/tmp}/scottish-book.XXXXXXXX")"
trap 'rm -f "$proof"' EXIT
tools="$(lake env lean --print-prefix)/bin"
for config in nanoda.json supplement.json problem32.json tame.json uniform.json problem9.json problem11.json problem26.json problem5.json problem37.json parts16-20.json traces-stalks.json intrinsic18.json towers.json fields-witt.json open-problems.json components.json; do
  printf 'Replaying %s\n' "$config"
  set --
  while IFS= read -r name; do
    set -- "$@" "$name"
  done < <(python3 -c 'import json,sys; print(*json.load(open(sys.argv[1]))["pp_declars"],sep="\n")' "$config")
  test "$#" -gt 0
  lake env leanexport LocalPerfectoid -- "$@" >"$proof"
  "$tools/nanoda_bin" "$config" <"$proof"
  "$tools/leanchecker-paranoid" --from-export "$proof"
done
