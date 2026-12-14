#!/usr/bin/env bash
# Read the pinned submodule without updating or recursively walking submodules.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd -P)"
upstream="$here/upstream"
mode="${1:-audit}"
case "$mode" in
  audit|--check-pin|--certify) ;;
  *) printf 'Usage: %s [--check-pin | --certify]\n' "$0" >&2; exit 2 ;;
esac
[[ $# -le 1 ]] || exit 2

fail() { printf 'Problem 7 audit failed. %s\n' "$*" >&2; exit 1; }
read_git() { git --no-optional-locks -c submodule.recurse=false "$@"; }
expected="$(cat "$here/REVISION")"
[[ "$expected" =~ ^[0-9a-f]{40}$ ]] || fail 'Invalid REVISION.'
[[ -e "$upstream/.git" ]] || fail 'Initialise the LocalPerfectoid/Questions/Q07/upstream submodule as described in README.md.'
repo_root="$(read_git -C "$here" rev-parse --show-toplevel)"
gitlink="LocalPerfectoid/Questions/Q07/upstream"
entry="$(read_git -C "$repo_root" ls-tree HEAD -- "$gitlink")"
[[ "$entry" == "160000 commit $expected"$'\t'"$gitlink" ]] ||
  fail 'The committed gitlink and REVISION differ.'
cd "$upstream"
check_source() {
  local actual changes
  actual="$(read_git rev-parse --verify HEAD)"
  [[ "$actual" == "$expected" ]] || fail "Expected $expected, found $actual."
  changes="$(read_git status --porcelain --untracked-files=normal --ignore-submodules=all)"
  [[ -z "$changes" ]] || fail "The upstream checkout has local changes. $changes"
}
check_source
CHALLENGE_WRAPPER="$here/Challenge.lean" CHALLENGE_UPSTREAM="$upstream/Challenge.lean" python3 - <<'PY'
import os
from pathlib import Path

visible = Path(os.environ["CHALLENGE_WRAPPER"]).read_bytes()
source = Path(os.environ["CHALLENGE_UPSTREAM"]).read_bytes()
marker = b"-- BEGIN PINNED UPSTREAM CHALLENGE\n"
if visible.count(marker) != 1 or visible.split(marker, 1)[1] != source:
    raise SystemExit("Problem 7 audit failed. The visible challenge differs from the pinned upstream challenge.")
print("Problem 7 visible challenge matches the pinned upstream source.")
PY
toolchain="$(cat lean-toolchain)"
[[ "$toolchain" == leanprover/lean4:v4.33.0 ]] || fail "Unexpected toolchain $toolchain."
printf 'Problem 7 source %s, toolchain %s\n' "$expected" "$toolchain"
[[ "$mode" != --check-pin ]] || exit 0

# Elan uses the pinned release even if the parent project's toolchain is active.
export ELAN_TOOLCHAIN="$toolchain"
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT
version="$(lean --version)"
[[ "$version" == 'Lean (version 4.33.0,'* ]] || fail "Wrong Lean executable. $version"
python3 scripts/gen-defs.py --check
lake exe cache get
check_source
version="$(lake env lean --version)"
[[ "$version" == 'Lean (version 4.33.0,'* ]] || fail "Wrong Lake environment. $version"

# Refuse a checkout whose actual dependencies have drifted from the pinned manifest.
python3 - <<'PY'
import json
from pathlib import Path
import subprocess

manifest = json.loads(Path("lake-manifest.json").read_text())
for item in manifest["packages"]:
    package = Path(manifest["packagesDir"]) / item["name"]
    cmd = ["git", "--no-optional-locks", "-c", "submodule.recurse=false", "-C", str(package)]
    head = subprocess.check_output(cmd + ["rev-parse", "HEAD"], text=True).strip()
    if head != item["rev"]:
        raise SystemExit(f"{package} expected {item['rev']}, found {head}")
    subprocess.run(cmd + ["diff", "--quiet", "--ignore-submodules=all", "HEAD", "--"], check=True)
    print(item["name"], head)
PY

lake build
if [[ "$mode" == --certify ]]; then
  # Upstream builds the statement module before the corresponding proof module.
  for config in comparator.json 'Adic spaces/Comparator/comparator-config.json' \
      'Adic spaces/Comparator/wp-config.json'; do
    CONFIG="$config" bash scripts/certify.sh
  done
fi

# The default build excludes the three solution modules. Import only these,
# never the same-named statement templates in the three challenge modules.
lake build '«Adic spaces».Comparator.Solution' '«Adic spaces».Comparator.WPSolution' Solution
lake env lean --stdin < "$here/Solution.lean"
lake env lean --stdin < "$here/Audit.lean"
check_source
printf 'Problem 7 audit passed at %s.\n' "$expected"
