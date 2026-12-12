#!/usr/bin/env bash
# Optional one-time preparation for an unpacked copy. Fetch exact revisions with shallow history.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
python3 - <<'PY'
from pathlib import Path
import json
import subprocess
manifest = json.loads(Path("lake-manifest.json").read_text())
base = Path(manifest["packagesDir"])
base.mkdir(parents=True, exist_ok=True)
for package in manifest["packages"]:
    root = base / package["name"]
    rev = package["rev"]
    def git(*args):
        subprocess.run(["git", *args], cwd=root, check=True)
    if not root.exists():
        print("Fetching", package["name"], rev, flush=True)
        root.mkdir()
        git("init", "-q")
        git("remote", "add", "origin", package["url"])
        git("fetch", "--depth=1", "origin", rev)
        git("checkout", "--detach", "-q", "FETCH_HEAD")
    current = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=root, text=True).strip()
    if current != rev:
        raise SystemExit(f"Existing {root} is at {current}, expected {rev}. Please use a fresh directory.")
PY
# Pass each module as a separate argument. Works on macOS Bash 3.
set --
while IFS= read -r name; do
  set -- "$@" "$name"
done < mathlib-imports.txt
lake exe cache get "$@"
