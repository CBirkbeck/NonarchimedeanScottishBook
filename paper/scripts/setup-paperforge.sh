#!/usr/bin/env bash
set -euo pipefail
paper_root="$(cd "$(dirname "$0")/.." && pwd)"
tool_root="$paper_root/.tools/paperforge"
tool_commit=e6affebffbcc5eb05f17cc3ba57cdf3ff5c618ad
mkdir -p "$paper_root/.tools"
if [[ ! -d "$tool_root/.git" ]]; then
  git clone https://github.com/roed-math/paperforge.git "$tool_root"
fi
git -C "$tool_root" checkout --detach "$tool_commit"
if git -C "$tool_root" apply --reverse --check "$paper_root/patches/paperforge-compatibility.patch" 2>/dev/null; then
  echo 'Question 7 compatibility patch is already applied.'
else
  git -C "$tool_root" apply --check "$paper_root/patches/paperforge-compatibility.patch"
  git -C "$tool_root" apply "$paper_root/patches/paperforge-compatibility.patch"
fi
if [[ ! -x "$paper_root/.paperforge-venv/bin/python" ]]; then
  python3 -m venv "$paper_root/.paperforge-venv"
fi
"$paper_root/.paperforge-venv/bin/python" -m pip install \
  -r "$paper_root/requirements.txt" -e "$tool_root" -e "$tool_root/validators"
export PATH="$paper_root/.paperforge-venv/bin:$PATH"
npm ci --prefix "$paper_root/scripts/web-vendor" --ignore-scripts --no-audit --no-fund
paperforge doctor "$paper_root"
