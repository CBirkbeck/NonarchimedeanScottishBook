#!/usr/bin/env python3
"""Record input/output hashes alongside Paper Forge provenance."""
from datetime import datetime, timezone
from pathlib import Path
import hashlib
import importlib.metadata
import json

root = Path(__file__).resolve().parents[1]
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
files = ["inputs/draft/main.tex", "paper.toml", "project.ptx",
         "crosswalk/lean-decl-map.json", "patches/paperforge-compatibility.patch",
         "output/pdf/nonarchimedean_scottish_book.pdf", "output/arxiv/main.pdf",
         "output/web/paper.html"]
data = {"built_utc": datetime.now(timezone.utc).isoformat(),
        "toolchain": json.loads((root / "toolchain-lock.json").read_text()),
        "installed_versions": {p: importlib.metadata.version(p)
                               for p in ["paperforge", "pretext", "lxml"]},
        "sha256": {f: digest(root / f) for f in files if (root / f).is_file()}}
(root / "output/reproducibility.json").write_text(json.dumps(data, indent=2) + "\n")
print("Wrote output/reproducibility.json")
