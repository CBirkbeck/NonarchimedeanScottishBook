#!/usr/bin/env python3
"""Generate Paper Forge's inline Lean registry and archival source pages."""
from __future__ import annotations
import argparse
import html
import json
import subprocess
import tomllib
from pathlib import Path
from urllib.parse import quote
from knowl_extract import declaration_at, declaration_block, body_marker, slug_for

REPO = "https://github.com/CBirkbeck/NonarchimedeanScottishBook"
PROJECT = "NonarchimedeanScottishBook"
LAYOUT_REF = "main"  # Challenge and Solution links follow the current version

def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("instance", nargs="?", type=Path,
                        default=Path(__file__).resolve().parents[1])
    args = parser.parse_args()
    root = args.instance.resolve()
    config = tomllib.loads((root / "paper.toml").read_text())
    formalization = (root / config["formalizations"]["primary"]["root"]).resolve()
    repo = Path(subprocess.check_output(
        ["git", "-C", str(formalization), "rev-parse", "--show-toplevel"], text=True).strip())
    prefix = formalization.relative_to(repo).as_posix()
    declmap = json.loads((root / "crosswalk/lean-decl-map.json").read_text())
    entries = {e["decl"]: e for records in declmap.values() for e in records}
    pages = root / "web-assets/lean" / PROJECT / "declarations"
    pages.mkdir(parents=True, exist_ok=True)
    registry = {}
    expected = set()
    for decl, entry in entries.items():
        commit = entry["commit"]
        path = (Path(prefix) / entry["file"]).as_posix()
        source = subprocess.check_output(
            ["git", "-C", str(repo), "show", f"{commit}:{path}"], text=True)
        start, line_index, kind, written_name = declaration_at(source, decl, entry.get("line"))
        block = declaration_block(source, start, line_index)
        marker = body_marker(block, written_name)
        if marker is not None:
            block = block[:marker].rstrip()
        first_line = line_index + 1
        source_url = f"{REPO}/blob/{commit}/{quote(path, safe='/')}#L{first_line}"
        q = entry["question"]
        challenge = f"{REPO}/blob/{LAYOUT_REF}/LocalPerfectoid/Questions/Q{q:02d}/Challenge.lean"
        solution = f"{REPO}/blob/{LAYOUT_REF}/LocalPerfectoid/Questions/Q{q:02d}/Solution.lean"
        links = (f'<a href="{source_url}">Theorem in the source file</a> · '
                 f'<a href="{challenge}">Question {q} challenge</a> · '
                 f'<a href="{solution}">Question {q} solution</a>')
        content = (f'<div class="lean-knowl-head"><span class="lean-decl-kind">{kind}</span> '
                   f'<code>{html.escape(decl)}</code></div>'
                   + (f'<p>{html.escape(entry["scope_note"])}</p>' if entry.get("scope_note") else '')
                   +
                   f'<pre class="lean-source"><code class="language-lean">{html.escape(block)}</code></pre>'
                   f'<p class="lean-source-meta">{html.escape(path)}:{first_line} · '
                   f'commit {commit[:12]}</p><p>{links}</p>')
        slug = slug_for(decl)
        registry[decl] = {"html": content,
                          "href": f"./lean/{PROJECT}/declarations/{slug}"}
        standalone = ('<!doctype html><html lang="en"><meta charset="utf-8">'
                      '<meta name="viewport" content="width=device-width, initial-scale=1">'
                      f'<title>{html.escape(decl)} · Lean source</title>'
                      '<style>body{max-width:70rem;margin:2rem auto;padding:0 1rem;'
                      'font:16px/1.6 system-ui,sans-serif}pre{overflow:auto;background:#f4f6f8;'
                      'padding:1rem}code{font-family:ui-monospace,monospace}'
                      'a{color:#176b43}.lean-source-meta{font-size:.85rem;color:#52606d}</style>'
                      '<nav><a href="../../../paper.html">Return to the paper</a></nav>'
                      + content + '<p>The theorem statement is copied from the commit shown '
                      'above. The challenge and solution links lead to the current version of the repository.</p></html>')
        (pages / slug).write_text(standalone)
        expected.add(slug)
    for path in pages.glob("*.html"):
        if path.name not in expected:
            path.unlink()
    registry_path = root / "web-assets" / f"lean-knowls-{PROJECT}.js"
    registry_path.write_text('// Generated from the reviewed pinned declaration map.\n'
        'window.PAPERFORGE_LEAN_KNOWLS = Object.assign(window.PAPERFORGE_LEAN_KNOWLS || {},\n'
        + json.dumps(registry, ensure_ascii=False, indent=2) + '\n);\n')
    print(f"Lean knowls: {len(registry)} pinned declarations; {len(expected)} archival pages")

if __name__ == "__main__":
    main()
