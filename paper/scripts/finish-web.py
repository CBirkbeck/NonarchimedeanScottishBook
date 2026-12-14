#!/usr/bin/env python3
"""Install archival source pages and a content-addressed UI bundle."""
from pathlib import Path
import hashlib
import re
import shutil

root = Path(__file__).resolve().parents[1]
web = root / "output/web"
modules = root / "scripts/web-vendor/node_modules"
if not modules.is_dir():
    raise SystemExit("Run npm ci --prefix scripts/web-vendor --ignore-scripts before building the portable web edition.")
vendor = web / "_static/vendor"
vendor.mkdir(parents=True, exist_ok=True)
mathjax = vendor / "mathjax"
mathjax.mkdir(exist_ok=True)
for name in ("tex-mml-chtml.js", "LICENSE", "package.json"):
    shutil.copy2(modules / "mathjax" / name, mathjax / name)
for name in ("input", "output", "ui", "a11y", "sre"):
    shutil.copytree(modules / "mathjax" / name, mathjax / name, dirs_exist_ok=True)
font = vendor / "mathjax-newcm"
font.mkdir(exist_ok=True)
for name in ("chtml.js", "package.json"):
    shutil.copy2(modules / "@mathjax/mathjax-newcm-font" / name, font / name)
shutil.copytree(modules / "@mathjax/mathjax-newcm-font/chtml", font / "chtml", dirs_exist_ok=True)
shutil.copy2(modules / "lunr/lunr.min.js", vendor / "lunr.min.js")
shutil.copy2(modules / "lunr/LICENSE", vendor / "lunr-LICENSE")
icons = vendor / "material-symbols"
(icons / "files").mkdir(parents=True, exist_ok=True)
shutil.copy2(modules / "@fontsource/material-symbols-outlined/400.css", icons / "400.css")
shutil.copy2(modules / "@fontsource/material-symbols-outlined/LICENSE", icons / "LICENSE")
for suffix in ("woff", "woff2"):
    name = "material-symbols-outlined-latin-400-normal." + suffix
    shutil.copy2(modules / "@fontsource/material-symbols-outlined/files" / name, icons / "files" / name)
# Fontsource supplies font faces; Google's endpoint also supplied this class.
with (icons / "400.css").open("a") as css:
    css.write('\n.material-symbols-outlined {font-family:"Material Symbols Outlined";'
              'font-weight:normal;font-style:normal;font-size:24px;line-height:1;'
              'letter-spacing:normal;text-transform:none;display:inline-block;'
              'white-space:nowrap;word-wrap:normal;direction:ltr;'
              'font-feature-settings:"liga";-webkit-font-smoothing:antialiased;}\n')
font_packages = {
    "Open Sans": ("@fontsource-variable/open-sans", "open-sans", ["index.css", "wght-italic.css"]),
    "PT Serif": ("@fontsource/pt-serif", "pt-serif", ["400.css", "400-italic.css", "700.css", "700-italic.css"]),
    "Inconsolata": ("@fontsource-variable/inconsolata", "inconsolata", ["index.css"]),
}
for family, (package, directory, sheets) in font_packages.items():
    dest = vendor / directory
    dest.mkdir(exist_ok=True)
    source_font = modules / package
    shutil.copytree(source_font / "files", dest / "files", dirs_exist_ok=True)
    shutil.copy2(source_font / "LICENSE", dest / "LICENSE")
    text = "\n".join((source_font / sheet).read_text() for sheet in sheets)
    text = text.replace(f"'{family} Variable'", f"'{family}'")
    (dest / "font.css").write_text(text)
for stylesheet in (web / "_static/pretext/css").rglob("*.css"):
    text = stylesheet.read_text()
    for family, (_, directory, _) in font_packages.items():
        text = re.sub(r'@import\s*"https://fonts\.googleapis\.com/[^"]*family='
                      + re.escape(family) + r'[^"]*";',
                      f'@import "../../vendor/{directory}/font.css";', text)
    stylesheet.write_text(text)
for startup in (web / "_static/pretext/js").rglob("mathjax_startup*.js"):
    text = startup.read_text()
    if '"mathjax-newcm": "./_static/vendor/mathjax-newcm"' not in text:
        text = text.replace("window.MathJax = mathJaxOpts;",
            'mathJaxOpts.loader.paths = Object.assign(mathJaxOpts.loader.paths || {}, '
            '{"mathjax-newcm": "./_static/vendor/mathjax-newcm"});\n  window.MathJax = mathJaxOpts;')
        startup.write_text(text)
source = root / "web-assets/lean"
if source.is_dir():
    shutil.copytree(source, web / "lean", dirs_exist_ok=True)
bundle = web / "detail-ui.js"
name = "detail-ui." + hashlib.sha256(bundle.read_bytes()).hexdigest()[:12] + ".js"
for old in web.glob("detail-ui.*.js"):
    if old.name != name:
        old.unlink()
shutil.copy2(bundle, web / name)
for page in web.glob("*.html"):
    text = page.read_text()
    text = re.sub(r'<link[^>]+rel="preconnect"[^>]+>', '', text)
    text = re.sub(r'<img[^>]+src="https://www\.mathjax\.org/badge/badge-square-2\.png"[^>]*>',
                  '<span>MathJax</span>', text)
    text = re.sub(r'href="https://fonts\.googleapis\.com/[^"]+"',
                  'href="_static/vendor/material-symbols/400.css"', text)
    text = re.sub(r'src="https://cdn\.jsdelivr\.net/npm/mathjax@4/[^"]+"',
                  'src="_static/vendor/mathjax/tex-mml-chtml.js"', text)
    text = re.sub(r'<script src="https://cdnjs\.cloudflare\.com/ajax/libs/lunr\.js/[^"]+"[^>]*>',
                  '<script src="_static/vendor/lunr.min.js">', text)
    text = re.sub(r'src="detail-ui(?:\.[0-9a-f]{12})?\.js(?:\?v=[^"]*)?"',
                  f'src="{name}"', text)
    page.write_text(text)
pdf = root / "output/pdf/nonarchimedean_scottish_book.pdf"
if pdf.is_file():
    shutil.copy2(pdf, web / "paper.pdf")
print("Installed Lean source pages and " + name)
