#!/usr/bin/env python3
"""Compare emitted numbering with the compiled canonical LaTeX manuscript."""
from pathlib import Path
import json
import re
from lxml import html

root = Path(__file__).resolve().parents[1]
aux = (root / "output/pdf/main.aux").read_text()
labels = dict(re.findall(r"\\newlabel\{([^}]+)\}\{\{([^}]+)\}", aux))
ams_aux = (root / "output/arxiv/main.aux").read_text()
ams_labels = dict(re.findall(r"\\newlabel\{([^}]+)\}\{\{([^}]+)\}", ams_aux))
items = json.loads((root / "crosswalk/numbering-current.json").read_text())["items"]
doc = html.fromstring((root / "output/web/paper.html").read_text())
errors = []
counts = {"canonical_labels": 0, "ams_labels": 0, "html_equations": 0, "html_theorems": 0}
for xml_id, item in items.items():
    label = item.get("label")
    if not label:
        continue
    expected = item["number"].strip("()")
    if labels.get(label) != expected:
        errors.append(f"canonical {label}: {labels.get(label)!r} != {expected!r}")
    counts["canonical_labels"] += 1
    if ams_labels.get(xml_id) != expected:
        errors.append(f"AMS {xml_id}: {ams_labels.get(xml_id)!r} != {expected!r}")
    counts["ams_labels"] += 1
    elements = doc.xpath('//*[@id=$id]', id=xml_id)
    if not elements:
        errors.append(f"HTML target missing: {xml_id}")
        continue
    if item["kind"] == "equation":
        tags = re.findall(r"\\tag\{([^}]+)\}", elements[0].text_content())
        if tags != [expected]:
            errors.append(f"HTML {xml_id}: tags {tags!r} != {[expected]!r}")
        counts["html_equations"] += 1
    elif item["kind"] in {"theorem", "proposition", "lemma", "corollary"}:
        numbers = elements[0].xpath('./*[contains(@class,"heading")]/span[contains(@class,"codenumber")]/text()')
        if numbers != [expected]:
            errors.append(f"HTML {xml_id}: numbers {numbers!r} != {[expected]!r}")
        counts["html_theorems"] += 1
report = {"counts": counts, "errors": errors}
(root / "output/numbering-check.json").write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps(report, indent=2))
raise SystemExit(bool(errors))
