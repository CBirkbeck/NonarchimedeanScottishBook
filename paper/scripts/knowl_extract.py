#!/usr/bin/env python3
"""Build pinned Lean knowls for the Scottish Book paper.

Declaration extraction is adapted from the Question 7 paper at
052607b2a781bfd005427fc8f7e9c38202090af9. Only reviewed, labeled
main results in crosswalk/lean-decl-map.json receive badges.
"""
from __future__ import annotations
import argparse,html,json,re,subprocess,sys,tomllib
from pathlib import Path
from urllib.parse import quote


DECL_LINE_RE = re.compile(
    r"^(?P<indent>[ \t]*)"
    r"(?:@\[[^\]]*\]\s*)*"
    r"(?P<mods>(?:(?:noncomputable|protected|private|unsafe|opaque)\s+)*)"
    r"(?P<kind>class|structure|def|abbrev|theorem|lemma)\s+"
    r"(?P<name>[^\s(:\[{]+)"
)

TOP_COMMAND_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:noncomputable|protected|private|unsafe|opaque)\s+)*"
    r"(?:class|structure|def|abbrev|theorem|lemma|instance|example|axiom|"
    r"inductive|namespace|section|end|variable|include|omit|open|attribute|"
    r"local|scoped|syntax|macro|notation|universe)\b"
)

def line_offsets(source: str) -> tuple[list[str], list[int]]:
    lines = source.splitlines(keepends=True)
    offsets: list[int] = []
    offset = 0
    for line in lines:
        offsets.append(offset)
        offset += len(line)
    return lines, offsets

def declaration_at(source: str, decl: str, line_hint: int | None) -> tuple[int, int, str, str]:
    lines, offsets = line_offsets(source)
    candidates: list[tuple[int, re.Match[str]]] = []
    for index, line in enumerate(lines):
        match = DECL_LINE_RE.match(line)
        if not match:
            continue
        written_name = match.group("name")
        if decl == written_name or decl.endswith("." + written_name):
            candidates.append((index, match))
    if not candidates:
        raise RuntimeError(f"could not locate declaration {decl}")
    if line_hint:
        index, match = min(candidates, key=lambda item: abs(item[0] + 1 - line_hint))
    elif len(candidates) == 1:
        index, match = candidates[0]
    else:
        where = ", ".join(str(i + 1) for i, _ in candidates)
        raise RuntimeError(f"ambiguous declaration {decl}; candidates at lines {where}")
    return offsets[index], index, match.group("kind"), match.group("name")

def preceding_doc_comment(source: str, start: int) -> str:
    prefix = source[:start]
    trimmed = prefix.rstrip()
    if not trimmed.endswith("-/"):
        return ""
    doc_start = trimmed.rfind("/--")
    if doc_start < 0:
        return ""
    doc_end = trimmed.find("-/", doc_start)
    if doc_end != len(trimmed) - 2:
        return ""
    return trimmed[doc_start + 3 : doc_end].strip()

def declaration_block(source: str, start: int, line_index: int) -> str:
    lines, offsets = line_offsets(source)
    end = len(source)
    for index in range(line_index + 1, len(lines)):
        line = lines[index]
        if line.startswith("/-!"):
            end = offsets[index]
            break
        if line[:1].isspace():
            continue
        if TOP_COMMAND_RE.match(line):
            end = offsets[index]
            break
    block = source[start:end].rstrip()
    # A doc comment for the following declaration can precede a modifier such
    # as ``include ... in``; never absorb that comment into this declaration.
    trailing_doc = block.rfind("\n/--")
    if trailing_doc >= 0:
        after = block.find("-/", trailing_doc)
        if after >= 0 and not block[after + 2 :].strip():
            block = block[:trailing_doc].rstrip()
    return block

def body_marker(block: str, name: str) -> int | None:
    """Return the top-level definition/proof marker in a declaration block."""
    name_at = block.find(name)
    pos = name_at + len(name) if name_at >= 0 else 0
    depth = 0
    in_string = False
    escaped = False
    line_comment = False
    block_comment = 0
    while pos < len(block):
        pair = block[pos : pos + 2]
        char = block[pos]
        if line_comment:
            if char == "\n":
                line_comment = False
            pos += 1
            continue
        if block_comment:
            if pair == "/-":
                block_comment += 1
                pos += 2
            elif pair == "-/":
                block_comment -= 1
                pos += 2
            else:
                pos += 1
            continue
        if in_string:
            if escaped:
                escaped = False
            elif char == "\\":
                escaped = True
            elif char == '"':
                in_string = False
            pos += 1
            continue
        if pair == "--":
            line_comment = True
            pos += 2
            continue
        if pair == "/-":
            block_comment = 1
            pos += 2
            continue
        if char == '"':
            in_string = True
            pos += 1
            continue
        if char in "([{":
            depth += 1
            pos += 1
            continue
        if char in ")]}":
            depth = max(0, depth - 1)
            pos += 1
            continue
        if depth == 0 and pair == ":=":
            line_prefix = block[block.rfind("\n", 0, pos) + 1 : pos]
            is_local_binding = bool(
                re.search(r"\b(?:let|letI|have|haveI)\b", line_prefix)
            )
            # A dependent theorem statement may split a local instance across
            # several lines, for example
            #
            #   haveI : @CompleteSpace ...
            #     (...) := someInstance
            #
            # The proof marker is not this assignment.  If the marker lies on
            # a continuation line, find the nearest less-indented line; a
            # leading have/let there identifies the enclosing local binder.
            if not is_local_binding:
                line_start = block.rfind("\n", 0, pos) + 1
                current_line = block[line_start:pos]
                current_indent = len(current_line) - len(current_line.lstrip())
                previous_end = line_start - 1
                while previous_end >= 0:
                    previous_start = block.rfind("\n", 0, previous_end) + 1
                    previous_line = block[previous_start:previous_end].rstrip()
                    previous_end = previous_start - 1
                    if not previous_line.strip():
                        continue
                    previous_indent = len(previous_line) - len(previous_line.lstrip())
                    if previous_indent < current_indent:
                        is_local_binding = bool(
                            re.match(
                                r"\s*(?:let|letI|have|haveI)\b", previous_line
                            )
                        )
                        break
            if not is_local_binding:
                return pos
            pos += 2
            continue
        if depth == 0 and block.startswith("where", pos):
            before = block[pos - 1] if pos else " "
            after = block[pos + 5] if pos + 5 < len(block) else " "
            if not (before.isalnum() or before in "_'") and not (
                after.isalnum() or after in "_'"
            ):
                return pos
        pos += 1
    return None

def slug_for(decl: str) -> str:
    return re.sub(r"[^A-Za-z0-9_.-]+", "-", decl) + ".html"
