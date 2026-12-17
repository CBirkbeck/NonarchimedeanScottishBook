#!/usr/bin/env python3
"""Check imports, coverage, challenge separation and optional source preservation.

This source check does not replace Lean or the axiom audit. --check-relocation
compares the moved source against the recorded original Git commit.
"""
from __future__ import annotations
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = json.loads((ROOT / 'layout-manifest.json').read_text())
errors: list[str] = []

def check(ok: bool, message: str) -> None:
    if not ok: errors.append(message)

def without_comments(text: str) -> str:
    out = []; i = 0; depth = 0; quoted = False
    while i < len(text):
        if depth:
            if text.startswith('/-', i): depth += 1; i += 2
            elif text.startswith('-/', i): depth -= 1; i += 2
            else:
                if text[i] == '\n': out.append('\n')
                i += 1
        elif quoted:
            out.append(text[i])
            if text[i] == '\\' and i + 1 < len(text): i += 1; out.append(text[i])
            elif text[i] == '"': quoted = False
            i += 1
        elif text.startswith('/-', i): depth = 1; i += 2
        elif text.startswith('--', i):
            end = text.find('\n', i); i = len(text) if end < 0 else end
        else: out.append(text[i]); quoted = text[i] == '"'; i += 1
    return ''.join(out)

def module(path: str) -> str:
    return path[:-5].replace('/', '.')

def imports(text: str) -> list[str]:
    return re.findall(r'^(?:public\s+)?import\s+(\S+)\s*$', without_comments(text), re.M)

def no_imports(text: str) -> str:
    return re.sub(r'^(?:public\s+)?import[^\n]*(?:\n|$)', '', text, flags=re.M)

def check_heartbeat_defaults(label: str, text: str) -> None:
    """Keep Lean's defaults for elaboration and instance synthesis."""
    if 'maxHeartbeats' not in text:
        return
    code = without_comments(text)
    for match in re.finditer(r'\bset_option\s+(?:\w+\.)*maxHeartbeats\b', code):
        line = code.count('\n', 0, match.start()) + 1
        errors.append(f'{label}:{line}: remove the heartbeat override and simplify the proof')

def namespace_before(text: str, name: str) -> str:
    code = without_comments(text)
    decl = re.search(r'^(?:noncomputable\s+)?(?:def|abbrev)\s+' + re.escape(name) + r'(?=\s|:|\()', code, re.M)
    if not decl: return '<missing>'
    stack: list[str | None] = []
    for line in code[:decl.start()].splitlines():
        line = line.strip()
        if line.startswith('namespace '): stack.append(line.split(None, 1)[1])
        elif re.match(r'^(?:noncomputable\s+)?section(?:\s|$)', line): stack.append(None)
        elif re.match(r'^end(?:\s|$)', line) and stack: stack.pop()
    return '.'.join(x for x in stack if x)

def closure(graph: dict[str, list[str]], roots: list[str]) -> set[str]:
    seen = set(); todo = list(roots)
    while todo:
        node = todo.pop()
        if node in seen: continue
        seen.add(node); todo.extend(graph.get(node, []))
    return seen

def proposition_names(text: str) -> set[str]:
    """Names of project predicates; a readability guard, not a Lean resolver."""
    code = without_comments(text)
    starts = list(re.finditer(
        r'^(?:(?:noncomputable|private|protected|unsafe)\s+)*'
        r'(def|abbrev|structure|class|theorem|lemma|instance)\b', code, re.M))
    result: set[str] = set()
    for i, start in enumerate(starts):
        if start.group(1) not in ('def', 'abbrev', 'structure', 'class'):
            continue
        end = starts[i + 1].start() if i + 1 < len(starts) else len(code)
        declaration = code[start.start():end]
        name = re.search(r'\b(?:def|abbrev|structure|class)\s+([\w.\']+)', declaration)
        header = re.split(r':=|\bwhere\b', declaration, maxsplit=1)[0].rstrip()
        if name and re.search(r':\s*Prop\s*$', header):
            result.add(name.group(1).rsplit('.', 1)[-1])
    return result

def check_visible_predicates(code: str, project_predicates: set[str], label: str) -> None:
    """Flag known project predicates that have no visible local definition."""
    local_names = set(re.findall(
        r'^(?:(?:noncomputable|private|protected|unsafe)\s+)*'
        r'(?:def|abbrev|structure|class)\s+([\w\']+)', code, re.M))
    # Module paths and namespace-opening commands are not predicate uses.
    body = re.sub(r'^(?:public\s+)?import[^\n]*\n?', '', code, flags=re.M)
    body = re.sub(r'^(?:namespace|end)[^\n]*\n?', '', body, flags=re.M)
    body = re.sub(r'^open[^\n]*(?:\n[ \t]+[^\n]+)*\n?', '', body, flags=re.M)
    used_names = set(re.findall(
        r"(?<![\w'])[A-Za-z_][A-Za-z_0-9']*(?![\w']|\s*\.)", body))
    hidden = (project_predicates & used_names) - local_names
    check(not hidden, f'{label}: project predicates must be defined visibly here: '
          + ', '.join(sorted(hidden)))
    check(not re.search(r'\b(?:LocalPerfectoid\.Statement|'
                        r'ScottishBookQuestions\.Question\d+)\b', code),
          f'{label}: target still refers to an opaque external question statement')

def structural_checks() -> tuple[int, int]:
    excluded = MANIFEST['separate_toolchain_prefix']
    files = [ROOT / 'LocalPerfectoid.lean'] + sorted((ROOT / 'LocalPerfectoid').rglob('*.lean'))
    files = [p for p in files if not str(p.relative_to(ROOT)).startswith(excluded)]
    texts = {module(str(p.relative_to(ROOT))): p.read_text() for p in files}
    for name, text in texts.items():
        check_heartbeat_defaults(name, text)
    check(not re.search(r'\bmaxHeartbeats\b', (ROOT / 'lakefile.toml').read_text()),
          'lakefile.toml: keep Lean heartbeat defaults')
    project_predicates = set().union(*(proposition_names(s) for m, s in texts.items()
                                      if not m.endswith(('.Challenge', '.Solution'))))
    graph = {m: [i for i in imports(s) if i.startswith('LocalPerfectoid')] for m, s in texts.items()}
    for m, deps in graph.items():
        uses_module = without_comments(texts[m]).lstrip().startswith('module\n')
        for dep in deps:
            check(dep in graph, f'{m}: missing local import {dep}')
            if uses_module and dep in texts:
                check(without_comments(texts[dep]).lstrip().startswith('module\n'),
                      f'{m}: a module cannot import legacy non-module {dep}')
    state: dict[str, int] = {}
    def visit(node: str, trail: list[str]) -> None:
        if state.get(node) == 2: return
        if state.get(node) == 1:
            errors.append('Import cycle: ' + ' -> '.join(trail + [node])); return
        state[node] = 1
        for dep in graph.get(node, []): visit(dep, trail + [node])
        state[node] = 2
    for node in graph: visit(node, [])
    reached = closure(graph, ['LocalPerfectoid'])
    for m in graph: check(m in reached, f'Not imported by LocalPerfectoid: {m}')
    qsolutions = {module(q['solution']) for q in MANIFEST['questions'].values() if not q.get('separate_toolchain')}
    for q in MANIFEST['questions'].values():
        c = ROOT / q['challenge']; s = ROOT / q['solution']
        check(c.is_file() and s.is_file(), f'Q{q["number"]:02d}: missing Challenge/Solution pair')
        if q.get('separate_toolchain'): continue
        cm = module(q['challenge']); sm = module(q['solution']); deps = closure(graph, [cm])
        check(cm in graph.get(sm, []), f'{sm} does not import its Challenge')
        check(not (deps & qsolutions), f'{cm} imports a question Solution entry point')
        check(module(q['proof_modules'][0]) not in deps, f'{cm} imports its principal proof module')
        code = without_comments(c.read_text())
        check_visible_predicates(code, project_predicates, cm)
        check(not re.search(r'\b(?:sorry|admit|axiom|native_decide)\b', code), f'{cm}: prohibited placeholder/axiom')
        for target in q['targets']:
            check(bool(re.search(r'^def\s+' + re.escape(target) + r'\s*:\s*Prop\s*:=', code, re.M)), f'{cm}: missing proposition {target}')
        check(not re.search(r':\s*Prop\s*:=\s*(?:True|False)\s*(?:\n|$)', code), f'{cm}: trivial stand-in target')
        for name in q['solution_declarations']:
            short = name.rsplit('.', 1)[-1]
            check(bool(re.search(r'^theorem\s+' + re.escape(short) + r'\s*:', without_comments(s.read_text()), re.M)), f'{sm}: missing comparison {name}')
    for e in MANIFEST['original_modules']:
        check((ROOT / e['new_path']).is_file(), f'Missing relocated source {e["new_path"]}')
        check(not (ROOT / e['old_path']).exists(), f'Stale duplicate source {e["old_path"]}')
    audit = (ROOT / 'Audit.lean').read_text()
    check_heartbeat_defaults('Audit.lean', audit)
    check('import LocalPerfectoid' in audit and '(`LocalPerfectoid).isPrefixOf mn' in audit,
          'Audit must import the aggregate and audit declarations by LocalPerfectoid module origin')
    q7 = MANIFEST['questions']['7']; pin = (ROOT / 'LocalPerfectoid/Questions/Q07/REVISION').read_text().strip()
    check(pin == q7['upstream_revision'], 'Q07 revision changed unexpectedly')
    check('path = LocalPerfectoid/Questions/Q07/upstream' in (ROOT / '.gitmodules').read_text(), 'Q07 .gitmodules path is stale')
    return len(graph), len(qsolutions)

def relocation_checks(baseline: str) -> None:
    def old(path: str) -> str:
        return subprocess.check_output(['git', 'show', f'{baseline}:{path}'], cwd=ROOT, text=True)
    subprocess.run(['git', 'cat-file', '-e', baseline + '^{commit}'], cwd=ROOT, check=True, capture_output=True)
    for e in MANIFEST['original_modules']:
        original = old(e['old_path']); retained = original
        cuts = [x for x in MANIFEST['extracted_declarations'] if x['old_path'] == e['old_path']]
        for x in sorted(cuts, key=lambda x:x['start'], reverse=True):
            fragment = original[x['start']:x['end']]
            extracted = (ROOT / x['new_path']).read_text()
            check(fragment.rstrip() in extracted, f'Changed extracted declaration {x["declaration"]}')
            check(namespace_before(original, x['declaration']) == namespace_before(extracted, x['declaration']),
                  f'Changed namespace for {x["declaration"]}')
            retained = retained[:x['start']] + retained[x['end']:]
        # Strip only the old standalone option lines, after using the original
        # byte positions for extraction. Never strip settings from today's code.
        retained = re.sub(r'^set_option (?:synthInstance\.)?maxHeartbeats [0-9]+(?: in)?\n',
                          '', retained, flags=re.M)
        actual = (ROOT / e['new_path']).read_text()
        check(no_imports(retained) == no_imports(actual), f'Original non-import source changed: {e["old_path"]}')
    for path in MANIFEST['historical_log_paths']:
        check((ROOT / path).read_text() == old(path), f'Historical verification log changed: {path}')

def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check-relocation', action='store_true')
    parser.add_argument('--baseline', default=MANIFEST['original_commit'])
    args = parser.parse_args()
    modules, questions = structural_checks()
    if args.check_relocation:
        try: relocation_checks(args.baseline)
        except subprocess.CalledProcessError as ex:
            errors.append(f'Cannot read baseline {args.baseline}: {ex}')
    if errors:
        print('\n'.join('ERROR: ' + e for e in errors), file=sys.stderr)
        return 1
    print(f'Layout OK: {modules} main-project modules; {questions} question Solution modules; Q07 is separate.')
    if args.check_relocation:
        print(f'Relocation OK: {len(MANIFEST["original_modules"])} original modules checked after import moves and heartbeat removal, {len(MANIFEST["extracted_declarations"])} literal definition moves, historical logs unchanged.')
    return 0

if __name__ == '__main__':
    raise SystemExit(main())
