"""Structural checks for the generation groups (no proof search)."""
import collections
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[2]
MANIFEST = json.loads((ROOT / 'scripts/split-generation-manifest.json').read_text())


def baseline(path, revision=MANIFEST['base_commit']):
    return subprocess.check_output(
        ['git', 'show', f"{revision}:{path}"], cwd=ROOT
    ).decode('utf-8')


def included_proofs(path, seen):
    assert path not in seen, f'duplicate manual part: {path}'
    seen.add(path)
    text = re.sub(r'\(\*[\s\S]*?\*\)', '', read(path))
    yield from re.findall(r'^\s*(?:Lemma|Theorem) (proof_of_\w+)\b', text, re.M)
    for name in re.findall(r'^Include (\w+_proof_manual_part\w+)\.', text, re.M):
        yield from included_proofs(path.with_name(name + '.v'), seen)


def read(path):
    return (ROOT / path).read_text(encoding='utf-8')


def definitions(text):
    text = text.split('Module Type VC_Correct.')[0]
    text = re.sub(r'\(\*----- Function \w+ -----\*\)', '', text)
    starts = list(re.finditer(r'^Definition (\w+)\b', text, re.M))
    return {m[1]: text[m.start():starts[i+1].start() if i+1 < len(starts) else len(text)].strip()
            for i, m in enumerate(starts)}


def lemmas(text):
    return dict(re.findall(
        r'(?m)^Lemma (\w+)\b([\s\S]*?)(?:^Qed\.|^Defined\.|^Admitted\.|^Proof\. Admitted\.)',
        text))


def test_manual_proof_partition_is_preserved():
    # Compare the actual before/after of the split. Later VC migrations
    # changed both witness names and proofs, and split parts recursively.
    split = '0a4b88df14d889a870dadad680870e89eb227402'
    for case in json.loads(baseline('scripts/split-generation-manifest.json', split))['cases']:
        base = f"Rocq/examples/Applications_human/{case['folder']}/{case['stem']}"
        originals = subprocess.check_output(
            ['git', 'ls-tree', '-r', '--name-only', MANIFEST['base_commit'], '--',
             Path(base).parent.as_posix()], cwd=ROOT, text=True).splitlines()
        old_manual, new_manual = {}, {}
        for path in originals:
            if path.startswith(base + '_proof_manual_part') and path.endswith('.v'):
                old_manual.update(lemmas(baseline(path)))
        for unit in case['units']:
            block = lemmas(baseline(unit['rocq_stem'] + '_proof_manual.v', split))
            assert not new_manual.keys() & block.keys()
            new_manual.update(block)
        assert old_manual and new_manual == old_manual


def test_current_proof_partition_covers_each_unit():
    for case in MANIFEST['cases']:
        seen, manual = set(), set()
        for unit in case['units']:
            stem = unit['rocq_stem']
            goal = read(stem + '_goal.v')
            required = set(re.findall(r'^(?:Axiom|Parameter) (proof_of_\w+)\b', goal, re.M))
            block = list(included_proofs(Path(stem + '_proof_manual.v'), seen))
            assert len(block) == len(set(block))
            assert not manual.intersection(block)
            manual.update(block)
            auto = set(included_proofs(Path(stem + '_proof_auto.v'), set()))
            assert required and required <= auto.union(block), (stem, required - auto - set(block))


def native_text(text):
    text = re.sub(r'/\*.*?\*/|//[^\n]*', '', text, flags=re.S)
    return re.sub(r'\s+', '', text)


def native_function(text, name):
    text = re.sub(r'/\*.*?\*/|//[^\n]*', '', text, flags=re.S)
    match = re.search(r'(?m)^[\w \t*]+\b' + re.escape(name) +
                      r'\s*\([^;{}]*\)\s*\{', text)
    assert match, f'missing definition: {name}'
    depth = 1
    end = match.end()
    while depth:
        depth += (text[end] == '{') - (text[end] == '}')
        end += 1
    # Cross-file helpers now have external linkage; their native bodies and
    # parameter types must still match the historical implementation.
    return native_text(re.sub(r'\b(?:static|inline)\s+', '', text[match.start():end]))


def test_native_implementation_and_function_partition_are_preserved():
    for case in MANIFEST['cases']:
        all_functions = []
        independent = case.get('layout') == 'translation_units'
        if independent:
            assert not (ROOT / case['baseline_source']).exists()
            for path in (ROOT / case['case']).glob('*.[ch]'):
                assert 'QCP_SPLIT_' not in path.read_text()
                assert not re.search(r'#include\s+"[^"]+\.c"', path.read_text())
        for unit in case['units']:
            wrapper = read(unit['source'])
            if not independent:
                assert '#define QCP_SPLIT_UNIT 1' in wrapper
                assert f'#include "{case["stem"]}.c"' in wrapper
                assert set(re.findall(r'^#define QCP_SPLIT_(\w+) 1$', wrapper, re.M)) == set(unit['functions']) | {'UNIT'}
            all_functions.extend(unit['functions'])
            for function in unit['functions']:
                origin = unit['origins'][function]
                old = baseline(origin)
                if independent:
                    assert native_function(wrapper, function) == native_function(old, function), function
                    continue
                # Annotation syntax is migrated, while native definitions stay unchanged.
                current = read(origin)
                selected = current.split(f'#if !defined(QCP_SPLIT_UNIT) || defined(QCP_SPLIT_{function})\n', 1)[1]
                selected = selected.split('\n#else\n', 1)[0]
                assert native_text(selected) in native_text(old)
        assert len(all_functions) == len(set(all_functions))
        base = f"Rocq/examples/Applications_human/{case['folder']}/{case['stem']}_goal.v"
        assert set(all_functions) == set(re.findall(r'\(\*----- Function (\w+) -----\*\)', baseline(base)))


def test_each_unit_is_discovered_by_shared_generation_entry():
    import sys
    sys.path.insert(0, str(ROOT / "scripts"))
    from generation_tasks import ProgramVC, discover_programs, outputs
    tasks = set(discover_programs())
    for case in MANIFEST["cases"]:
        assert ProgramVC(Path(case["case"])) not in tasks
        for unit in case["units"]:
            task = ProgramVC(Path(unit["source"]))
            assert task in tasks
            destinations = {file.source.as_posix() for file in outputs(task)}
            for suffix in ("goal", "proof_auto", "proof_manual"):
                assert unit["rocq_stem"] + "_" + suffix + ".v" in destinations


def test_unit_goals_preserve_strategy_import_visibility():
    # Strategies moved between packages; check their logical names in each
    # consuming unit, not the paths of the retired aggregate.
    for case in MANIFEST['cases']:
        for unit in case['units']:
            goal = read(unit['rocq_stem'] + '_goal.v')
            required = set(re.findall(r'^Include (\w+)_Strategy_Correct\.', goal, re.M))
            assert case['stem'] in required
            for strategy in required:
                for kind in ('goal', 'proof'):
                    name = strategy + '_strategy_' + kind
                    assert re.search(r'^.*Require Import (?:[\w.]+\.)?' + name + r'\.$', goal, re.M), name


def test_split_proof_imports_have_no_cycles_or_missing_units():
    graph = collections.defaultdict(set)
    for case in MANIFEST['cases']:
        prefix = f"SimpleC.EE.Applications_human.{case['folder']}."
        paths = list((ROOT / 'Rocq/examples/Applications_human' / case['folder']).glob('*.v'))
        modules = {p.stem for p in paths}
        for path in paths:
            text = path.read_text(encoding='utf-8')
            imports = re.findall(r'^Require (?:Import|Export) ' + re.escape(prefix) + r'(\w+)\.', text, re.M)
            for group in re.findall(r'^From ' + re.escape(prefix[:-1]) + r' Require (?:Import|Export) ([^.]+)\.', text, re.M):
                imports.extend(group.split())
            assert set(imports) <= modules
            graph[prefix + path.stem].update(prefix + name for name in imports)
    done, active = set(), set()

    def visit(node):
        assert node not in active, f'import cycle at {node}'
        if node in done:
            return
        active.add(node)
        for dependency in graph[node]:
            visit(dependency)
        active.remove(node)
        done.add(node)

    for node in list(graph):
        visit(node)
