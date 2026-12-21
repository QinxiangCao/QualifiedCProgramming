"""Check goals, load templates, complete QCP proofs, or verify all kernel proofs."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile
import uuid
import sys
from proof_manifest import tokens, declarations, check_edit
from package_paths import same_content_path, validate_header_owner_dependencies, HEADER_OWNERSHIP_RECEIPT
from package_replay import materialize, verify_inputs

ISA = Path(__file__).resolve().parents[2]


def digest(path): return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def imported_source_contracts():
    return [{
        'declaration': 'SimpleCSeparationLogic.' + module + str(bits) + '.literal_pool_contract',
        'scope': 'imported-source-contract',
        'condition': 'This source module owns an independent literal pool satisfying the five StringLibSig laws; no concrete nonempty string pool is established.',
    } for module in ('CRules', 'naiver_C_Rules', 'naive_C_Rules', 'Snaive_C_Rules')
      for bits in (32, 64)]


SESSION_NAME = r"[A-Za-z][A-Za-z0-9_'.-]*"


def root_session_names(root):
    pattern = rf'^session[ \t]+(?:"({SESSION_NAME})"|({SESSION_NAME}))[ \t]*='
    return [quoted or plain for quoted, plain in re.findall(pattern, root, re.M)]


def root_session_reference(name):
    if not re.fullmatch(SESSION_NAME, name):
        raise ValueError('invalid checked session name')
    return name if re.fullmatch(r"[A-Za-z][A-Za-z0-9_']*", name) else f'"{name}"'


def inspect(directory):
    directory = materialize(directory)
    root = (directory / 'ROOT').read_text(encoding='utf-8')
    names = root_session_names(root)
    if len(names) != 1: raise ValueError('expected one generated session')
    rows = [line.split('\t') for line in (directory / 'ISABELLE_GOALS.tsv').read_text(encoding='utf-8').splitlines()]
    strategy_modes = [r for r in rows if r[0] == 'strategy_correctness']
    if strategy_modes and (len(strategy_modes) != 1 or strategy_modes[0] not in
                           (['strategy_correctness', 'enabled'], ['strategy_correctness', 'disabled'])):
        raise ValueError('invalid strategy correctness mode')
    if strategy_modes == [['strategy_correctness', 'disabled']] and any(
            r[0] in ('strategy', 'strategy_source', 'strategy_type_application') for r in rows):
        raise ValueError('disabled strategy correctness has active strategy dependencies')
    profile = next(r[1] for r in rows if r[0] == 'profile')
    if not re.fullmatch(r'QCP(?:32|64)(?:BE|LE)(?:_String)?', profile):
        raise ValueError('unknown rule profile: ' + profile)
    conditions = [r[1] for r in rows if r[0] == 'representation_condition']
    expected_conditions = ['source-contract-collapses-to-empty'] if profile.endswith('_String') else []
    if conditions != expected_conditions: raise ValueError('missing or unexpected representation condition')
    for row in rows:
        if row[0] == 'correctness_interface':
            if len(row) != 3 or row[2] not in ('assertion-formula', 'polymorphic-rule-schema'):
                raise ValueError('invalid correctness interface receipt')
            if row[2] == 'polymorphic-rule-schema' and not any(r[0] == 'type_parameter' and r[1] == row[1] for r in rows):
                raise ValueError('polymorphic rule schema has no generic type parameter')
    if ['interface_version', '6'] not in rows or ['input_mode', 'source-annotations'] not in rows:
        raise ValueError('expected abbreviation package version 6; regenerate and recheck (old packages require their original checker)')
    if [r for r in rows if r[0] == 'model'] != [['model', 'FunAssertion.SL.model']]:
        raise ValueError('missing or mismatched function assertion model')
    entries = [(r[1], r[2]) for r in rows if r[0] == 'goal']
    if any(r[0] in ('header_definition', 'header_import') for r in rows) or (directory / HEADER_OWNERSHIP_RECEIPT).is_file():
        validate_header_owner_dependencies(directory)
    if len({n for n, _ in entries}) != len(entries): raise ValueError('duplicate goal identities')
    files = dict(line.split('\t') for line in (directory / 'ISABELLE_FILES.tsv').read_text(encoding='utf-8').splitlines())
    for relative, expected in files.items():
        path = (directory / relative).resolve()
        if not path.is_relative_to(directory) or not path.is_file(): raise ValueError('invalid generated path: ' + relative)
        if not re.fullmatch(r'[0-9a-f]{64}', expected): raise ValueError('invalid generated digest')
        if not relative.endswith(('_proof_auto.thy', '_proof_manual.thy', '_strategy_proof.thy', '_h_program_spec_proof.thy')) and digest(path) != expected:
            raise ValueError('changed generator-owned file: ' + relative)
    goals = [directory / n for n in files if n.endswith('_goal.thy')]
    if len(goals) != 1: raise ValueError('expected one goal theory')
    body = goals[0].read_text(encoding='utf-8')
    defs = list(witness_declarations(body, goals[0].stem))
    fields = re.findall(r'(?:assumes|and)\s+proof_of_(\w+):\s*"([^"\n]+)"', body)
    primary = [n for n, r in entries if r.startswith('primary-') or r == 'strategy']
    if defs != [n for n, _ in entries]: raise ValueError('abbreviations differ from ordered manifest')
    if fields != [(n, goal_application(n, rows)) for n in primary]: raise ValueError('contract fields differ from ordered obligations')
    return directory, root, names, entries, files, next(r[1] for r in rows if r[0] == 'profile')


def witness_declarations(body, goal):
    """Read typed witness declarations in the generated operation locale."""
    raw = [t[0] for t in tokens(body)]
    ts = []
    i = 0
    while i < len(raw):
        if raw[i:i+2] == [':', ':']:
            ts.append('::')
            i += 2
        else:
            ts.append(raw[i])
            i += 1
    marker = ['locale', goal + '_Operations']
    starts = [i for i in range(len(ts)-1) if ts[i:i+2] == marker]
    if len(starts) != 1:
        raise ValueError('expected one witness operation locale')
    begin = ts.index('begin', starts[0])
    end = ts.index('end', begin)
    result = {}
    for i in range(begin+1, end):
        if ts[i] not in ('definition', 'abbreviation') or ts[i+2:i+3] != ['::']:
            continue
        signature = ts[i+3].strip('"')
        if not re.search(r'\bbool\s*$', signature):
            continue
        if ts[i] != 'abbreviation' or ts[i+4:i+5] != ['where']:
            raise ValueError('witness must be an abbreviation')
        name = ts[i+1]
        if name in result:
            raise ValueError('duplicate witness: ' + name)
        if not ts[i+5].startswith('"') or '\\<equiv>' not in ts[i+5]:
            raise ValueError('invalid witness abbreviation equation: ' + name)
        result[name] = signature
    return result


def goal_application(name, rows, qualified=False):
    parameters = [r[3] for r in rows if r[0] == 'type_parameter' and r[1] == name]
    if len(parameters) != len(set(parameters)): raise ValueError('duplicate strategy type parameter: ' + name)
    if any(not re.fullmatch(r"'[A-Za-z][A-Za-z0-9_]*", p) for p in parameters):
        raise ValueError('invalid strategy type parameter: ' + name)
    return ('vc.' if qualified else '') + name + ''.join(' TYPE(' + p + ')' for p in parameters)


def isabelle_path(path):
    value = Path(path).resolve().as_posix()
    return '/cygdrive/' + value[0].lower() + '/' + value[3:] if re.match(r'^[A-Za-z]:/', value) else value


def owner(files, role):
    # The immutable bridge imports the shared header proof and specializes it
    # to the exact witness. Audit this fact like any other primary obligation.
    if role == 'primary-header':
        return next(n for n in files if n.endswith('_goal_check.thy'))
    suffix = '_strategy_proof.thy' if role == 'strategy' else '_proof_' + ('auto' if role == 'primary-auto' else 'manual') + '.thy'
    return next(n for n in files if n.endswith(suffix))


def registered_source_inputs(rows, input_source=None, directory=None):
    metadata = {r[0]: r[1] for r in rows if len(r) == 2}
    inputs = {}; resolved = {}
    for kind in ('input',):
        if kind + '_sha256' in metadata:
            path = same_content_path(metadata.get(kind, ''), metadata[kind + '_sha256'], directory,
                                     explicit=input_source)
            if not path.is_file() or digest(path) != metadata[kind + '_sha256']: raise ValueError(kind + ' missing or changed')
            inputs[str(path.resolve())] = digest(path)
            resolved[kind] = path
    for row in rows:
        if row[0] != 'input_dependency': continue
        if len(row) != 3 or not re.fullmatch(r'[0-9a-f]{64}', row[2]): raise ValueError('invalid source dependency receipt')
        path = same_content_path(row[1], row[2], directory)
        if not path.is_file() or digest(path) != row[2]: raise ValueError('source dependency missing or changed: ' + row[1])
        inputs[str(path.resolve())] = row[2]
    return inputs


def validate_sources(directory, entries, files, mode, input_source=None, required_splits=()):
    for receipt_name in ('SUPPORT_INPUTS.json', 'LIBRARY_SUPPORT_INPUTS.json'):
        support_receipt=directory/receipt_name
        if support_receipt.is_file():
            for row in json.loads(support_receipt.read_text(encoding='utf-8')):
                path=(directory/row['copy']).resolve()
                if not path.is_relative_to(directory) or not path.is_file() or digest(path)!=row['sha256']:
                    raise ValueError('changed or missing case support copy: '+row['copy'])
    sources = list(directory.glob('*.thy'))
    if mode not in ('project', 'strict'): return sources
    rows = [r.split('\t') for r in (directory / 'ISABELLE_GOALS.tsv').read_text(encoding='utf-8').splitlines()]
    registered_source_inputs(rows, input_source, directory)
    auto = [directory / n for n in files if n.endswith('_proof_auto.thy')]
    if mode == 'project':
        for path in auto:
            if digest(path) != files[path.name]: raise ValueError('external-auto file differs from generated classification')
    for path in sources:
        if mode == 'project' and path in auto: continue
        words = [t[0] for t in tokens(path.read_text(encoding='utf-8'))]
        if any(w in ('sorry', 'oops', 'axiomatization', 'oracle', 'axioms') for w in words):
            raise ValueError('unfinished proof or unregistered trust declaration: ' + path.name)
    goal = next(directory / n for n in files if n.endswith('_goal.thy'))
    collection = goal.stem + '_vc_proofs'
    wanted = {}
    for name, role in entries:
        if role.startswith('primary-') or role == 'strategy': wanted.setdefault(owner(files, role), []).append('proof_of_' + name)
    for filename, expected in wanted.items():
        ds = [d for d in declarations(directory / filename) if collection in d['header']]
        if [d['name'] for d in ds] != expected: raise ValueError('primary registration differs from manifest: ' + filename)
        for d in ds:
            props = [w for w in d['header'] if w.startswith('"')]
            if props != ['"' + goal_application(d['name'][len('proof_of_'):], rows, qualified=True) + '"']:
                raise ValueError('primary statement changed: ' + d['name'])
    split_names = {n for n, role in entries if role == 'split'}
    if not set(required_splits) <= split_names:
        raise ValueError('required split is not a generated split obligation')
    if required_splits:
        manual = directory / owner(files, 'primary-manual')
        ds = {d['name']: d for d in declarations(manual)}
        for name in required_splits:
            declaration = ds.get('proof_of_' + name)
            expected = ['lemma', 'proof_of_' + name, ':', '"' + goal_application(name, rows, qualified=True) + '"']
            if declaration is None or declaration['header'] != expected:
                raise ValueError('required split missing or statement changed: ' + name)
    return sources


def validate_strategies(directory, roots, relocated):
    rows=[r.split('\t') for r in (directory/'ISABELLE_GOALS.tsv').read_text(encoding='utf-8').splitlines()]
    contracts={r[1]:r[2] for r in rows if r[0]=='strategy'}
    source_rows={r[1]:(r[2],r[3]) for r in rows if r[0]=='strategy_source'}
    type_applications={r[1]:r[2] for r in rows if r[0]=='strategy_type_application'}
    if not set(type_applications).issubset(contracts): raise ValueError('type application has no strategy contract')
    if set(contracts)!=set(source_rows): raise ValueError('strategy contracts and source receipts differ')
    sources={}
    for identity,target in contracts.items():
        original,expected=source_rows[identity]
        source=same_content_path(original,expected,directory,explicit=relocated.get(identity))
        if not source.is_file() or digest(source)!=expected: raise ValueError('strategy source missing or changed: '+identity)
        leaf=target.rsplit('.',1)[0].split('.')[-1]
        candidates=[Path(r).resolve() for r in [directory]+roots if (Path(r)/ (leaf+'.thy')).is_file()]
        if len(set(candidates))!=1: raise ValueError('strategy package directory missing or ambiguous: '+identity)
        package,_,_,entries,files,_=inspect(candidates[0])
        metadata=dict(r.split('\t',1) for r in (package/'ISABELLE_GOALS.tsv').read_text(encoding='utf-8').splitlines() if r.startswith(('input_sha256\t','config\t','config_sha256\t')))
        if metadata.get('input_sha256')!=expected: raise ValueError('strategy package does not prove current rule source: '+identity)
        package_rows=[r.split('\t') for r in (package/'ISABELLE_GOALS.tsv').read_text(encoding='utf-8').splitlines()]
        type_count=sum(r[0]=='type_parameter' for r in package_rows)
        if len(re.findall(r'\bTYPE\s*\(',type_applications.get(identity,'')))!=type_count:
            raise ValueError('strategy contract requires explicit type applications: '+identity)
        validate_sources(package,entries,files,'strict',source)
        sources.update(registered_source_inputs(package_rows,source,package))


        for path in package.glob('*.thy'): sources[str(path)]=digest(path)
        for name in files: sources[str(package/name)]=digest(package/name)
        sources[str(source.resolve())]=expected
    return sources


def shared_program_imports(sources, directories):
    """A global program is resolved by ROOT, even with an unqualified import."""
    local = {p.stem: p for p in sources if p.stem.endswith(('_h_program', '_c_program'))}
    inputs, owners = {}, {}
    if not local:
        return owners, inputs
    for directory in dict.fromkeys(Path(d).resolve() for d in directories):
        root = directory / 'ROOT'
        if not root.is_file():
            continue
        raw = root.read_bytes()
        words = [s for s, _, _ in tokens(raw.decode('utf-8'))]
        for i, word in enumerate(words):
            stem = word.strip('"')
            if stem not in local or words[i+1:i+4] != ['(', 'global', ')']:
                continue
            source = local[stem]
            candidate = directory / source.name
            if stem in owners or not candidate.is_file():
                raise ValueError('shared global program missing or ambiguous: ' + stem)
            # Keep the bare name in strategy heap audits too.
            owners[stem] = stem
            content = candidate.read_bytes()
            if source.read_bytes() != content:
                raise ValueError('local program differs from global owner: ' + stem)
            inputs[str(candidate)] = hashlib.sha256(content).hexdigest()
            inputs[str(root)] = hashlib.sha256(raw).hexdigest()
    return owners, inputs


def shared_source_imports(sources, directories):
    """Reuse explicitly imported ancestors only when their source bytes match."""
    qualified = set()
    for source in sources:
        header = [word for word, _, _ in tokens(source.read_text(encoding='utf-8'))]
        if 'imports' not in header or 'begin' not in header:
            continue
        for word in header[header.index('imports') + 1:header.index('begin')]:
            name = word.strip('"')
            if re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)+', name):
                qualified.add(name)
    aliases, inputs = shared_program_imports(sources, directories)
    for source in sources:
        names = [name for name in qualified if name.rsplit('.', 1)[1] == source.stem]
        if not names:
            continue
        matches = []
        for name in names:
            session = name.rsplit('.', 1)[0]
            for directory in directories:
                directory = Path(directory).resolve()
                candidate = directory / source.name
                root = directory / 'ROOT'
                if candidate == source.resolve() or not candidate.is_file() or not root.is_file():
                    continue
                sessions = root_session_names(root.read_text(encoding='utf-8'))
                if session in sessions:
                    matches.append((name, candidate))
        matches = list(dict.fromkeys(matches))
        if len(matches) != 1:
            raise ValueError('shared theory ancestor missing or ambiguous: ' + source.stem)
        name, candidate = matches[0]
        if source.read_bytes() != candidate.read_bytes():
            raise ValueError('local theory differs from explicitly imported ancestor: ' + source.stem)
        aliases[source.stem] = name
        inputs[str(candidate)] = digest(candidate)
    return aliases, inputs


def signature_audit(goal, entries, rows, source):
    signatures = witness_declarations(source.read_text(encoding='utf-8'), goal)
    names = [n for n, _ in entries]
    parameters = [[r[3] for r in rows if r[0] == 'type_parameter' and r[1] == name] for name in names]
    support = Path(__file__).with_name('witness_audit.ML').read_text(encoding='utf-8')
    return (support + '\nval signature_ctxt = Named_Target.init [] @{locale ' + goal + '_Operations} thy;\n'
            'val _ = List.app (fn ((name, parameters), typ) =>\n'
            '  ignore (QCP_Witness_Audit.proposition signature_ctxt name parameters typ))\n'
            '  ((' + json.dumps(names) + ' ~~ ' + json.dumps(parameters) + ') ~~ '
            + json.dumps([signatures[n] for n in names]) + ');\n')


def audit_text(check, goal, entries, files, profile, strict, sources, metadata_rows=(), required_splits=(), source_imports=None):
    primaries = [(n, r) for n, r in entries if r.startswith('primary-') or r == 'strategy']
    refs = ['"' + Path(owner(files, r)).stem + '.proof_of_' + n + '"' for n, r in primaries]
    expected = [json.dumps(n) for n, _ in primaries]
    split_refs = ['"' + Path(owner(files, 'primary-manual')).stem + '.proof_of_' + n + '"' for n in required_splits]
    split_expected = [json.dumps(n) for n in required_splits]
    imports = ' '.join(dict.fromkeys([(source_imports or {}).get(check, check)]+[(source_imports or {}).get(source.stem, source.stem) for source in sources]))
    contract_definitions = ([check + '.VC_Correctness_def']
                            if check.endswith('_goal_check') else [])
    permitted_definitions = ', '.join('"' + name + '"' for name in contract_definitions)
    text = f'''theory Printer_VC_Audit imports {imports} begin
ML \\<open>
val thy = \\<^theory>;
val goal_theory = Theory.nodes_of thy |> find_first (fn t => Long_Name.base_name (Context.theory_long_name t) = "{goal}") |> the;
val baseline_axioms = map #1 (Theory.all_axioms_of goal_theory);
val generated_contract_definitions = [{permitted_definitions}];
val extra_axioms = Theory.all_axioms_of thy |> filter_out (fn (name, _) => member (op =) (baseline_axioms @ generated_contract_definitions) name);
val _ = if null extra_axioms then () else error ("Proof/helper introduced an axiom outside the generated goal imports: " ^ commas (map #1 extra_axioms));
val facts = map (Global_Theory.get_thm thy) [{', '.join(refs)}];
val expected = [{', '.join(expected)}];
val split_facts = map (Global_Theory.get_thm thy) [{', '.join(split_refs)}];
val split_expected = [{', '.join(split_expected)}];
val registered = Named_Theorems.get \\<^context> @{{named_theorems {goal}_vc_proofs}};
val unique_facts = distinct Thm.eq_thm_prop facts;
val _ = if length registered = length unique_facts andalso
  forall (fn th => exists (fn actual => Thm.eq_thm_prop (th, actual)) registered) unique_facts
  then () else error "Wrong primary theorem collection";
val operation_ctxt = Named_Target.init [] @{{locale {goal}_Operations}} thy;
val laws = Named_Target.init [] @{{locale {profile}_Rules}} thy;
val budget = Variable.export_terms laws (Proof_Context.init_global thy)
  (map Thm.term_of (Assumption.all_assms_of laws));
val _ = List.app (fn th => List.app (fn premise =>
  if exists (fn allowed => Pattern.matches thy (allowed, premise)) budget then ()
  else error "Proof has a premise outside its rule context") (Thm.prems_of th)) (facts @ split_facts);
'''
    arities = [sum(1 for r in metadata_rows if r[0] == 'type_parameter' and r[1] == name)
               for name in [n for n, _ in primaries] + list(required_splits)]
    all_names = [n for n, _ in primaries] + list(required_splits)
    goal_path = next(p for p in sources if p.stem == goal)
    signatures = witness_declarations(goal_path.read_text(encoding='utf-8'), goal)
    expected_signatures = [signatures[name] for name in all_names]
    type_parameters = [[r[3] for r in metadata_rows if r[0] == 'type_parameter' and r[1] == name] for name in all_names]
    witness_audit = Path(__file__).with_name('witness_audit.ML').read_text(encoding='utf-8')
    text += f'''{witness_audit}
val type_parameters = {json.dumps(type_parameters)};
val witness_signatures = {json.dumps(expected_signatures)};
val _ = List.app (fn (((th, name), parameters), type_signature) =>
    QCP_Witness_Audit.check operation_ctxt name parameters type_signature th)
  ((((facts @ split_facts) ~~ (expected @ split_expected)) ~~ type_parameters) ~~ witness_signatures);
'''
    leaves = ', '.join('"' + p.stem + '"' for p in sources)
    text += f'''val source_leaves = [{leaves}];
val source_theories = Theory.nodes_of thy |> filter (fn t => member (op =) source_leaves (Long_Name.base_name (Context.theory_long_name t)));
val _ = if length source_theories = length source_leaves then () else error "Missing local theory coverage";
val own_facts = source_theories |> maps (fn t =>
  Facts.dest_static true (map Global_Theory.facts_of (Theory.parents_of t)) (Global_Theory.facts_of t) |> maps #2) |> map (Thm.transfer thy);
val _ = if forall (fn th => exists (fn actual => Thm.eq_thm_prop (th, actual)) own_facts) facts then () else error "Primary proof missing from local fact audit";
'''
    if strict:
        text += 'val _ = if null (Thm_Deps.all_oracles own_facts) then () else error "Transitive oracle dependency";\n'
    else:
        autos = ', '.join('"' + Path(owner(files, r)).stem + '.proof_of_' + n + '"' for n, r in primaries if r == 'primary-auto')
        text += f'val external_auto = map (Global_Theory.get_thm thy) [{autos}];\n'
        text += '''val allowed_ids = map_filter (Option.map #serial o Thm.derivation_id) external_auto;
val _ = if length allowed_ids = length external_auto then () else error "External-auto proof has no identified theorem node";
fun check_body seen (Proofterm.PBody {oracles, thms, ...}) =
  let
    val _ = if null oracles then () else error "Oracle is not from registered external-auto proofs";
    val _ = Proofterm.join_thms thms;
    fun visit (serial, node) visited =
      if member (op =) allowed_ids serial orelse Intset.member visited serial then visited
      else check_body (Intset.insert serial visited) (Future.join (Proofterm.thm_node_body node));
  in fold visit thms seen end;
val _ = fold (fn th => fn seen =>
  if (case Thm.derivation_id th of SOME id => member (op =) allowed_ids (#serial id) | NONE => false) then seen
  else check_body seen (Thm.proof_body_of th)) own_facts Intset.empty;
'''
    text += '''val strategies = Named_Theorems.get \\<^context> @{named_theorems qcp_strategy_proofs};
val _ = List.app (fn th =>
  (if null (Thm_Deps.all_oracles [th]) then () else error "Strategy correctness is not independently proved";
   List.app (fn premise =>
     if exists (fn allowed => Pattern.matches thy (allowed, premise)) budget then ()
     else error "Strategy correctness has an extra semantic premise") (Thm.prems_of th))) strategies;
'''
    return text + '\\<close>\nend\n'


def check_session_root(name, sessions, theories, parent='SimpleC_Printer_Interface'):
    # Keep package-generated proofs strict; permitted explicit placeholders are
    # enabled only inside their own proof in the isolated checking copy.
    return (f'session {root_session_reference(name)} = {root_session_reference(parent)} +\n'
            ' options [quick_and_dirty=false, threads=1, parallel_proofs=0]\n'
            + (f' sessions {sessions}\n' if sessions else '')
            + ' theories ' + ' '.join(theories) + '\n')


def localize_template_sorries(text):
    for word, start, end in reversed(tokens(text)):
        if word == 'sorry':
            text = text[:start] + 'using [[quick_and_dirty=true]] sorry' + text[end:]
    return text


def template_dependency_copies(directories, destination):
    """Load pending strategy templates from copies, never enable global cheating."""
    result, inputs, copies = [], {}, {}
    for index, directory in enumerate(directories):
        directory=Path(directory).resolve()
        if not (directory/'ISABELLE_GOALS.tsv').is_file():
            result.append(directory); continue
        package,_,_,entries,files,_=inspect(directory)
        if not entries or any(role!='strategy' for _,role in entries):
            result.append(directory); continue
        target=Path(destination)/str(index)
        target.mkdir(parents=True)
        for path in package.iterdir():
            if not path.is_file() or not (path.suffix in ('.thy','.tsv','.json') or path.name=='ROOT'):continue
            inputs[str(path)]=digest(path)
            copy=target/path.name
            if path.name in files and path.name.endswith('_strategy_proof.thy'):
                copy.write_text(localize_template_sorries(path.read_text(encoding='utf-8')),encoding='utf-8',newline='\n')
            else:shutil.copy2(path,copy)
            copies[str(path)]=digest(copy)
        result.append(target)
    return result,inputs,copies


def main():
    from package_replay import reset
    reset()
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('generated', type=Path)
    p.add_argument('--mode', choices=['goals', 'templates', 'project', 'strict'], default='goals')
    p.add_argument('--directory', action='append', default=[])
    p.add_argument('--report', type=Path)
    p.add_argument('--diagnostics-dir', type=Path, help='Isolated templates-only read-only print_state snapshots')
    p.add_argument('--timeout', type=int, default=300, help='per-session Isabelle timeout in seconds')
    p.add_argument('--compare-manual', type=Path)
    p.add_argument('--assigned-manual', action='append', default=[], help='Internal group check: prove only these primary-manual obligations; other manual facts are removed from the isolated theory.')
    p.add_argument('--required-split', action='append', default=[], help='Internal group check: selected route additionally requires these generated split proofs.')
    p.add_argument('--no-strategy-heap-cache', action='store_true', help='Recheck normally without a reusable strict strategy parent; acceptance requirements are unchanged.')
    p.add_argument('--input-source', type=Path, help='same hashed input at a relocated path')
    p.add_argument('--include', type=Path, action='append', default=[], help='Source replay include directory')
    p.add_argument('--extra-arg', action='append', default=[], help='Additional argument to the source replay generator')
    p.add_argument('--binary-dir', type=Path, help='Native tools used for source replay')
    p.add_argument('--explicit-types', action='store_true')
    p.add_argument('--no-strategy-gen', action='store_true')
    p.add_argument('--strategy-source', action='append', default=[], metavar='IDENTITY=PATH')
    p.add_argument('--isabelle-command', nargs=argparse.REMAINDER, default=['isabelle'])
    args = p.parse_args()
    if args.timeout <= 0: p.error('--timeout must be positive')
    if args.diagnostics_dir and args.mode != 'templates':
        p.error('--diagnostics-dir requires templates mode; it cannot establish proof acceptance')
    if args.assigned_manual and args.mode != 'project': p.error('--assigned-manual requires project mode')
    if args.required_split and not args.assigned_manual: p.error('--required-split requires an assigned group')
    diagnostic_summary = None
    heap_cache_info = None
    try:
        checker_inputs = {str(path): digest(path) for path in Path(__file__).parent.iterdir()
                          if path.is_file() and path.name.endswith(('.py', '.ML', '.ML.in'))}
        backend = ISA.parent / '.agents/scripts/vc-proving/isabelle_backend'
        for leaf in ('build_resources.py', 'locks.py', 'process.py', 'process_windows.py'):
            path = backend / leaf
            checker_inputs[str(path)] = digest(path)
        args.generated = materialize(args.generated, source=args.input_source,
                                     includes=args.include, extra_args=args.extra_arg,
                                     binary_dir=args.binary_dir, explicit_types=args.explicit_types,
                                     no_strategy_gen=args.no_strategy_gen)
        replay_rows = [row.split('\t') for row in (Path(args.generated) / 'ISABELLE_GOALS.tsv').read_text(encoding='utf-8').splitlines()]
        replay_sources = {row[1]: row[2] for row in replay_rows if row[0] == 'strategy_source'}
        replay_overrides = dict(value.split('=', 1) for value in args.strategy_source)
        prepared_directories = []
        for path in args.directory:
            if not list(Path(path).glob('*_strategy_goal.thy')):
                prepared_directories.append(path)
                continue
            matches = [row[1] for row in replay_rows if row[0] == 'strategy'
                       and (Path(path) / (row[2].rsplit('.', 1)[0].split('.')[-1] + '.thy')).is_file()]
            if len(matches) > 1:
                raise ValueError('ambiguous strategy replay source')
            source = (replay_overrides.get(matches[0], replay_sources.get(matches[0])) if matches else None)
            prepared_directories.append(str(materialize(path, source=source, includes=args.include,
                                                        extra_args=args.extra_arg, binary_dir=args.binary_dir)))
        args.directory = prepared_directories
        directory, root, names, entries, files, profile = inspect(args.generated)
        metadata_rows = [r.split('\t') for r in (directory / 'ISABELLE_GOALS.tsv').read_text(encoding='utf-8').splitlines()]
        source_inputs = registered_source_inputs(metadata_rows,args.input_source,directory) if args.mode in ('project','strict') else {}
        sources = validate_sources(directory, entries, files, 'templates' if args.assigned_manual else args.mode, args.input_source)
        shared_imports, shared_inputs = {}, {}
        if args.mode not in ('project', 'strict'):
            shared_imports, shared_inputs = shared_program_imports(sources, args.directory)
        strategy_hashes=validate_strategies(directory,args.directory,dict(value.split('=',1) for value in args.strategy_source)) if args.mode in ('project','strict') else {}
        if strategy_hashes and not args.no_strategy_heap_cache:
            from strategy_heap_cache import prepare
            heap_cache_info = prepare(args, strategy_hashes, sys.modules[__name__])
        if args.compare_manual: check_edit(args.compare_manual, directory / owner(files, 'primary-manual'))
        paths = {p.name for p in sources} | set(files)
        paths.update(name for name in ('SUPPORT_INPUTS.json', 'LIBRARY_SUPPORT_INPUTS.json')
                     if (directory / name).is_file())
        hashes = {n: digest(directory / n) for n in paths}
        goal = next(Path(n).stem for n in files if n.endswith('_goal.thy'))
        check = next(Path(n).stem for n in files if n.endswith('_goal_check.thy'))
        from private_build import audit_directory
        with audit_directory(prefix='isabelle-printer-check-') as temporary:
            audit = Path(temporary)
            dependency_directories=list(args.directory)
            template_inputs,template_copies={},{}
            if args.mode=='templates':
                dependency_directories,template_inputs,template_copies=template_dependency_copies(args.directory,audit/'strategy-templates')
            for source in sources: shutil.copy2(source, audit / source.name)
            for metadata in ('ISABELLE_GOALS.tsv', 'ISABELLE_FILES.tsv', 'SUPPORT_INPUTS.json'):
                if (directory / metadata).is_file(): shutil.copy2(directory / metadata, audit / metadata)
            theories = [goal] if args.mode == 'goals' else [check]
            metadata_rows = [r.split('\t') for r in (directory / 'ISABELLE_GOALS.tsv').read_text(encoding='utf-8').splitlines()]
            signatures = signature_audit(goal, entries, metadata_rows, audit / (goal + '.thy'))
            (audit / 'Printer_Signature_Audit.thy').write_text(
                'theory Printer_Signature_Audit imports ' + goal + '\nbegin\nML \\<open>\n'
                'val thy = \\<^theory>;\n' + signatures + '\\<close>\nend\n', encoding='utf-8')
            theories.append('Printer_Signature_Audit')
            audit_entries = entries
            audit_sources = [audit / source.name for source in sources]
            audit_check = check
            if args.assigned_manual:
                assigned = set(args.assigned_manual)
                known = {n for n, role in entries if role in ('primary-manual', 'strategy')}
                if len(assigned) != len(args.assigned_manual) or not assigned <= known:
                    raise ValueError('group assignment contains duplicate or unknown primary obligations')
                split_names = {n for n, role in entries if role == 'split'}
                if len(set(args.required_split)) != len(args.required_split) or not set(args.required_split) <= split_names:
                    raise ValueError('duplicate or unregistered required split')
                for name in args.required_split:
                    if not any(re.fullmatch(re.escape(parent) + r'_split_goal_(?:[0-9]+|spatial)', name) for parent in assigned):
                        raise ValueError('required split belongs to another group: ' + name)
                manual = audit / owner(files, 'strategy' if any(role == 'strategy' for _, role in entries) else 'primary-manual')
                content = manual.read_text(encoding='utf-8')
                owned_splits = {n for n, role in entries if role == 'split' and any(re.fullmatch(re.escape(parent) + r'_split_goal_(?:[0-9]+|spatial)', n) for parent in assigned)}
                for declaration in reversed(declarations(manual)):
                    if declaration['name'] not in {'proof_of_' + name for name in assigned | owned_splits}:
                        content = content[:declaration['start']] + content[declaration['end']:]
                manual.write_text(content, encoding='utf-8')
                audit_entries = [(n, role) for n, role in entries if role not in ('primary-manual', 'strategy') or n in assigned]
                audit_sources = [source for source in audit_sources if source.stem != check]
                validate_sources(audit, audit_entries, files, 'project', args.input_source, args.required_split)
                audit_check = manual.stem
            if args.mode in ('project', 'strict'):
                shared_imports, shared_inputs = shared_source_imports(audit_sources, args.directory)
                metadata_rows = [r.split('\t') for r in (directory / 'ISABELLE_GOALS.tsv').read_text(encoding='utf-8').splitlines()]
                (audit / 'Printer_VC_Audit.thy').write_text(audit_text(audit_check, goal, audit_entries, files, profile, args.mode == 'strict', audit_sources, metadata_rows, args.required_split, shared_imports), encoding='utf-8')
                theories = [shared_imports.get(source.stem, source.stem) for source in audit_sources] + ['Printer_Signature_Audit', 'Printer_VC_Audit']
            if args.mode in ('templates', 'project'):
                for source in audit_sources:
                    generated_proof = source.name in files and source.name.endswith(
                        ('_proof_auto.thy', '_proof_manual.thy', '_strategy_proof.thy', '_h_program_spec_proof.thy'))
                    if generated_proof and (args.mode == 'templates' or source.name.endswith('_proof_auto.thy')):
                        content = source.read_text(encoding='utf-8')
                        source.write_text(localize_template_sorries(content), encoding='utf-8')
            diagnostic_receipt = None
            if args.diagnostics_dir:
                from proof_diagnostics import prepare
                diagnostic_receipt = prepare(audit_sources, args.diagnostics_dir / uuid.uuid4().hex, isabelle_path)
            name = names[0] + '_' + args.mode.capitalize() + '_Check_' + hashlib.sha256(str(audit).encode()).hexdigest()[:10]
            sessions = ' '.join(re.findall(r'^\s+sessions\s+(.+)$', root, re.M))
            (audit / 'ROOT').write_text(check_session_root(name, sessions, theories,
                parent=heap_cache_info['parent'] if heap_cache_info else 'SimpleC_Printer_Interface'), encoding='utf-8')
            checking_hashes = {source.name: digest(source) for source in audit.glob('*.thy')}
            checking_hashes['ROOT'] = digest(audit / 'ROOT')
            cmd = args.isabelle_command + ['build', '-v', '-o', 'threads=1', '-o', 'quick_and_dirty=false', '-o', 'timeout=' + str(args.timeout), '-d', isabelle_path(ISA), '-d', isabelle_path(ISA / 'CPredInterface')]
            if heap_cache_info:
                cmd += ['-d', isabelle_path(heap_cache_info['directory'])]
            for d in dependency_directories + [audit]: cmd += ['-d', isabelle_path(d)]
            from private_build import run_build
            build_output = audit / 'private-build'
            if diagnostic_receipt is None:
                result = run_build(cmd + [name], output=build_output,
                                   timeout=float(os.environ.get('QCP_ISABELLE_EXEC_TIMEOUT_SECONDS', '1800')))
            else:
                from proof_diagnostics import collect
                diagnostic_output = Path(diagnostic_receipt['directory'])
                log = diagnostic_output / 'build.log'
                try:
                    with log.open('w', encoding='utf-8') as stream:
                        result = run_build(cmd + [name], output=build_output,
                                           timeout=float(os.environ.get('QCP_ISABELLE_EXEC_TIMEOUT_SECONDS', '1800')),
                                           stdout=stream, stderr=subprocess.STDOUT)
                    if result.returncode:
                        print(log.read_text(encoding='utf-8', errors='replace')[-6000:])
                finally:
                    diagnostic_result = collect(diagnostic_receipt)
                    diagnostic_summary = {"status": diagnostic_result['status'],
                        "report": str(diagnostic_output / 'DIAGNOSTICS.json'), "log": str(log),
                        "checkpoints": len(diagnostic_result['checkpoints']),
                        "available": sum(p['status'] == 'available' for p in diagnostic_result['checkpoints'])}
            build_runtime = json.loads((build_output / 'runtime.json').read_text(encoding='utf-8'))
        changed = any(not (directory / n).is_file() or digest(directory / n) != h for n, h in hashes.items())
        changed = changed or any(not Path(n).is_file() or digest(n)!=h for n,h in strategy_hashes.items())
        changed = changed or any(not Path(n).is_file() or digest(n)!=h for n,h in source_inputs.items())
        changed = changed or any(not Path(n).is_file() or digest(n)!=h for n,h in shared_inputs.items())
        changed = changed or any(not Path(n).is_file() or digest(n)!=h for n,h in template_inputs.items())
        changed = changed or bool(heap_cache_info and any(not Path(n).is_file() or digest(n)!=h
            for n,h in heap_cache_info['checked_inputs'].items()))
        changed = changed or any(not Path(n).is_file() or digest(n) != h for n, h in checker_inputs.items())
        code = 1 if changed else result.returncode
        statuses = dict(goals='goals-typechecked', templates='templates-loaded-proofs-pending', project='qcp-complete-with-external-auto-trust', strict='strictly-proved')
        verify_inputs()
        report = dict(mode=args.mode, returncode=code, status=statuses[args.mode] if code == 0 else 'failed', input_sha256=hashes, command=cmd + [name],
            strategy_input_sha256=strategy_hashes,
            trust_conditions=['generated external-auto facts are trusted, not kernel-proved'] if args.mode == 'project' else [])
        if args.assigned_manual:
            report['status'] = 'assigned-group-proved-with-external-auto-trust' if code == 0 else 'failed'
            report['assigned_manual'] = args.assigned_manual
            report['required_splits'] = args.required_split
        report['strategy_correctness'] = next((r[1] for r in metadata_rows if r[0] == 'strategy_correctness'), 'unspecified-in-manifest')
        report['representation_conditions'] = [r[1] for r in metadata_rows if r[0] == 'representation_condition']
        report['library_contracts'] = imported_source_contracts()
        report['proof_placeholder_configuration'] = 'proof-local-only' if args.mode in ('templates', 'project') else 'disabled'
        report['checking_copy_sha256'] = checking_hashes
        report['template_dependency_input_sha256'] = template_inputs
        report['template_dependency_copy_sha256'] = template_copies
        report['checker_sha256'] = checker_inputs[str(Path(__file__))]
        report['checker_support_sha256'] = {Path(n).name: h for n, h in checker_inputs.items() if Path(n).name != Path(__file__).name}
        report['source_dependency_sha256'] = source_inputs
        report['shared_theory_imports'] = shared_imports
        report['shared_theory_input_sha256'] = shared_inputs
        report['strategy_parent_cache'] = heap_cache_info
        report['build_runtime'] = build_runtime
    except (ValueError, StopIteration, OSError) as e:
        report = dict(mode=args.mode, returncode=1, status='failed', error=str(e))
    if diagnostic_summary is not None:
        report['diagnostics'] = diagnostic_summary
    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(json.dumps(report, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')
    print(json.dumps(report, ensure_ascii=False)); return report['returncode']


if __name__ == '__main__': raise SystemExit(main())
