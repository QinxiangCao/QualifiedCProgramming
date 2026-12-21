"""Portable package discovery; acceptance always rechecks sources and proofs."""
import hashlib
import json
from pathlib import Path, PurePosixPath
import posixpath
import re
import os

REPO = Path(__file__).resolve().parents[3]


def strategy_publication_index(root, directory):
    root, directory = Path(root).resolve(), Path(directory).resolve()
    relative = directory.relative_to(root).as_posix()
    return root / 'reports/strategy-publications' / (hashlib.sha256(relative.encode('utf-8')).hexdigest() + '.json')


def strategy_task_record(root, directory):
    """Read active publication identity or a content-bound completed-task archive."""
    from package_replay import snapshot
    root, directory = Path(root).resolve(), Path(directory).resolve()
    if not directory.is_relative_to(root):
        raise ValueError('strategy directory escapes repository')
    current = snapshot(directory)
    local = directory / 'STRATEGY_TASK.json'
    if local.is_file():
        return json.loads(local.read_text(encoding='utf-8'))
    candidates, claimed = [], False
    reports = root / 'reports'
    paths = sorted(reports.glob('*/strategy-publication.json'))
    paths += sorted(reports.glob('*/final-check/generated-metadata/STRATEGY_TASK.json'))
    index = strategy_publication_index(root, directory)
    selected = None
    if index.is_file():
        if any(p.is_symlink() or p.is_junction() for p in (index, *index.parents) if p.is_relative_to(root)):
            raise ValueError('linked strategy publication registration')
        selected = json.loads(index.read_text(encoding='utf-8'))
        name = selected.get('archive', '')
        archive = (root/name).resolve()
        if (selected.get('format') != 1 or selected.get('formal_directory') != directory.relative_to(root).as_posix()
                or not name.startswith('reports/') or '..' in Path(name).parts
                or not archive.is_relative_to(reports) or not archive.is_file()
                or digest(archive) != selected.get('sha256')):
            raise ValueError('invalid current strategy publication registration')
        paths = [archive]
    for path in paths:
        report = path.parent if path.name == 'strategy-publication.json' else path.parents[2]
        state_path = report / 'controller_state.json'
        if not state_path.is_file():
            continue
        state = json.loads(state_path.read_text(encoding='utf-8'))
        if state.get('target_files', {}).get('formal_directory') != directory.relative_to(root).as_posix():
            if selected:
                raise ValueError('registered strategy directory differs')
            continue
        if state_path.is_symlink():
            raise ValueError('linked strategy task state')
        if selected and selected.get('run_id') != state.get('run_id'):
            raise ValueError('registered strategy task differs')
        claimed = True
        if any(p.is_symlink() or p.is_junction() for p in (path, *path.parents) if p.is_relative_to(root)):
            raise ValueError('linked strategy task archive')
        if state.get('backend') != 'isabelle' or state.get('task_kind') != 'strategy' or state.get('phase') != 'done':
            raise ValueError('strategy archive requires a completed independent task')
        if path.name == 'strategy-publication.json':
            archived = json.loads(path.read_text(encoding='utf-8'))
            if archived.get('format') != 1 or archived.get('run_id') != state.get('run_id'):
                raise ValueError('invalid strategy publication archive')
            identity, expected = archived.get('identity'), archived.get('package')
        else:
            archived = json.loads((path.parent / 'cleanup.json').read_text(encoding='utf-8'))
            from_marker = json.loads(path.read_text(encoding='utf-8'))
            names = archived.get('names', [])
            if (archived.get('status') != 'committed' or archived.get('run_id') != state.get('run_id')
                    or 'STRATEGY_TASK.json' not in names
                    or digest(path) != archived.get('package', {}).get('STRATEGY_TASK.json')):
                raise ValueError('invalid archived strategy task identity')
            identity = from_marker
            expected = {name: value for name, value in archived['package'].items() if name not in names}
        options = state.get('backend_options', {})
        wanted = dict(format=1, run_id=state.get('run_id'), version=options.get('strategy_version'),
                      layout=options.get('strategy_layout'), source=state['target_files'].get('source_file'),
                      arch=options.get('arch'), endian=options.get('endian'), session=options.get('session'))
        if identity != wanted:
            raise ValueError('strategy archive differs from its task identity')
        if expected == current:
            candidates.append(identity)
    unique = {json.dumps(value, sort_keys=True): value for value in candidates}
    if len(unique) > 1:
        raise ValueError('ambiguous completed strategy publication identity')
    if claimed and not candidates:
        raise ValueError('strategy package differs from its completed publication archive')
    return next(iter(unique.values()), None)


def source_dependencies(source, include_dirs=()):
    """Conservative quoted-header closure for task preparation and freezing.

    The native manifest supplies the authoritative parsed-file list at generation.
    This discovery never interprets annotations or invents a symbol binding.
    """
    pending = [Path(source).resolve()]
    found = []
    include_dirs = [Path(p).resolve() for p in include_dirs]
    while pending:
        path = pending.pop(0)
        if path in found: continue
        if not path.is_file(): raise ValueError('missing source dependency: ' + str(path))
        found.append(path)
        text = path.read_text(encoding='utf-8')
        # Remove comments without confusing comment delimiters in C literals.
        pattern = r'"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|/\*.*?\*/|//[^\n]*'
        text = re.sub(pattern, lambda m: ('\n' * m[0].count('\n') if m[0].startswith(('/',)) else m[0]), text, flags=re.S)
        for name in re.findall(r'^\s*#\s*include\s*["<]([^">\n]+)[">]', text, re.M):
            candidate = next((base / name for base in [path.parent, *include_dirs] if (base / name).is_file()), None)
            # Conditional and macro includes are decided by the native frontend.
            if candidate is None: continue
            pending.append(candidate.resolve())
    return found


def theory_imports(text):
    from proof_manifest import tokens
    words = [t[0] for t in tokens(text)]
    result=[]
    for index,word in enumerate(words):
        if word != 'theory': continue
        try: end=words.index('begin',index)
        except ValueError: raise ValueError('invalid theory header')
        header=words[index:end]
        if 'imports' not in header: raise ValueError('missing theory imports')
        for name in header[header.index('imports')+1:]:
            if name in ('keywords','abbrevs'): break
            result.append(name.strip('"'))
    if not result: raise ValueError('invalid theory header')
    return result


def annotated_theories(paths):
    names = []
    pattern = re.compile(r'"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|/\*@(?P<block>.*?)\*/|//@(?P<line>[^\n]*)|/\*.*?\*/|//[^\n]*', re.S)
    for path in paths:
        for match in pattern.finditer(Path(path).read_text(encoding='utf-8')):
            body = match.group('block') if match.group('block') is not None else match.group('line')
            if body is None: continue
            command = re.fullmatch(r'\s*Import\s+Isabelle\s+imports\s+(.+?)\s*', body, re.S)
            if not command: continue
            for quoted, bare in re.findall(r'"([^"\n]+)"|([^\s"]+)', command[1]):
                name = quoted or bare
                if name not in names: names.append(name)
    return names


def application_session_directories(root):
    """Locate application session owners from ROOT declarations, not theory leaves."""
    from proof_manifest import tokens
    isa = Path(root) / 'Isabelle'
    if not isa.is_dir(): return {}
    production = set()
    if (isa / 'ROOTS').is_file():
        production = {(isa / line.strip().strip('"')).resolve() for line in
                      (isa / 'ROOTS').read_text(encoding='utf-8').splitlines()
                      if line.strip() and not line.lstrip().startswith('#')}
    result = {}
    for directory, children, names in os.walk(isa):
        children[:] = [n for n in children if not n.startswith('.') and
                       n not in {'maintenance', 'context_closeout', 'declaration_audit', 'reviews'}
                       and not (Path(directory)/n).is_symlink() and not (Path(directory)/n).is_junction()]
        if 'ROOT' not in names or Path(directory).resolve() in production: continue
        words = [word.strip('"') for word, _, _ in tokens((Path(directory)/'ROOT').read_text(encoding='utf-8'))]
        starts = [i for i, word in enumerate(words) if word == 'session']
        for begin, end in zip(starts, starts[1:]+[len(words)]):
            block = words[begin:end]
            if len(block) < 3 or '=' not in block: continue
            header = block[:block.index('=')]
            base = Path(directory) / (header[header.index('in')+1] if 'in' in header else '')
            directories = [base]
            if 'directories' in block:
                tail = block[block.index('directories')+1:]
                for word in tail:
                    if word in {'theories','document_files','export_files','sessions','options'}: break
                    directories.append(base/word)
            result.setdefault(block[1], []).extend(p.resolve() for p in directories)
    return result


def annotated_library_files(root, source_paths, preferred=(), *, local_only=False, local_session=None):
    """Resolve source annotations to library inputs and their session ownership."""
    return imported_library_files(root, annotated_theories(source_paths), preferred,
                                  local_only=local_only, local_session=local_session)


def imported_library_files(root, names, preferred=(), *, local_only=False, local_session=None):
    """Track imported application sources; stage only theories owned by this session."""
    root = Path(root)
    def belongs_here(name):
        return '.' not in name or name.rsplit('.', 1)[0] == local_session
    pending = [(name, belongs_here(name), None) for name in names]
    result, seen = [], set()
    local = set()
    sessions = None
    excluded = {'maintenance', 'context_closeout', 'declaration_audit', '.local'}
    def strategy_session(path):
        for name in ('STRATEGY_TASK.json', 'PUBLIC_STRATEGY_PACKAGE.json'):
            marker = path.parent / name
            if marker.is_file():
                return json.loads(marker.read_text(encoding='utf-8')).get('session')
        return None

    def is_published_copy(path):
        # Strategy output directories keep their role before publication too.
        # A new owner marker must not change which identical source is selected.
        if (path.is_relative_to(root / 'Isabelle')
                and 'Strategies' in path.relative_to(root / 'Isabelle').parts[:-1]):
            return True
        if any((path.parent / name).is_file() for name in
               ('STRATEGY_TASK.json', 'PUBLIC_STRATEGY_PACKAGE.json')):
            return True
        for name in ('LIBRARY_SUPPORT_INPUTS.json', 'SUPPORT_INPUTS.json'):
            receipt = path.parent / name
            if receipt.is_file():
                for row in json.loads(receipt.read_text(encoding='utf-8')):
                    if row.get('copy') == path.name and row.get('source') != path.relative_to(root).as_posix():
                        return True
        return False
    while pending:
        name, staged, parent = pending.pop(0)
        if (name, staged, parent) in seen: continue
        seen.add((name, staged, parent))
        session = name.rsplit('.', 1)[0] if '.' in name else None
        if session and sessions is None: sessions = application_session_directories(root)
        owned = sessions.get(session, []) if session else []
        if session and not owned and not name.startswith('Strategy_'): continue
        leaf = name.rsplit('.', 1)[-1]
        if leaf.endswith(('_goal', '_proof', '_proof_auto', '_proof_manual', '_proof_lib', '_goal_check')):
            raise ValueError('library cannot import generated proof or contract: ' + name)
        exact_local = not session and parent is not None and (parent/(leaf+'.thy')).is_file()
        candidates = [p/(leaf+'.thy') for p in owned if (p/(leaf+'.thy')).is_file()]
        if owned:
            candidates = list(dict.fromkeys(candidates))
            if len(candidates) != 1: raise ValueError('missing or ambiguous session theory: ' + name)
        else:
            candidates = ([parent/(leaf+'.thy')] if exact_local else
                          [Path(p) / (leaf + '.thy') for p in preferred if (Path(p) / (leaf + '.thy')).is_file()])
        if not owned and not exact_local and (not candidates or all(is_published_copy(p) for p in candidates)):
            candidates = list(dict.fromkeys(candidates + [p for p in (root / 'Isabelle').rglob(leaf + '.thy')
                          if not excluded.intersection(p.relative_to(root).parts)
                          and not any(part.startswith('.') for part in p.relative_to(root).parts)]))
        if not candidates and name in {'Main', 'Pure'}:
            continue
        if not candidates: raise ValueError('missing explicitly imported case theory: ' + name)
        if any(not p.resolve().is_relative_to(root.resolve()) for p in candidates):
            raise ValueError('case theory escapes repository: ' + name)
        if len({p.read_bytes() for p in candidates}) != 1:
            raise ValueError('ambiguous case theory copies: ' + name)
        originals = [p for p in candidates if not is_published_copy(p)]
        session_sources = [p for p in candidates if session and strategy_session(p) == session]
        source = candidates[0] if owned else sorted(originals or session_sources or candidates)[0]
        if source not in result: result.append(source)
        if staged: local.add(source)
        pending.extend((child, staged and belongs_here(child), source.parent)
                       for child in theory_imports(source.read_text(encoding='utf-8')))
    return [p for p in result if not local_only or p in local]


def imported_sessions(directory, theories=None):
    directory = Path(directory)
    pending = list(theories) if theories is not None else list(directory.glob('*.thy'))
    seen, sessions = set(), []
    while pending:
        path = Path(pending.pop(0))
        if path in seen: continue
        seen.add(path)
        for name in theory_imports(path.read_text(encoding='utf-8')):
            if '.' in name:
                session = name.rsplit('.', 1)[0]
                if session not in sessions and session != 'SimpleC_Printer_Interface': sessions.append(session)
            elif (directory / (name + '.thy')).is_file(): pending.append(directory / (name + '.thy'))
    return sessions


def finalize_generated_imports(directory):
    """Complete ROOT dependencies from the actual neighboring library imports."""
    directory = Path(directory)
    sessions = imported_sessions(directory)
    root = directory / 'ROOT'
    text = root.read_text(encoding='utf-8')
    files = directory / 'ISABELLE_FILES.tsv'
    rows = [line.split('\t') for line in files.read_text(encoding='utf-8').splitlines()]
    # Programs and their independent strategy sessions can carry identical
    # generated theories. Register each shared name once, in its declared owner.
    if any(name.endswith('_strategy_goal.thy') for name, _ in rows):
        config = Path(__file__).resolve().parents[1] / 'config/shared_programs.json'
        owners = json.loads(config.read_text(encoding='utf-8'))
        session = re.match(r'^session\s+"?(\w+)"?\s*=', text)
        shared = owners.get(session[1], []) if session else []
        registered = [name for name in shared if name + '.thy' in dict(rows)]
        if registered:
            names = ''.join(name + ' (global) ' for name in registered)
            text = text.replace('  theories ' + names, '  theories ', 1)
            text = text.replace('  theories ', '  theories ' + names, 1)
    # Rebuild the generated sessions clause; theory bodies are never rewritten.
    text = re.sub(r'^  sessions[^\n]*\n', '', text, flags=re.M)
    if sessions:
        text = text.replace('  theories ', '  sessions ' + ' '.join('"' + s + '"' for s in sessions) + '\n  theories ', 1)
    root.write_text(text, encoding='utf-8', newline='\n')
    files.write_text(''.join(name + '\t' + (digest(root) if name == 'ROOT' else value) + '\n' for name, value in rows), encoding='utf-8', newline='\n')


HEADER_OWNERSHIP_RECEIPT = 'HEADER_OWNERSHIP.json'
_HEADER_THEORY = r"[A-Za-z][A-Za-z0-9_'.-]*\.[A-Za-z][A-Za-z0-9_']*"


def _header_row(row):
    if (len(row) != 7 or row[0] not in ('header_definition', 'header_import')
            or not re.fullmatch(r'[0-9a-f]{64}', row[2])
            or row[3] not in ('32', '64') or row[4] not in ('big', 'little')
            or not re.fullmatch(_HEADER_THEORY, row[5])
            or not re.fullmatch(r'[0-9a-f]{64}', row[6])):
        raise ValueError('invalid generated header ownership row')
    source = Path(row[1]).resolve()
    if not source.is_file() or digest(source) != row[2]:
        raise ValueError('header owner source missing or changed: ' + str(source))
    return dict(kind=row[0], source=str(source), sha256=row[2], arch=row[3],
                endian=row[4], theory=row[5], fingerprint=row[6])


def _validate_header_input_sources(inputs):
    result = {}
    for row in inputs:
        path = Path(row['path']).resolve()
        expected = row['sha256']
        if (not re.fullmatch(r'[0-9a-f]{64}', expected) or not path.is_file()
                or digest(path) != expected):
            raise ValueError('header generation input missing or changed: ' + str(path))
        key = str(path)
        if key in result and result[key] != expected:
            raise ValueError('conflicting header generation source identities')
        result[key] = expected
    return [dict(path=path, sha256=sha) for path, sha in sorted(result.items())]


def read_header_ownership(directory):
    """Validate ownership, not strategy proofs; no local-copy identity inference."""
    directory = Path(directory).resolve()
    root = directory / 'ROOT'
    manifest = directory / 'ISABELLE_GOALS.tsv'
    receipt = directory / HEADER_OWNERSHIP_RECEIPT
    if not root.is_file():
        raise ValueError('header owner package has no ROOT: ' + str(directory))
    from proof_manifest import tokens
    words = [t[0].strip('"') for t in tokens(root.read_text(encoding='utf-8'))]
    sessions = [words[i + 1] for i, word in enumerate(words[:-1]) if word == 'session']
    if len(sessions) != 1:
        raise ValueError('header owner package requires one session')
    saved = json.loads(receipt.read_text(encoding='utf-8')) if receipt.is_file() else None
    if saved is not None and (saved.get('format') != 1 or saved.get('session') != sessions[0]
                              or saved.get('root_sha256') != digest(root)):
        raise ValueError('header ownership receipt differs from package ROOT')
    if manifest.is_file():
        rows = [line.split('\t') for line in manifest.read_text(encoding='utf-8').splitlines()]
        records = [_header_row(row) for row in rows if row[0] in ('header_definition', 'header_import')]
        if records and (['interface_version', '6'] not in rows or ['input_mode', 'source-annotations'] not in rows):
            raise ValueError('header ownership requires native interface version 6')
        files_path = directory / 'ISABELLE_FILES.tsv'
        if not files_path.is_file():
            raise ValueError('header owner package has no generated-file manifest')
        file_rows = [line.split('\t') for line in files_path.read_text(encoding='utf-8').splitlines()]
        if any(len(row) != 2 for row in file_rows) or len({row[0] for row in file_rows}) != len(file_rows):
            raise ValueError('invalid header owner file manifest')
        files = dict(file_rows)
        if files.get('ROOT') != digest(root):
            raise ValueError('header owner ROOT digest mismatch')
        if records and files.get('ISABELLE_GOALS.tsv') != digest(manifest):
            raise ValueError('header owner native manifest digest mismatch')
        profile = [row[1] for row in rows if row[0] == 'profile' and len(row) == 2]
        source_inputs = {(str(Path(r[1]).resolve()), r[2]) for r in rows
                         if len(r) == 3 and r[0] == 'input_dependency'}
        primary_inputs = [r[1] for r in rows if len(r) == 2 and r[0] == 'input']
        primary_hashes = [r[1] for r in rows if len(r) == 2 and r[0] == 'input_sha256']
        if records and (len(primary_inputs) != 1 or len(primary_hashes) != 1):
            raise ValueError('header package lacks its original generation input')
        all_inputs = [dict(path=path, sha256=sha) for path, sha in source_inputs]
        if len(primary_inputs) == 1 and len(primary_hashes) == 1:
            all_inputs.append(dict(path=primary_inputs[0], sha256=primary_hashes[0]))
        input_sources = _validate_header_input_sources(all_inputs)
        for record in records:
            if (record['source'], record['sha256']) not in source_inputs:
                raise ValueError('header owner is not a registered parsed input')
            expected = 'QCP' + record['arch'] + ('BE' if record['endian'] == 'big' else 'LE')
            if len(profile) != 1 or profile[0] not in (expected, expected + '_String'):
                raise ValueError('header ownership ABI differs from package profile')
    elif saved is not None:
        records = [_header_row([r['kind'], r['source'], r['sha256'], r['arch'], r['endian'], r['theory'], r.get('fingerprint', '')])
                   for r in saved.get('headers', [])]
        files = saved.get('generated_definitions', saved.get('owned_files', {}))
        if 'input_sources' not in saved:
            raise ValueError('header ownership receipt lacks generation input closure; regenerate')
        input_sources = _validate_header_input_sources(saved['input_sources'])
    else:
        raise ValueError('header package has no ownership receipt: ' + str(directory))
    if len({r['source'] for r in records}) != len(records) or len({r['theory'] for r in records}) != len(records):
        raise ValueError('duplicate header source or theory identity in package')
    owned_files = {}
    for record in records:
        session, leaf = record['theory'].rsplit('.', 1)
        if record['kind'] == 'header_definition':
            if session != sessions[0]:
                raise ValueError('header definition belongs to a different session')
            path = directory / (leaf + '.thy')
            expected = files.get(path.name)
            if not expected or not path.is_file() or digest(path) != expected:
                raise ValueError('header definition missing or changed: ' + record['theory'])
            header_words = [t[0].strip('"') for t in tokens(path.read_text(encoding='utf-8'))]
            if header_words[:2] != ['theory', leaf]:
                raise ValueError('header declaration differs from its theory identity')
            owned_files[path.name] = expected
            record['theory_sha256'] = expected
        elif session == sessions[0] or (directory / (leaf + '.thy')).exists():
            raise ValueError('imported header has a local duplicate or local owner identity')
    proof_suffixes = ('_goal.thy', '_goal_check.thy', '_proof_auto.thy',
                      '_proof_manual.thy', '_proof_lib.thy', '_strategy_proof.thy', '_h_program_spec_proof.thy')
    generated_definitions = {}
    for name, expected in files.items():
        if name in owned_files or (name.endswith('.thy') and not name.endswith(proof_suffixes)):
            path = directory / name
            if Path(name).name != name or not path.is_file() or digest(path) != expected:
                raise ValueError('generated definition missing or changed: ' + name)
            generated_definitions[name] = expected
    current = dict(format=1, session=sessions[0], root_sha256=digest(root),
                   headers=records, owned_files=owned_files, generated_definitions=generated_definitions,
                   input_sources=input_sources)
    if saved is not None:
        # Imported theory hashes are validated against their owning package below.
        stable_saved = [{k: v for k, v in r.items() if k != 'owner_package'} for r in saved.get('headers', [])]
        stable_current = [{k: v for k, v in r.items() if k != 'theory_sha256' or r['kind'] == 'header_definition'} for r in records]
        stable_saved = [{k: v for k, v in r.items() if k != 'theory_sha256' or r['kind'] == 'header_definition'} for r in stable_saved]
        if stable_saved != stable_current or saved.get('owned_files') != owned_files:
            raise ValueError('header ownership manifest differs from retained receipt')
        if saved.get('generated_definitions', owned_files) != generated_definitions:
            raise ValueError('generated definitions differ from retained ownership receipt')
        if saved.get('input_sources') != input_sources:
            raise ValueError('header generation input closure differs from retained receipt')
        for current_header, saved_header in zip(records, saved['headers']):
            if current_header['kind'] == 'header_import':
                expected = saved_header.get('theory_sha256', '')
                if not re.fullmatch(r'[0-9a-f]{64}', expected):
                    raise ValueError('imported header receipt lacks its theory digest')
                current_header['theory_sha256'] = expected
                current_header['owner_package'] = saved_header.get('owner_package')
        current['dependencies'] = saved.get('dependencies', [])
    return current


def collect_header_owners(source, includes=(), packages=(), *, arch='32', endian='big',
                          output=None, root=REPO):
    """Resolve canonical owners before native generation, including imported owners."""
    inputs = {str(p.resolve()) for p in source_dependencies(source, includes)}
    output = Path(output).resolve() if output is not None else None
    explicit = {Path(p).resolve() for p in packages}
    registered = {p for paths in application_session_directories(root).values() for p in paths
                  if (p / 'ROOT').is_file()}
    candidates = explicit | registered
    pending = list(sorted(candidates, key=str))
    loaded = {}
    while pending:
        directory = pending.pop(0)
        if directory == output or directory in loaded:
            continue
        if not (directory / HEADER_OWNERSHIP_RECEIPT).is_file() and not (directory / 'ISABELLE_GOALS.tsv').is_file():
            if directory in explicit:
                raise ValueError('explicit header owner package has no receipt: ' + str(directory))
            continue
        # Only inspect unrelated registered packages when their receipt mentions this input.
        marker = directory / HEADER_OWNERSHIP_RECEIPT
        if directory not in explicit and marker.is_file():
            raw = json.loads(marker.read_text(encoding='utf-8'))
            if not any(str(Path(r.get('source', '')).resolve()) in inputs for r in raw.get('headers', [])):
                continue
        elif directory not in explicit:
            text = (directory / 'ISABELLE_GOALS.tsv').read_text(encoding='utf-8')
            rows = [line.split('\t') for line in text.splitlines()]
            if not any(len(r) > 1 and r[0] in ('header_definition', 'header_import')
                       and str(Path(r[1]).resolve()) in inputs for r in rows):
                continue
        record = read_header_ownership(directory)
        loaded[directory] = record
        for dependency in record.get('dependencies', []):
            dep = Path(dependency['directory']).resolve()
            if not (dep / 'ROOT').is_file() or digest(dep / 'ROOT') != dependency['root_sha256']:
                raise ValueError('header owner dependency missing or changed: ' + str(dep))
            explicit.add(dep)
            pending.append(dep)
    owners, identities = {}, {}
    for directory, package in loaded.items():
        for record in package['headers']:
            if record['kind'] != 'header_definition':
                continue
            if (record['arch'], record['endian']) != (arch, endian):
                raise ValueError('header owner ABI mismatch: ' + record['source'])
            key = record['source']
            if key in owners and owners[key]['package'] != directory:
                raise ValueError('multiple header owners for source: ' + key)
            if record['theory'] in identities and identities[record['theory']] != key:
                raise ValueError('header theory identity has multiple C sources')
            identities[record['theory']] = key
            owners[key] = dict(record, package=directory)
    for directory, package in loaded.items():
        for record in package['headers']:
            if record['kind'] == 'header_import':
                owner = owners.get(record['source'])
                if owner is None or any(owner[k] != record[k] for k in ('source', 'sha256', 'arch', 'endian', 'theory', 'fingerprint')):
                    raise ValueError('imported header has no exact owning package: ' + record['theory'])
                if 'theory_sha256' in record and record['theory_sha256'] != owner['theory_sha256']:
                    raise ValueError('imported header theory changed since publication')
    return {source: owner for source, owner in owners.items() if source in inputs}


def validate_header_owner_dependencies(directory, visiting=()):
    """Recheck retained receipts even after temporary native metadata is archived."""
    directory = Path(directory).resolve()
    if directory in visiting:
        raise ValueError('cyclic header ownership dependency')
    package = read_header_ownership(directory)
    dependencies = {}
    for entry in package.get('dependencies', []):
        path = Path(entry['directory']).resolve()
        if path in dependencies or not (path / 'ROOT').is_file() or digest(path / 'ROOT') != entry['root_sha256']:
            raise ValueError('header dependency ROOT missing, changed, or duplicated')
        dependencies[path] = validate_header_owner_dependencies(path, (*visiting, directory))
    for imported in package['headers']:
        if imported['kind'] != 'header_import':
            continue
        owner_path = imported.get('owner_package')
        if not owner_path or Path(owner_path).resolve() not in dependencies:
            raise ValueError('imported header receipt has no retained owner package')
        owner = dependencies[Path(owner_path).resolve()]
        matching = [r for r in owner['headers'] if r['kind'] == 'header_definition'
                    and r['source'] == imported['source']]
        if len(matching) != 1 or any(matching[0][k] != imported[k]
                for k in ('source', 'sha256', 'arch', 'endian', 'theory', 'fingerprint', 'theory_sha256')):
            raise ValueError('imported header source, ABI, theory identity, or bytes changed')
    return package


def finish_header_ownership(directory, owners):
    """Check native owner-map echo and retain an archive-safe ownership receipt."""
    directory = Path(directory).resolve()
    receipt = directory / HEADER_OWNERSHIP_RECEIPT
    # A changed generated package must not inherit a previous ownership receipt.
    previous = receipt.read_bytes() if receipt.is_file() else None
    if previous is not None:
        saved = json.loads(previous)
        if saved.get('root_sha256') != digest(directory / 'ROOT'):
            raise ValueError('existing header ownership differs; regenerate in an isolated package')
    record = read_header_ownership(directory)
    imports = {r['source']: r for r in record['headers'] if r['kind'] == 'header_import'}
    if set(imports) != set(owners):
        raise ValueError('native printer did not echo every requested header owner')
    dependencies = {}
    for source, imported in imports.items():
        owner = owners[source]
        if any(imported[k] != owner[k] for k in ('source', 'sha256', 'arch', 'endian', 'theory', 'fingerprint')):
            raise ValueError('native header import differs from requested owner')
        package = owner['package']
        # Re-read after generation to catch an owner change while native was running.
        current = read_header_ownership(package)
        matched = next((r for r in current['headers'] if r['kind'] == 'header_definition' and r['source'] == source), None)
        if matched is None or any(matched[k] != owner[k] for k in
                ('source', 'sha256', 'arch', 'endian', 'theory', 'fingerprint', 'theory_sha256')):
            raise ValueError('header owner changed during generation')
        imported['theory_sha256'] = owner['theory_sha256']
        imported['owner_package'] = str(package)
        dependencies[str(package)] = dict(directory=str(package), root_sha256=current['root_sha256'])
    record['dependencies'] = list(dependencies.values())
    if record['headers'] or record['generated_definitions']:
        receipt.write_text(json.dumps(record, indent=2) + '\n', encoding='utf-8')
    return record


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def repository_relative(value):
    value = posixpath.normpath(str(value).replace('\\', '/'))
    for prefix in ('QCP_examples/', 'Isabelle/'):
        if value.startswith(prefix): return value
        marker = '/' + prefix
        if marker in value: return prefix + value.split(marker, 1)[1]
    return None


def same_content_path(recorded, expected, directory=None, *, explicit=None, repo=REPO):
    if explicit is not None:
        candidates = [Path(explicit)]
    else:
        normalized = str(recorded).replace('\\', '/')
        candidates = []
        if directory is not None:
            candidates.append(Path(directory) / PurePosixPath(normalized).name)
        relative = repository_relative(recorded)
        if relative:
            candidates.append(Path(repo) / relative)
        # Recognized repository paths cannot fall back to another checkout.
        if not relative:
            candidates.append(Path(recorded))
    for path in candidates:
        if path.is_file() and digest(path) == expected:
            return path.resolve()
    raise ValueError('recorded input missing or changed: ' + str(recorded))





def case_strategy_directories(root, directory):
    root, directory = Path(root).resolve(), Path(directory).resolve()
    sidecar = directory/'STRATEGY_DEPENDENCIES.json'
    if not sidecar.is_file(): return []
    record = json.loads(sidecar.read_text(encoding='utf-8'))
    if record.get('format') != 1: raise ValueError('unsupported strategy dependency manifest')
    result = []
    for relative in record.get('check_directories', []):
        if Path(relative).is_absolute() or '..' in Path(relative).parts:
            raise ValueError('invalid strategy directory')
        path = (root/relative).resolve()
        if not path.is_relative_to(root) or not (path/'ROOT').is_file():
            raise ValueError('missing strategy directory: ' + relative)
        if (path/'ISABELLE_GOALS.tsv').is_file():
            rows = [line.split('\t') for line in (path/'ISABELLE_GOALS.tsv').read_text(encoding='utf-8').splitlines()]
            source = next((r[1] for r in rows if r[0]=='input'), '')
        else:
            owner = strategy_task_record(root, path)
            if owner is None:
                marker = path/'PUBLIC_STRATEGY_PACKAGE.json'
                owner = json.loads(marker.read_text(encoding='utf-8'))
            source = owner.get('source', '')
        if repository_relative(source) not in record.get('strategy_sources', []):
            raise ValueError('strategy source identity mismatch')
        if path in result: raise ValueError('duplicate strategy directory')
        result.append(path)
    if not result: raise ValueError('empty strategy dependency manifest')
    return result
