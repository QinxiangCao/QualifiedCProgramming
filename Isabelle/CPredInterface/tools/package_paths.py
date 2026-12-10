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
    # Rebuild the generated sessions clause; theory bodies are never rewritten.
    text = re.sub(r'^  sessions[^\n]*\n', '', text, flags=re.M)
    if sessions:
        text = text.replace('  theories ', '  sessions ' + ' '.join('"' + s + '"' for s in sessions) + '\n  theories ', 1)
    root.write_text(text, encoding='utf-8', newline='\n')
    files = directory / 'ISABELLE_FILES.tsv'
    rows = [line.split('\t') for line in files.read_text(encoding='utf-8').splitlines()]
    files.write_text(''.join(name + '\t' + (digest(root) if name == 'ROOT' else value) + '\n' for name, value in rows), encoding='utf-8', newline='\n')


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
