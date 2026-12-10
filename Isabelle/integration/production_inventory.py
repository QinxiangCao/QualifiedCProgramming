"""ROOT-backed project theory inventory and complete integration imports."""
from __future__ import annotations
import argparse, csv, hashlib, json, re
from pathlib import Path

HERE = Path(__file__).resolve().parent
ISA = HERE.parent
ROOTS = dict(proper_support='Proper_Support', Common='SimpleC_Common', listlib='ListLib', SumLib='SumLib', compcert_lib='CompCert_Lib',
             sets='SetsClass', MaxMinLib='MaxMinLib', GraphLib='GraphLib', algorithms='Algorithms', fixedpoints='FP', auxlibs='AUXLib', MonadLib='MonadLib', tracelib='TraceLib', cdcllib='CDCLLib', unifysl='Unifysl',
             **{'SeparationLogic/Support/ieee_support':'SimpleC_IEEE_Support','SeparationLogic':'SimpleC_SL',
                'CPredInterface':'SimpleC_Printer_Interface'})
TOK = re.compile(r'"([^"\n]*)"|([^\s]+)')

def clean(text):
    depth = 0; out = []; i = 0
    while i < len(text):
        pair = text[i:i+2]
        if pair == '(*': depth += 1; out.extend('  '); i += 2
        elif pair == '*)' and depth: depth -= 1; out.extend('  '); i += 2
        else: out.append(text[i] if not depth or text[i] == '\n' else ' '); i += 1
    if depth: raise ValueError('Unclosed comment')
    return ''.join(out)

def words(text):
    return [a or b for a,b in TOK.findall(text)]

def inventory():
    records = {}; declared = {}; by_path = {}; all_files = {}; canonical_paths = set()
    for directory, session in ROOTS.items():
        base = ISA/directory
        root = clean((base/'ROOT').read_text(encoding='utf-8'))
        block = next((b for b in re.split(r'(?m)(?=^session\s)', root)
                      if re.match(r'session\s+"?'+re.escape(session)+r'"?(?=\s)', b)), None)
        if block is None: raise ValueError(f'Missing production session {session}')
        directories = [base]
        dm = re.search(r'\bdirectories\s+(.*?)(?=\btheories\b|$)', block, re.S)
        if dm: directories += [base/p for p in words(dm[1])]
        tm = re.search(r'\btheories\s+(.*?)(?=\b(?:document_files|export_files|export_classpath)\b|$)', block, re.S)
        if not tm or '[' in tm[1]: raise ValueError(f'Unsupported ROOT theory section: {session}')
        paths = []
        for name in words(tm[1]):
            found = { (d/(name+'.thy')).resolve() for d in directories if (d/(name+'.thy')).is_file() }
            if len(found) != 1: raise ValueError(f'Ambiguous/missing ROOT theory {session}:{name}: {found}')
            paths += list(found)
        declared[session] = paths
        candidate_paths=set(base.rglob('*.thy'))
        # ROOT may own theories in an explicitly declared sibling directory.
        # Do not recursively absorb another session rooted below that sibling.
        for directory_path in directories:
            if not directory_path.resolve().is_relative_to(base.resolve()):
                candidate_paths.update(directory_path.glob('*.thy'))
        nested_roots=[(ISA/other).resolve() for other in ROOTS
                      if other != directory and (ISA/other).resolve().is_relative_to(base.resolve())]
        for path in sorted(candidate_paths):
            path=path.resolve()
            if any(path.is_relative_to(nested) for nested in nested_roots):
                continue
            relative = path.relative_to(ISA)
            if 'maintenance' in relative.parts or 'reviews' in relative.parts:
                continue
            category = 'test' if 'Tests' in relative.parts else 'example' if 'Examples' in relative.parts else 'inactive'
            all_files[str(path.relative_to(ISA)).replace('\\','/')] = category
            if category != 'inactive' or '_diagnostic' in relative.parts: continue
            text = clean(path.read_text(encoding='utf-8'))
            m = re.search(r'^\s*theory\s+(\S+).*?\bimports\s+(.*?)\bbegin\b', text, re.S)
            if not m: continue  # Unreferenced scratch files are not production inputs.
            name = m[1].strip('"'); full = session+'.'+name
            record = dict(name=full, basename=name, session=session,
                path=str(path.relative_to(ISA)).replace('\\','/'),
                sha256=hashlib.sha256(path.read_bytes()).hexdigest(), raw_imports=words(m[2]))
            by_path[path.resolve()] = record
            if path.parent in {d.resolve() for d in directories} or path in paths:
                canonical_paths.add(path)
    active = set(); edges = {}
    def visit(path):
        if path not in by_path:
            raise ValueError(f'Unsupported active theory header: {path}')
        record = by_path[path]; name = record['name']
        if name in records and records[name]['path'] != record['path']:
            raise ValueError(f'Duplicate active theory {name}: {records[name]["path"]}, {record["path"]}')
        if name in active: return
        records[name] = record
        active.add(name); edges[name] = []
        for token in record['raw_imports']:
            local = ((ISA/record['path']).parent/(token+'.thy')).resolve()
            if local in by_path: target_path = local
            elif local.is_file():
                raise ValueError(f'Unsupported or excluded active import {name}: {token}')
            else:
                candidates = [p for p in canonical_paths if by_path[p]['name'] in {token,record['session']+'.'+token}]
                if not candidates:
                    candidates = [p for p in canonical_paths if by_path[p]['basename'] == token]
                if len(candidates)>1: raise ValueError(f'Ambiguous import {name}: {token}')
                if candidates: target_path = candidates[0]
                elif '/' in token or token.split('.')[0] in ROOTS.values():
                    raise ValueError(f'Unresolved project import {name}: {token}')
                else: continue
            edges[name].append(by_path[target_path]['name']); visit(target_path)
    for paths in declared.values():
        for path in paths: visit(path)
    basenames = {}
    for name in sorted(active):
        r = records[name]
        if r['basename'] in basenames: raise ValueError(f'Theory basename collision: {name}, {basenames[r["basename"]]}')
        basenames[r['basename']] = name
        r['imports'] = sorted(edges[name]); r.pop('raw_imports')
        r['category'] = 'production'
        all_files[r['path']] = r['category']
    parents = {p for ps in edges.values() for p in ps}
    return dict(schema=1, theories=[records[n] for n in sorted(active)],
        entrypoints=sorted(active-parents), files=[dict(path=p,category=c) for p,c in sorted(all_files.items())])

def theory(data):
    imports = '\n'.join('    '+name for name in data['entrypoints'])
    names = ',\n      '.join(json.dumps(r['name']) for r in data['theories'])
    return '''theory Library_Integration
  imports
'''+imports+'''
begin

text \\<open>Generated from active production ROOT declarations and project imports.
  The expected ancestor set and oracle scan share the same inventory.\\<close>

ML \\<open>
  val thy = @{theory};
  fun integration_checkpoint stage = writeln stage;
  val _ = integration_checkpoint "entered integration theory";
  val expected = [
      '''+names+'''];
  val actual = map Context.theory_long_name (Context.ancestors_of thy);
  val missing = subtract (op =) actual expected;
  val _ = if null missing then () else error ("missing production ancestors: " ^ commas missing);
  val _ = integration_checkpoint "ancestor coverage checked";
  val space = Facts.space_of (Global_Theory.facts_of thy);
  fun owned ((name, _), _) = member (op =) expected
    (#theory_long_name (Name_Space.the_entry space name));
  val facts = filter owned (Global_Theory.all_thms_of thy false);
  val _ = integration_checkpoint ("oracle scan: " ^ string_of_int (length facts) ^ " facts");
  val oracles = Thm_Deps.all_oracles (map (Thm.transfer thy o #2) facts);
  val _ = if null oracles then () else
    (case find_first (fn (_, th) => not (null (Thm_Deps.all_oracles [Thm.transfer thy th]))) facts of
       SOME ((name, _), _) => error ("production fact closure contains oracles: " ^ name)
     | NONE => error "production fact closure contains unidentified oracles");
  val _ = writeln ("Integration coverage: " ^ string_of_int (length expected) ^
    " production theories; " ^ string_of_int (length facts) ^ " facts; zero oracles");
  val _ = integration_checkpoint "complete: coverage and oracle scan";
\\<close>

end
'''

def main():
    parser=argparse.ArgumentParser(); parser.add_argument('mode', choices=['generate','check'])
    args=parser.parse_args(); data=inventory()
    artifacts={HERE/'PRODUCTION_THEORIES.json':json.dumps(data,ensure_ascii=False,indent=2)+'\n',
               HERE/'Library_Integration.thy':theory(data)}
    for path, content in artifacts.items():
        if args.mode=='generate': path.write_text(content,encoding='utf-8',newline='\n')
        elif not path.is_file() or path.read_text(encoding='utf-8')!=content: raise SystemExit(f'Stale integration inventory: {path.name}')
    print(f'ROOT-backed integration: {len(data["theories"])} theories, {len(data["entrypoints"])} import entrypoints')
if __name__=='__main__': main()
