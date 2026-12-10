"""Read Isabelle declaration boundaries without treating comments as commands."""
from pathlib import Path
import hashlib
import re


def tokens(text):
    result = []
    i = 0
    while i < len(text):
        if text[i].isspace(): i += 1
        elif text.startswith('(*', i):
            depth = 1; i += 2
            while depth and i < len(text):
                if text.startswith('(*', i): depth += 1; i += 2
                elif text.startswith('*)', i): depth -= 1; i += 2
                else: i += 1
            if depth: raise ValueError('unterminated comment')
        elif text[i] == '"':
            start = i; i += 1
            while i < len(text):
                if text[i] == '\\' and i + 1 < len(text) and text[i + 1] in '\\"': i += 2
                elif text[i] == '"': i += 1; break
                else: i += 1
            else: raise ValueError('unterminated string')
            result.append((text[start:i], start, i))
        elif text.startswith('\\<open>', i) or text[i] == '‹':
            start = i
            opening = '\\<open>' if text.startswith('\\<open>', i) else '‹'
            closing = '\\<close>' if opening == '\\<open>' else '›'
            depth = 1; i += len(opening)
            while depth and i < len(text):
                if text.startswith('\\<open>', i) or text[i] == '‹':
                    step = 7 if text.startswith('\\<open>', i) else 1
                    depth += 1; i += step
                elif text.startswith('\\<close>', i) or text[i] == '›':
                    step = 8 if text.startswith('\\<close>', i) else 1
                    depth -= 1; i += step
                else: i += 1
            if depth: raise ValueError('unterminated cartouche')
            result.append((text[start:i], start, i))
        else:
            value = re.match(r"[A-Za-z_][\w'.]*|[^\s]", text[i:]).group()
            result.append((value, i, i + len(value))); i += len(value)
    return result


def text_declarations(text):
    ts = tokens(text); result = []
    outer={'lemma','theorem','corollary','end','context','locale','definition','lemmas','method','interpretation','sublocale','ML','setup','local_setup','text','section','notation','unbundle','declare','bundle','syntax','translations'}
    outer.update({'named_theorems', 'hide_fact', 'hide_const', 'hide_type', 'type_synonym',
                  'datatype', 'typedecl', 'record', 'fun', 'function', 'primrec', 'abbreviation',
                  'instantiation', 'instance', 'class', 'notepad', 'experiment', 'include',
                  'thm', 'term', 'typ', 'chapter', 'subsection', 'subsubsection', 'paragraph',
                  'text_raw', 'ML_file', 'axiomatization', 'axioms', 'oracle', 'declaration',
                  'attribute_setup', 'method_setup'})
    i = 0
    while i < len(ts):
        word, start, _ = ts[i]
        if word not in ('lemma', 'theorem', 'corollary'):
            i += 1
            continue
        name = ts[i + 1][0]; j = i + 2
        while j < len(ts) and ts[j][0] not in ('using', 'unfolding', 'apply', 'by', 'proof', 'sorry', 'oops'):
            if ts[j][0] in ('lemma', 'theorem', 'end'): raise ValueError('missing proof body: ' + name)
            j += 1
        if j == len(ts): raise ValueError('missing proof body: ' + name)
        header = [t[0] for t in ts[i:j]]
        k=j
        while ts[k][0] in ('using', 'unfolding'):
            k+=1
            while k<len(ts) and ts[k][0] not in ('by','proof','apply','sorry','oops'): k+=1
        if k==len(ts): raise ValueError('unfinished proof: '+name)
        form=ts[k][0]
        if form in ('sorry','oops'): end=ts[k][2]
        elif form=='proof':
            depth=1;k+=1
            while k<len(ts) and depth:
                if ts[k][0]=='proof': depth+=1
                elif ts[k][0]=='qed': depth-=1
                k+=1
            if depth: raise ValueError('unfinished structured proof: '+name)
            end=ts[k-1][2]
        elif form=='apply':
            while k<len(ts) and ts[k][0] not in ('done','by','sorry','oops'):
                if ts[k][0] in outer: raise ValueError('unfinished apply proof: '+name)
                k+=1
            if k==len(ts): raise ValueError('unfinished apply proof: '+name)
            if ts[k][0]=='by':
                k+=1
                while k<len(ts) and ts[k][0] not in outer: k+=1
                end=ts[k-1][2]
            else: end=ts[k][2]
        else:
            k+=1
            while k<len(ts) and ts[k][0] not in outer: k+=1
            end=ts[k-1][2]
        result.append(dict(name=name, start=start, body_start=ts[j][1], end=end, header=header,
            statement_sha256=hashlib.sha256(' '.join(header).encode()).hexdigest()))
        while i < len(ts) and ts[i][1] < end:
            i += 1
    return result


def declarations(path):
    return text_declarations(Path(path).read_text(encoding='utf-8'))


def omit_unused_split_drafts(text, names):
    """Omit only registered, unused proof drafts; never touch goal definitions.

    The caller obtains names from the immutable generator role manifest. An
    already completed proof is preserved. Primary obligations are never passed
    here; their theorem registration and kernel acceptance remain mandatory.
    """
    wanted = {'proof_of_' + name for name in names}
    for item in reversed(text_declarations(text)):
        body = [t[0] for t in tokens(text[item['body_start']:item['end']])]
        if item['name'] in wanted and body == ['sorry']:
            text = text[:item['start']] + text[item['end']:]
    return text


def check_edit(before, after):
    left, right = declarations(before), declarations(after)
    if [(d['name'], d['statement_sha256']) for d in left] != [(d['name'], d['statement_sha256']) for d in right]:
        raise ValueError('declaration identity, statement or registration changed')
    def skeleton(path):
        text = Path(path).read_text(encoding='utf-8'); ds = declarations(path)
        for d in reversed(ds): text=text[:d['body_start']]+' __PROOF_BODY__ '+text[d['end']:]
        return [t[0] for t in tokens(text)]
    if skeleton(before) != skeleton(after): raise ValueError('imports, contexts or non-proof declarations changed')
    return left


def main():
    import argparse,json
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('source',type=Path);p.add_argument('--compare',type=Path)
    p.add_argument('--output',type=Path);args=p.parse_args()
    if args.compare: check_edit(args.compare,args.source)
    text=args.source.read_text(encoding='utf-8');rows=declarations(args.source)
    for row in rows:
        for field in ('start','body_start','end'):
            row[field+'_line']=text.count('\n',0,row[field])+1
    result=dict(file=str(args.source.resolve()),file_sha256=hashlib.sha256(args.source.read_bytes()).hexdigest(),
        offset_unit='decoded UTF-8 character',declarations=rows)
    rendered=json.dumps(result,ensure_ascii=False,indent=2)+'\n'
    if args.output: args.output.write_text(rendered,encoding='utf-8')
    else: print(rendered,end='')


if __name__=='__main__': main()
