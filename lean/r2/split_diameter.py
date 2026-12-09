"""Materialize independent low-memory Lean leaves for a generated diameter.

The top module keeps its namespace and mathematical result. Processing splits
only the concrete table/lemma declarations. Every inner assertion and final
composition is elaborated by Lean. Input and output must lie under the project.
"""
import argparse
from pathlib import Path
import re

ROOT=Path(__file__).resolve().parents[1]
OPTIONS='set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'


def module(path,root):
    return '.'.join(path.relative_to(root).with_suffix('').parts)


def chunks(items, limit):
    pending=[]
    size=0
    for item in items:
        weight=len(item.encode())
        if pending and size+weight>limit:
            yield pending
            pending=[]
            size=0
        pending.append(item)
        size+=weight
    if pending:
        yield pending


def divide(source, target, limit=48000, root=ROOT):
    text=source.read_text()
    ns=re.search(r'^namespace ([\w.]+)$',text,re.M)[1]
    targets=[]
    inner=target.parent/(target.stem+'Parts')
    inner.mkdir(parents=True,exist_ok=True)
    def write(path,deps,code,scope=ns):
        imports=''.join('import '+name+'\n' for name in deps)
        path.write_text(imports+f'\nnamespace {scope}\n'+OPTIONS+code.strip()+f'\nend {scope}\n')
        targets.append(path)
        return module(path,root)
    inputs=re.findall(r'^import (\S+)$',text,re.M)
    sections=list(re.finditer(r'^namespace (G\d+)\n(.*?)^end \1$',text,re.M|re.S))
    if not sections or not inputs:
        raise ValueError(f'unsupported diameter module {source}')
    prefix=text[text.index('set_option maxHeartbeats 0')+len('set_option maxHeartbeats 0'):sections[0].start()]
    ready=write(inner/'Common.lean',inputs,prefix.replace('private ',''))
    results=[]
    small=[]
    for s in sections:
        g,body=s.groups()
        if len(body.encode())<=limit:
            small.append(s.group(0))
            continue
        # Tables are shared. Every tile, first-column interval and signed
        # block is independent. Row and class joins only refer to these facts.
        decls=re.split(r'(?m)(?=^(?:private )?(?:def|theorem) )',body)
        tables=[]
        leaves=[]
        joins=[]
        for decl in decls:
            decl=decl.strip()
            if not decl:
                continue
            m=re.match(r'(?:private )?(def|theorem) (\w+)\b',decl)
            if not m:
                raise ValueError(f'unsupported class declaration {decl[:80]}')
            kind,name=m.groups()
            pub=decl.removeprefix('private ')+'\n'
            if kind=='def':
                tables.append(pub)
            elif re.fullmatch(r'(?:first\d+|block\d+|tile\d+_\d+)',name):
                leaves.append(pub)
            else:
                joins.append(pub)
        scoped=ns+'.'+g
        data=write(inner/(g+'Data.lean'),[ready],'\n'.join(tables),scoped)
        parts=[]
        for i,group in enumerate(chunks(leaves,limit)):
            parts.append(write(inner/f'{g}Part{i}.lean',[data],'\n'.join(group),scoped))
        results.append(write(inner/f'{g}.lean',parts or [data],'\n'.join(joins),scoped))
    for i,group in enumerate(chunks(small,limit)):
        results.append(write(inner/f'Group{i}.lean',[ready],'\n'.join(group)))
    after=text[sections[-1].end():]
    ending='end '+ns
    if not after.strip().endswith(ending):
        raise ValueError(f'namespace not closed in {source}')
    tail=after.strip()[:-len(ending)]
    write(target,results,tail)
    return targets


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('source',type=Path)
    p.add_argument('target',type=Path)
    p.add_argument('--bytes',type=int,default=48000)
    p.add_argument('--project',type=Path,default=ROOT)
    args=p.parse_args()
    root=args.project.resolve()
    for name in divide(args.source.resolve(),args.target.resolve(),args.bytes,root):
        print(module(name,root))


if __name__=='__main__':
    main()
