"""Pack or recover the fixed six-column T20 witness stream using only Python stdlib.

The archive stores the four physical coordinates and each original (period,mask).
The resulting text can be submitted directly to full_positive/check.py.
Recover the archived input with `archive.py unpack --out certs.txt`.
To regenerate from the fixed producer use `archive.py pack --input certs.txt
--root NEW_DIRECTORY --manifest NEW_MANIFEST.json`. A manifest identifies the
files and their physical record intervals; the Lean proof consumes the decoded rows.
"""
import argparse
import hashlib
import itertools
import json
import lzma
import os
import sys
import tempfile
from pathlib import Path

ROWS = 6_051_776
NBYTES = 144_187_123
TEXT_SHA256 = '76881319c5c6b8de9d9c61db7ea8d447c1c7e4b37b02ae9e583fa071a60ce19c'
FORMAT = 'T20-positive-delta-v1'
MAGIC = b'T20PD1\x00'
COUNT = 16
LIMIT = 1_500_000
HERE = Path(__file__).resolve().parent


def put_nat(out, x):
    if x < 0:
        raise ValueError('negative unsigned field')
    while x >= 128:
        out.append((x & 127) | 128)
        x >>= 7
    out.append(x)


def get_nat(data, pos):
    n, shift = 0, 0
    while pos < len(data) and shift <= 70:
        byte = data[pos]
        pos += 1
        n |= (byte & 127) << shift
        if byte < 128:
            if shift and not byte:
                raise ValueError('noncanonical unsigned varint')
            return n, pos
        shift += 7
    raise ValueError('truncated or oversized unsigned varint')


def label(d, a, b, c):
    return d << 36 | a << 24 | b << 12 | c


def coordinates(code):
    return code >> 36, (code >> 24) & 4095, (code >> 12) & 4095, code & 4095


def put_chunk(stream, root, i, start, stop, previous_shape, overall):
    dictionary, body = {}, bytearray()
    prev, first, text_bytes, actual = 0, None, 0, 0
    local = hashlib.sha256()
    for line in itertools.islice(stream, stop-start):
        d,a,b,c,q,m = map(int, line.split())
        shape = (d,a,b,c)
        if not (0<a<b<c<d<4096 and 0<q<=64 and 0<m<1<<q):
            raise ValueError('unexpected physical data')
        z = label(*shape)
        if z <= prev or (first is None and previous_shape is not None and shape <= previous_shape):
            raise ValueError('duplicate or unsorted physical record')
        if first is None:
            first = shape
        local.update(line)
        overall.update(line)
        text_bytes += len(line)
        put_nat(body,z-prev)
        put_nat(body,dictionary.setdefault((q,m),len(dictionary)))
        prev = z
        actual += 1
    if actual != stop-start:
        raise ValueError('unexpected short input')
    raw = bytearray(MAGIC)
    put_nat(raw,actual)
    put_nat(raw,len(dictionary))
    for q,m in dictionary:
        put_nat(raw,q)
        put_nat(raw,m)
    raw.extend(body)
    data = lzma.compress(raw,format=lzma.FORMAT_XZ,check=lzma.CHECK_CRC64,preset=6)
    if len(data) > LIMIT:
        raise ValueError(f'chunk needs {len(data)} bytes, limit {LIMIT}')
    path = root/f'part-{i:02}.xz'
    path.write_bytes(data)
    return dict(file=path.name,first_index=start,past_last=stop,rows=actual,first_shape=first,
                last_shape=coordinates(prev),witnesses=len(dictionary),raw_bytes=len(raw),
                compressed_bytes=len(data),sha256=hashlib.sha256(data).hexdigest(),
                text_bytes=text_bytes,text_sha256=local.hexdigest())


def pack(args):
    args.root.parent.mkdir(parents=True,exist_ok=True)
    if args.root.exists() and (not args.root.is_dir() or any(args.root.iterdir())):
        raise ValueError('choose an empty archive destination')
    args.manifest.parent.mkdir(parents=True,exist_ok=True)
    # Building and auditing in a sibling directory leaves a failed run retryable.
    with tempfile.TemporaryDirectory(dir=args.root.parent) as work:
        stage=Path(work)/'packed'
        stage.mkdir()
        overall=hashlib.sha256()
        prev,chunks=None,[]
        with args.input.open('rb') as source:
            for i in range(COUNT):
                start,stop=ROWS*i//COUNT,ROWS*(i+1)//COUNT
                item=put_chunk(source,stage,i,start,stop,prev,overall)
                prev=tuple(item['last_shape'])
                chunks.append(item)
                print(f"{item['file']} {item['rows']} records, {item['compressed_bytes']} bytes",file=sys.stderr,flush=True)
            if source.read(1):
                raise ValueError('unexpected trailing input')
        if overall.hexdigest()!=TEXT_SHA256 or sum(c['text_bytes'] for c in chunks)!=NBYTES:
            raise ValueError('unrecognized source stream')
        manifest=dict(format=FORMAT,rows=ROWS,text_bytes=NBYTES,text_sha256=TEXT_SHA256,
                      compressed_bytes=sum(c['compressed_bytes'] for c in chunks),chunks=chunks)
        decode(stage,manifest,None)
        staged_manifest=None
        try:
            with tempfile.NamedTemporaryFile(mode='w',encoding='utf-8',dir=args.manifest.parent,delete=False) as f:
                staged_manifest=Path(f.name)
                json.dump(manifest,f,indent=2,sort_keys=True)
                f.write('\n')
            os.replace(stage,args.root)
            os.replace(staged_manifest,args.manifest)
        finally:
            if staged_manifest:
                staged_manifest.unlink(missing_ok=True)


def decode(root, manifest, out):
    if (manifest['format'],manifest['rows'],manifest['text_bytes'],manifest['text_sha256']) != (FORMAT,ROWS,NBYTES,TEXT_SHA256):
        raise ValueError('incorrect manifest identity')
    chunks = manifest['chunks']
    if len(chunks) != COUNT or sum(c['compressed_bytes'] for c in chunks) != manifest['compressed_bytes']:
        raise ValueError('incorrect chunk inventory')
    overall = hashlib.sha256()
    total_bytes, total_rows, last = 0,0,None
    all_masks = set()
    for i,item in enumerate(chunks):
        name = f'part-{i:02}.xz'
        lo,hi = ROWS*i//COUNT, ROWS*(i+1)//COUNT
        if (item['file'],item['first_index'],item['past_last'],item['rows']) != (name,lo,hi,hi-lo):
            raise ValueError(f'invalid slice {name}')
        data = (root/name).read_bytes()
        if len(data)!=item['compressed_bytes'] or len(data)>LIMIT or hashlib.sha256(data).hexdigest()!=item['sha256']:
            raise ValueError(f'incorrect compressed bytes for {name}')
        raw = lzma.decompress(data,format=lzma.FORMAT_XZ)
        if not raw.startswith(MAGIC) or len(raw)!=item['raw_bytes']:
            raise ValueError(f'invalid decoded header in {name}')
        size,pos = get_nat(raw,len(MAGIC))
        nkeys,pos = get_nat(raw,pos)
        if size!=hi-lo or nkeys!=item['witnesses'] or not 0<nkeys<=4395:
            raise ValueError(f'incorrect slice/dictionary length in {name}')
        keys=[]
        for _ in range(nkeys):
            q,pos=get_nat(raw,pos)
            m,pos=get_nat(raw,pos)
            if not (0<q<=64 and 0<m<1<<q):
                raise ValueError('invalid dictionary entry')
            keys.append((q,m))
        if len(set(keys)) != nkeys:
            raise ValueError('duplicate dictionary entry')
        all_masks.update(keys)
        prev,buffer=0,bytearray()
        for j in range(size):
            delta,pos=get_nat(raw,pos)
            key,pos=get_nat(raw,pos)
            prev += delta
            shape = coordinates(prev)
            d,a,b,c = shape
            if key>=len(keys) or not delta or not (0<a<b<c<d<4096):
                raise ValueError('invalid row payload')
            if j==0 and (list(shape)!=list(item['first_shape']) or (last is not None and not last<shape)):
                raise ValueError('invalid first shape or shard boundary')
            q,m=keys[key]
            buffer.extend(f'{d} {a} {b} {c} {q} {m}\n'.encode('ascii'))
        last=coordinates(prev)
        if pos!=len(raw) or list(last)!=list(item['last_shape']) or len(buffer)!=item['text_bytes'] or hashlib.sha256(buffer).hexdigest()!=item['text_sha256']:
            raise ValueError(f'round-trip mismatch in {name}')
        overall.update(buffer)
        total_rows+=size
        total_bytes+=len(buffer)
        if out is not None:
            out.write(buffer)
    if (total_rows,total_bytes,overall.hexdigest(),len(all_masks))!=(ROWS,NBYTES,TEXT_SHA256,4395):
        raise ValueError('reconstructed text differs from pinned physical source')
    print(f'archive: {total_rows} rows, {total_bytes} text bytes, sha256={overall.hexdigest()}',file=sys.stderr)


def unpack(args):
    manifest=json.loads(args.manifest.read_text())
    if not args.out:
        decode(args.root,manifest,sys.stdout.buffer)
        return
    args.out.parent.mkdir(parents=True,exist_ok=True)
    dest = None
    try:
        with tempfile.NamedTemporaryFile(dir=args.out.parent,delete=False) as out:
            dest=Path(out.name)
            decode(args.root,manifest,out)
        os.replace(dest,args.out)
    finally:
        if dest:
            dest.unlink(missing_ok=True)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    sub=p.add_subparsers(dest='command',required=True)
    for name in ('pack','unpack'):
        cmd=sub.add_parser(name)
        cmd.add_argument('--root',type=Path,default=HERE/'packed')
        cmd.add_argument('--manifest',type=Path,default=HERE/'archive-manifest.json')
        if name=='pack':
            cmd.add_argument('--input',type=Path,required=True)
        else:
            cmd.add_argument('--out',type=Path,help='omit to emit canonical witness rows on stdout')
    args=p.parse_args()
    (pack if args.command=='pack' else unpack)(args)
