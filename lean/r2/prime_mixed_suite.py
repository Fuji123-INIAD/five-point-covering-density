"""Reconstruct and check all prime ratio domains with surviving modular triangles.

Each bit-packed word is consumed in the Lean enumeration's physical order.
All shapes for missing or incorrect second ratios must pass a verified slope.
"""
import argparse
import json
import math
import os
import re
import subprocess
import sys
import time
from pathlib import Path

sys.dont_write_bytecode = True
from prime_suite import BASE, CERT, OBJS, SRC, check_audit, thin_groups

from prime_batch import is_prime
from prime_mixed import load_book


def mixed_diameters():
    thin = {d for _, group in thin_groups() for d in group}
    return [d for d in range(33, 2651) if is_prime(d) and d not in thin]


def load_masks():
    text = (BASE / "CoverFive/R2PrimeBook.lean").read_text()
    packed = int(re.search(r'extraData : ℕ := (0x[0-9a-f]+)', text)[1], 16)
    ms = load_book()
    for j in range(132):
        word = (packed >> (64*j)) % 2**64
        ms.append((word % 64, word // 64))
    gaps = []
    for q, m in ms:
        full = (1 << q)-1
        gaps.append((q, [full ^ ((m << t | m >> (q-t)) & full) for t in range(q)]))
    return gaps


def keys(rows, masks):
    out = []
    for a,b,c,d in rows:
        for i, (q,g) in enumerate(masks):
            if not (g[0] & g[a%q] & g[b%q] & g[c%q] & g[d%q]):
                out.append(i)
                break
        else:
            raise ValueError(f"missing mask at {a,b,c,d}")
    return out


def packed(xs, w):
    if any(not 0 <= n < (1 << w) for n in xs): raise ValueError("digit overflow")
    return hex(sum(n << (w*i) for i,n in enumerate(xs)))


def cert(d, masks):
    name = f"MixedD{d}"
    inv = [0]+[pow(k,-1,d) for k in range(1,d)]
    slope = [0,0]+[next((t for t in range(1,1+d//11)
                         if (k*t)%d!=t and 11*((k*t)%d)<=d),0) for k in range(2,d)]
    bad = [k for k in range(2,d) if not slope[k]]
    pre = f"""import CoverFive.R2PrimeMixedCore
import CoverFive.R2PrimeBook

namespace CoverFive.R2Prime.{name}

open Finite

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def inv (i : ℕ) := ({packed(inv,10)} >>> (10*i)) % 1024
private def slope (i : ℕ) := ({packed(slope,10)} >>> (10*i)) % 1024
private def bad : List ℕ := {bad}

"""
    decl = []
    cases = []
    total = 0
    nraw = 0
    for k in bad:
        leaf = []
        labels = []
        data = []

        def flush():
            if not labels: return
            n = f"p{k}b{len(leaf)}"
            decl.append(f"private def {n} : LiftPart {d} {k} :=\n"
                        f"  checkedPart (width:=10) {labels} {packed(data,10)} lookup_valid (by decide)\n")
            leaf.append(n)
            labels.clear()
            data.clear()

        for l in bad:
            if k == l or slope[(inv[k]*l)%d]: continue
            rows = [(a, a*k%d, a*l%d, d) for a in range(1,d) if a < a*k%d < a*l%d]
            ids = keys(rows,masks)
            if len(data) + len(ids) > 112: flush()
            labels.append(l)
            data.extend(ids)
            total += len(ids)
            nraw += 1
        flush()
        if leaf: cases.append(f"  | {k} => joinLiftParts [{','.join(leaf)}]")
    decl.append(f"private def table : (k : ℕ) → LiftPart {d} k\n" +
                "\n".join(cases) + "\n  | _ => joinLiftParts []\n")
    tail = f"""
private theorem units : (List.range {d}).all (fun k => decide (k=0 ∨ (inv k*k)%{d}=1))=true := by decide
private theorem singles : (List.range {d}).all (fun k =>
    decide (k=0 ∨ k=1 ∨ k∈bad) || shortPass {d} 1 k (slope k))=true := by decide
private theorem pairs : bad.all (fun k => bad.all fun l =>
    decide (k=l) || shortPass {d} k l ((inv k*slope ((inv k*l)%{d}))%{d}) ||
    decide (l∈(table k).labels))=true := by decide

theorem full_diameter : Bound {d} :=
  ofMixedChecks {d} (by decide) inv slope bad table units singles pairs

#print axioms full_diameter

end CoverFive.R2Prime.{name}
"""
    return pre+'\n'.join(decl)+tail, nraw, total


def prepare(d, masks):
    if d == 389:
        source = """import CoverFive.FinitePrime389
import CoverFive.R2PrimeCore

namespace CoverFive.R2Prime.MixedD389

theorem full_diameter : Bound 389 := fun S => @Finite.Prime389.full_diameter S
#print axioms full_diameter

end CoverFive.R2Prime.MixedD389
"""
        pair_count, lifts = 6, 388
    else:
        source,pair_count,lifts = cert(d,masks)
    (SRC / f"MixedD{d}.lean").write_text(source)
    return pair_count,lifts


def dispatcher():
    ds = mixed_diameters()
    write = ["import CoverFive.R2Primes.MixedD"+str(d) for d in ds]
    write.extend(["","namespace CoverFive.R2Prime","","private def mixedEntries : List Entry := ["])
    write.append(",\n".join(f"  ⟨{d}, MixedD{d}.full_diameter⟩" for d in ds)+"]")
    write.extend(["","def mixedDiameters := mixedEntries.map Entry.diameter","",
                  "theorem mixed_periodic {S : Finite.Shape} (h : S.d ∈ mixedDiameters)",
                  "    (ha : 0<S.a) (hab : S.a<S.b) (hbc : S.b<S.c) (hcd : S.c<S.d) :",
                  "    PeriodicBound S.points := fromEntries mixedEntries h ha hab hbc hcd","",
                  "end CoverFive.R2Prime",""])
    (BASE/"CoverFive/R2MixedPrimes.lean").write_text("\n".join(write))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode", choices=["prepare","shard","join"])
    p.add_argument("--shard",type=int,default=0)
    p.add_argument("--shards",type=int,default=24)
    p.add_argument("--diameter",type=int)
    p.add_argument("--logs",type=Path,default=Path("/tmp/r2-mixed-logs"))
    args=p.parse_args()
    SRC.mkdir(exist_ok=True,parents=True)
    OBJS.mkdir(exist_ok=True,parents=True)
    args.logs.mkdir(exist_ok=True,parents=True)
    ds=mixed_diameters()
    if len(ds) != 90: raise ValueError("expected 90 mixed prime diameters")
    if args.mode=="join":
        if any(not (OBJS/f"MixedD{d}.olean").exists() for d in ds):
            raise ValueError("missing mixed diameter objects")
        dispatcher()
        obj=OBJS.parent/"R2MixedPrimes.olean"
        subprocess.run(["lake","env","lean","-j1","--root=.","-o",str(obj),"CoverFive/R2MixedPrimes.lean"],cwd=BASE,check=True)
        audit=args.logs/"AuditMixed.lean"
        audit.write_text("import CoverFive.R2MixedPrimes\n#print axioms CoverFive.R2Prime.mixed_periodic\n")
        proc=subprocess.run(["lake","env","lean",str(audit)],cwd=BASE,check=True,capture_output=True,text=True)
        print(proc.stdout)
        check_audit(proc.stdout,"CoverFive.R2Prime.mixed_periodic")
        return
    if args.mode=="shard":
        if not 0<=args.shard<args.shards<=len(ds): raise ValueError("invalid shard")
        ds=ds[args.shard::args.shards]
    if args.diameter is not None: ds=[args.diameter]
    masks=load_masks()
    records=[]
    for d in ds:
        n,l = prepare(d,masks)
        record={"d":d,"ratios":n,"lifts":l}
        if args.mode=="shard":
            obj=OBJS/f"MixedD{d}.olean"
            src=SRC/f"MixedD{d}.lean"
            log=args.logs/f"MixedD{d}.log"
            start=time.monotonic()
            if d == 389:
                subprocess.run(["lake","build","CoverFive.FinitePrime389"],cwd=BASE,check=True)
            with log.open("w") as f:
                proc=subprocess.Popen(["lake","env","lean","-j1","--root=.","-o",str(obj),str(src)],cwd=BASE,stdout=f,stderr=subprocess.STDOUT)
                _,status,use=os.wait4(proc.pid,0)
                proc.returncode=os.waitstatus_to_exitcode(status)
            body=log.read_text()
            if proc.returncode!=0: raise RuntimeError(f"diameter {d}, exit {proc.returncode}\n"+body[-6000:])
            check_audit(body,f"CoverFive.R2Prime.MixedD{d}.full_diameter")
            record.update(seconds=round(time.monotonic()-start,3),rss_kib=use.ru_maxrss,
                          user_s=round(use.ru_utime,3),sys_s=round(use.ru_stime,3),
                          source_bytes=src.stat().st_size,olean_bytes=obj.stat().st_size)
        records.append(record)
        print("MIXED",json.dumps(record),flush=True)
    (args.logs/f"mixed-shard{args.shard}.json").write_text(json.dumps(records,indent=2)+"\n")
    if args.mode=="prepare": dispatcher()

if __name__=="__main__":
    main()
