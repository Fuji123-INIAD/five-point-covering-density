"""Deterministic importable Lean modules for the 282 T20 prime proofs.

The explicit groups and proof bodies reproduce the T20 job partition. The
dispatcher binds each diameter to the corresponding mathematical theorem.
"""
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path

BASE = Path(__file__).resolve().parents[1]
CERT = BASE / "certificates"
sys.dont_write_bytecode = True
sys.path.insert(0, str(CERT))
from prime_batch import HEADER, find_tables, render

SRC = BASE / "CoverFive" / "R2Primes"
OBJS = BASE / ".lake/build/lib/lean/CoverFive/R2Primes"
NAMES = CERT / "triangle_free_primes.txt"
ALLOW = {"propext", "Quot.sound", "Classical.choice"}


def thin_groups():
    ns = [int(x) for x in NAMES.read_text().splitlines()]
    if len(set(ns)) != 282 or ns != sorted(ns):
        raise ValueError("unexpected 282-diameter input list")
    out = []
    for shard in range(8):
        s = ns[shard::8]
        for lo in range(0, len(s), 3):
            out.append((f"Thin{shard}G{lo//3}", s[lo:lo+3]))
    return out


def prepare_leaf(name, ds):
    pieces = []
    for d in ds:
        tables = find_tables(d)
        if tables is None:
            raise ValueError(f"no T20 certificate for {d}")
        pieces.append(render(d, tables))
    (SRC / f"{name}.lean").write_text(HEADER + "".join(pieces) + "\nend CoverFive.Finite.RatioBatch\n")


def prepare_dispatcher():
    groups = thin_groups()
    imports = "".join(f"import CoverFive.R2Primes.{n}\n" for n, _ in groups)
    ds = sorted(d for _, g in groups for d in g)
    entries = ",\n".join(
        f"  ⟨{d}, fun S => @Finite.RatioBatch.D{d}.full_diameter S⟩" for d in ds)
    (BASE / "CoverFive/R2ThinPrimes.lean").write_text(imports+
        "import CoverFive.R2PrimeCore\n\nnamespace CoverFive.R2Prime\n\n"+
        "private def thinEntries : List Entry := [\n"+ entries + "]\n\n" +
        "def thinDiameters : List ℕ := thinEntries.map Entry.diameter\n\n"+
        "theorem thin_periodic {S : Finite.Shape} (h : S.d ∈ thinDiameters)\n" +
        "    (ha : 0<S.a) (hab : S.a<S.b) (hbc : S.b<S.c) (hcd : S.c<S.d) :\n" +
        "    PeriodicBound S.points := fromEntries thinEntries h ha hab hbc hcd\n\n" +
        "end CoverFive.R2Prime\n")


def compile_leaf(name, ds, logs):
    obj = OBJS / f"{name}.olean"
    src = SRC / f"{name}.lean"
    start = time.monotonic()
    command = ["lake","env","lean","-j1","--root=.","-o",str(obj),str(src)]
    log = logs / f"{name}.log"
    with log.open("w") as f:
        proc = subprocess.Popen(command, cwd=BASE, stdout=f,stderr=subprocess.STDOUT)
        _, status, use = os.wait4(proc.pid,0)
        proc.returncode = os.waitstatus_to_exitcode(status)
    body = log.read_text()
    if proc.returncode != 0:
        raise RuntimeError(body[-8000:])
    for d in ds:
        theorem = f"CoverFive.Finite.RatioBatch.D{d}.full_diameter"
        check_audit(body, theorem)
    return {"module":name,"diameters":ds,"seconds":round(time.monotonic()-start,3),
            "user_s":round(use.ru_utime,3),"sys_s":round(use.ru_stime,3),
            "rss_kib":use.ru_maxrss,"source_bytes":src.stat().st_size,
            "olean_bytes":obj.stat().st_size,"sha256":hashlib.sha256(src.read_bytes()).hexdigest()}


def check_audit(text, name):
    reports=re.findall("'"+re.escape(name)+r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",text)
    if len(reports)!=1 or set(x.strip() for x in reports[0].split(",") if x.strip())-ALLOW:
        raise ValueError(f"invalid axiom report {name}: {reports}")
    return reports[0]


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode",choices=["prepare","shard","join"])
    parser.add_argument("--shard",type=int,default=0)
    parser.add_argument("--shards",type=int,default=24)
    parser.add_argument("--logs",type=Path,default=Path("/tmp/r2-prime-logs"))
    args=parser.parse_args()
    args.logs.mkdir(exist_ok=True,parents=True)
    SRC.mkdir(exist_ok=True,parents=True)
    OBJS.mkdir(exist_ok=True,parents=True)
    groups=thin_groups()
    if args.mode=="prepare":
        for name,ds in groups: prepare_leaf(name,ds)
        prepare_dispatcher()
    elif args.mode=="shard":
        if not 0<=args.shard<args.shards<=len(groups): raise ValueError("invalid shard")
        records=[]
        for name,ds in groups[args.shard::args.shards]:
            prepare_leaf(name,ds)
            record=compile_leaf(name,ds,args.logs)
            records.append(record)
            print("THIN",json.dumps(record),flush=True)
        (args.logs/f"thin-shard{args.shard}.json").write_text(json.dumps(records,indent=2)+"\n")
    else:
        for name,_ in groups:
            if not (OBJS/f"{name}.olean").is_file(): raise ValueError(f"missing {name}.olean")
        prepare_dispatcher()
        target=BASE/"CoverFive/R2ThinPrimes.lean"
        obj=OBJS.parent/"R2ThinPrimes.olean"
        subprocess.run(["lake","env","lean","-j1","--root=.","-o",str(obj),str(target)],cwd=BASE,check=True)
        audit=args.logs/"AuditThin.lean"
        audit.write_text("import CoverFive.R2ThinPrimes\n#print axioms CoverFive.R2Prime.thin_periodic\n")
        r=subprocess.run(["lake","env","lean",str(audit)],cwd=BASE,check=True,capture_output=True,text=True)
        print(r.stdout)
        check_audit(r.stdout,"CoverFive.R2Prime.thin_periodic")

if __name__=="__main__":
    main()
