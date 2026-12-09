"""Rebuild and verify the compact certificates, optionally replaying the full stream."""

import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[1]
LIMIT = "2661"
EXPECTED_COUNT = "6051776"
EXPECTED_BYTES = 144187123
EXPECTED_SHA = "76881319c5c6b8de9d9c61db7ea8d447c1c7e4b37b02ae9e583fa071a60ce19c"


def verify_summary(command, *, stream=None):
    output = subprocess.check_output(command, stdin=stream, text=True).strip()
    if EXPECTED_COUNT not in output.split():
        raise RuntimeError(f"unexpected verification count: {output}")
    print(output, flush=True)


def check_stream(path):
    digest = hashlib.sha256()
    size = 0
    with path.open("rb") as source:
        for line in source:
            if line.endswith(b"\r\n"):
                line = line[:-2] + b"\n"
            digest.update(line)
            size += len(line)
    if (size, digest.hexdigest()) != (EXPECTED_BYTES, EXPECTED_SHA):
        raise RuntimeError("full stream differs from the frozen LF reference")
    print(f"LF-normalized stream: {size} bytes; sha256 {digest.hexdigest()}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cxx", default=os.environ.get("CXX", "c++"))
    parser.add_argument("--stream", action="store_true", help="regenerate and check every witness")
    parser.add_argument("--regression", action="store_true", help="run malformed-input and I/O tests")
    args = parser.parse_args()
    certs = ROOT / "certificates"
    code = ROOT / "verification"
    with tempfile.TemporaryDirectory(prefix="five-point-cover-") as tmp:
        suffix = ".exe" if os.name == "nt" else ""
        verifier = Path(tmp) / ("verify" + suffix)
        generator = Path(tmp) / ("certify" + suffix)
        for target in (verifier, generator) if args.stream or args.regression else (verifier,):
            subprocess.run(
                [args.cxx, "-std=c++20", "-O3", str(code / f"{target.stem}.cpp"), "-o", str(target)],
                check=True,
            )
        subprocess.run([sys.executable, str(code / "check_lower.py"), str(certs / "bellman.txt")], check=True)
        verify_summary([str(verifier), LIMIT, str(certs / "palette.txt")])
        if args.regression:
            subprocess.run(
                [sys.executable, str(code / "regression.py"), str(generator), str(verifier),
                 str(certs / "palette.txt")],
                check=True,
            )
        if args.stream:
            path = Path(tmp) / "witnesses.txt"
            with path.open("wb") as stream:
                subprocess.run([str(generator), LIMIT], stdout=stream, check=True)
            with path.open("rb") as stream:
                verify_summary([str(verifier), LIMIT], stream=stream)
            check_stream(path)


if __name__ == "__main__":
    main()
