"""Exercise the original T19 failures and the valid verifier entry points."""

import argparse
from pathlib import Path
import subprocess
import tempfile


def run(binary, args, *, data=None, sink=subprocess.PIPE):
    return subprocess.run(
        [str(binary), *map(str, args)], input=data, stdout=sink, stderr=subprocess.PIPE
    )


def expect(result, label, code):
    if result.returncode != code:
        raise RuntimeError(f"{label}: expected {code}, got {result.returncode}: {result.stderr!r}")
    print(f"{label}: exit {code}")


def check(gen, verify, original_palette):
    record = b"4 1 2 3 4 1\n"
    generated = run(gen, [4])
    expect(generated, "valid generation", 0)
    if generated.stdout.replace(b"\r\n", b"\n") != record:
        raise RuntimeError("unexpected diameter-4 stream")
    expect(run(verify, [4], data=record), "valid stream", 0)
    expect(run(verify, [4], data=record.replace(b"\n", b"\r\n")), "valid CRLF", 0)
    expect(run(verify, [4], data=record.rstrip()), "valid final row at EOF", 0)
    for label, data in (
        ("32-bit period wrap", b"4 1 2 3 4294967300 1"),
        ("32-bit label wrap", b"4294967300 1 2 3 4 1"),
        ("64-bit overflow", b"4 1 2 3 4 18446744073709551617"),
        ("negative mask", b"4 1 2 3 4 -18446744073709551615"),
        ("signed positive mask", b"4 1 2 3 4 +1"),
        ("partially numeric mask", b"4 1 2 3 4 1x"),
        ("out-of-period mask bit", b"4 1 2 3 4 16"),
        ("excessive density", b"4 1 2 3 4 3"),
        ("uncovered residue", b"4 1 2 3 6 1"),
        ("wrong order", b"4 1 3 2 4 1"),
        ("split row", b"4 1 2\n3 4 1"),
        ("missing row", b""),
        ("surplus row", record * 2),
        ("surplus field", record.rstrip() + b" 99\n"),
    ):
        expect(run(verify, [4], data=data), label, 1)
    for binary in (gen, verify):
        for value in ("4junk", "+4", "-4", "4294967300", "99999999999999999999", "3", "2662"):
            expect(run(binary, [value], data=record), f"{binary.stem} limit {value}", 2)

    good = original_palette.read_bytes()
    expect(run(verify, [8, original_palette]), "valid catalogue", 0)
    with tempfile.TemporaryDirectory() as tmp:
        palette = Path(tmp) / "palette.txt"
        for label, data in (
            ("trailing +", good + b"\n+"),
            ("out-of-range terminal period", good + b"\n9999999999999999999999999"),
            ("out-of-range mask", good + b"\n4 18446744073709551616"),
            ("catalogue negative mask", good + b"\n4 -18446744073709551615"),
            ("catalogue missing mask", good + b"\n4"),
            ("catalogue extra field", good + b"\n4 1 1"),
            ("catalogue invalid density", b"4 3"),
            ("catalogue insufficient coverage", b"6 1"),
        ):
            palette.write_bytes(data)
            expect(run(verify, [8, palette]), label, 1)

    full = Path("/dev/full")
    if not full.exists():
        print("SKIP /dev/full checks (requires Linux)")
        return
    with full.open("wb") as sink:
        expect(run(gen, [4], sink=sink), "generator final flush, d=4", 1)
        expect(run(gen, [10], sink=sink), "generator final flush, d=10", 1)
        expect(run(gen, [20], sink=sink), "generator buffered write, d=20", 1)
        expect(run(verify, [4], data=record, sink=sink), "stream summary flush", 1)
        expect(run(verify, [4, original_palette], sink=sink), "catalogue summary flush", 1)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("certify", "verify", "palette"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    check(args.certify.resolve(), args.verify.resolve(), args.palette.resolve())
