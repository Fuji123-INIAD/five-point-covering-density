"""Verify package checksums, compressed-part integrity and the lower bound."""

import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
SUMS = ROOT / "evidence/SHA256SUMS"


def digest(file):
    with file.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def check_file_manifest():
    seen = set()
    for line in SUMS.read_text(encoding="utf-8").splitlines():
        expected, separator, name = line.partition("  ")
        file = ROOT / name
        if (separator != "  " or not re.fullmatch(r"[0-9a-f]{64}", expected)
                or name in seen or not file.resolve().is_relative_to(ROOT)
                or file == SUMS or digest(file) != expected):
            raise ValueError(f"invalid checksum record or bytes: {name}")
        seen.add(name)
    required = {"README.md", "PROOF.md", "paper/five-point-covering.pdf",
                "lean/R2Audit.lean", "lean/CoverFive/R2Main.lean",
                "lean/lake-manifest.json", "lean/certificates/archive-manifest.json"}
    if not required <= seen:
        raise ValueError("missing package checksum entries")
    print(f"{len(seen)} package file checksums OK")


def check_archive():
    store = ROOT / "lean/certificates"
    manifest = json.loads((store / "archive-manifest.json").read_text(encoding="utf-8"))
    chunks = manifest["chunks"]
    position = compressed = 0
    for number, chunk in enumerate(chunks):
        name = f"part-{number:02d}.xz"
        part = store / "packed" / name
        size = part.stat().st_size
        if (chunk["file"] != name or chunk["first_index"] != position
                or chunk["past_last"] - position != chunk["rows"]
                or chunk["compressed_bytes"] != size or digest(part) != chunk["sha256"]):
            raise ValueError(f"invalid witness archive chunk: {name}")
        position = chunk["past_last"]
        compressed += size
    if (len(chunks), position, compressed) != (16, 6_051_776, 12_269_616):
        raise ValueError("invalid archive totals")
    if (manifest["rows"], manifest["compressed_bytes"]) != (position, compressed):
        raise ValueError("archive manifest totals disagree")
    print(f"{len(chunks)} compressed witness checksums OK")


def main():
    check_file_manifest()
    check_archive()
    subprocess.run([sys.executable, str(ROOT / "verification/check_lower.py"),
                    str(ROOT / "certificates/bellman.txt")], check=True)


if __name__ == "__main__":
    main()
