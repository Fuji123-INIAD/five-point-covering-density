"""Require an actual kernel dependency report for each published result."""
from pathlib import Path
import re
import sys
from prime_suite import check_audit

base = Path(__file__).resolve().parents[1]
names = re.findall(r"^#print axioms ([\w.]+)$", (base / "R2Audit.lean").read_text(), re.M)
if len(names) != len(set(names)) or "CoverFive.fivePointMaximum" not in names:
    raise SystemExit("invalid root audit requests")
text = Path(sys.argv[1]).read_text()
for name in names:
    print(name, check_audit(text, name))
