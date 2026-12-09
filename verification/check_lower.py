"""Verify the potential and period-11 cover for S0 = {0,1,3,4,8}."""

import argparse
from pathlib import Path


SHAPE = (0, 1, 3, 4, 8)
CENTERS = (0, 1, 6)


def check(path):
    potential = [int(word) for word in path.read_text(encoding="ascii").split()]
    if len(potential) != 256:
        raise ValueError("expected 256 potential values")

    edges = 0
    for window in range(512):
        # The rightmost bit encodes the newest position.
        if not any(window & (1 << offset) for offset in SHAPE):
            continue
        u, v, bit = window >> 1, window & 255, window & 1
        if potential[v] - potential[u] > 11 * bit - 3:
            raise ValueError(f"potential inequality fails: {u} -> {v}, bit={bit}")
        edges += 1

    span = max(potential) - min(potential)
    if edges != 496 or span != 24:
        raise ValueError("unexpected graph size or potential span")
    covered = {(s + t) % 11 for s in SHAPE for t in CENTERS}
    if covered != set(range(11)):
        raise ValueError("period-11 witness misses a residue")
    print(f"states=256 edges={edges} potential_span={span} period=11 centers={CENTERS}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("potential", type=Path)
    check(parser.parse_args().potential)
