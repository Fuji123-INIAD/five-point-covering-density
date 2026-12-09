"""Derive a catalogue by retaining every distinct witness pair in a verified stream."""

import argparse
from pathlib import Path


def derive(source):
    seeds = set()
    with source.open(encoding="ascii") as stream:
        for row in stream:
            _, _, _, _, period, mask = map(int, row.split())
            seeds.add((period, mask))
    if not seeds:
        raise ValueError("empty witness stream")
    return sorted(seeds)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stream", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    catalogue = derive(args.stream)
    with args.output.open("x", encoding="ascii", newline="\n") as stream:
        for period, mask in catalogue:
            print(period, mask, file=stream)
    print(f"wrote {len(catalogue)} distinct witness pairs")
