# Certificate formats

- [palette.txt](palette.txt) gives 454 pairs of decimal integers, a period and a mask of center residues. Bit $j$ means residue $j$. The C++ verifier expands unit multiples and tests the actual modular coverage and the cardinality bound on each accepted witness.
- [bellman.txt](bellman.txt) gives a potential for each of the 256 states, in ascending eight-bit state order. Its span is 24. The Python verifier tests all 496 allowed transitions and the period-11 cover.
- [Packed witness parts](../lean/certificates/packed) are the Lean reconstruction's physical-coordinate input. Each of the 16 XZ parts is under 1 MiB, so all parts are committed. The [archive manifest](../lean/certificates/archive-manifest.json) records byte counts and SHA-256 digests per part. The compressed total is 12,269,616 bytes.

To reconstruct the canonical LF stream from the packed inputs, run

```sh
python3 lean/certificates/archive.py unpack --out witnesses.txt
```

It contains **6,051,776** rows and **144,187,123** bytes. The SHA-256 is `76881319c5c6b8de9d9c61db7ea8d447c1c7e4b37b02ae9e583fa071a60ce19c`. Each line contains `d a b c q mask` for $S=\{0,a,b,c,d\}$. The archive decoder checks each part and the canonical text fingerprint. The C++ and Lean verifiers check mathematical coverage.

The compact catalogue is a historical fixed input. To derive a fresh list of distinct period-mask pairs from the fully verified stream, run `python3 verification/palette_from_stream.py witnesses.txt derived-palette.txt`.
