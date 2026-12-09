#!/usr/bin/env bash
# Source-only sequential build for a fresh checkout on the pinned toolchain.
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
logdir="${R2_LOG_DIR:-$PWD/.lake/r2-verification}"
mkdir -p "$logdir"
lean --version | tee "$logdir/lean-version.txt"
lake exe cache get Mathlib.Tactic Mathlib.Analysis.SpecialFunctions.Pow.Real
bash r2/build_remaining.sh
lake build CoverFive.R2PrimeCore
lake build CoverFive.R2PrimeMixedCore
lake build CoverFive.R2PrimeBook
lake build CoverFive.R2Domain
lake build CoverFive.R2MinimumPivot
lake build CoverFive.R2Link
lake build CoverFive.R2SignedClasses
lake build CoverFive.R2SeedGrid
lake build CoverFive.R2Partition
lake build CoverFive.R2BJR
lake build CoverFive.ArbitraryDensity
mkdir -p .lake/build/lib/lean/CoverFive
compile() {
  local name="$1"
  lake env lean -j1 -s 65536 --root=. -o ".lake/build/lib/lean/CoverFive/$name.olean" "CoverFive/$name.lean"
}
python3 certificates/archive.py unpack --out "$logdir/witnesses.txt"
python3 r2/prime_suite.py shard --shards 1 --shard 0 --logs "$logdir/thin"
python3 r2/prime_suite.py join --logs "$logdir/thin"
python3 r2/prime_mixed_suite.py shard --shards 1 --shard 0 --logs "$logdir/mixed-prime"
python3 r2/prime_mixed_suite.py join --logs "$logdir/mixed-prime"
compile R2AllPrimes
compile R2PrimeFrontier
for shard in $(seq 0 95); do
  python3 r2/signed_suite.py shard --shard "$shard" --logs "$logdir/signed-$shard"
  python3 r2/composite_grid.py shard --shard "$shard" --archive "$logdir/witnesses.txt" --logs "$logdir/grid-$shard"
done
python3 r2/signed_suite.py join --logs "$logdir/signed"
python3 r2/composite_grid.py join --logs "$logdir/grid"
compile R2Main
lake env lean -j1 -s 65536 R2Audit.lean | tee "$logdir/main-axioms.txt"
python3 r2/audit_result.py "$logdir/main-axioms.txt"
lake env lean -j1 -s 65536 r2/MaximumMetrics.lean > "$logdir/proof-sizes.txt"
