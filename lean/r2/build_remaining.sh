#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
# Compile the memory-intensive T20 blocks separately on a clean runner.
for part in FiniteWindowCache FiniteWindowBook FiniteWindow25 FiniteWindow29 FiniteWindow \
  FiniteSmallBand4 FiniteSmallBand13 FiniteSmallBand19 FiniteSmallBand22 \
  Finite64Band0 Finite64Band8 Finite64Band16 Finite64Band24 Finite64Band32 \
  Finite64Band40 Finite64Band48 Finite64Band56 Finite64 FiniteSmall \
  FinitePrime389 DiameterBound Frontier FiniteEnumerator Remaining; do
  lake build "CoverFive.$part"
done
