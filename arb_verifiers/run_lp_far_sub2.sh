#!/usr/bin/env bash
set -euo pipefail
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-2}

# 128-bit FLINT/Arb continuous sub-2 far-field wing certification: p in [1.2500, 1.4350]
# Uses lp51_sub2_arb (Theorem 2.1(2)).
# Each non-dyadic decimal endpoint is widened outward by 1e-5 (>10^10 binary64 ULPs),
# and each non-dyadic R_0 is replaced by an exact dyadic lower bound, so every claimed
# decimal box in Theorem 2.1(2) is strictly contained inside its binary64 replay box.

./lp51_sub2_arb --far 1.40999 1.43501 0.59375
./lp51_sub2_arb --far 1.38499 1.41001 0.796875
./lp51_sub2_arb --far 1.35999 1.38501 1.09375
./lp51_sub2_arb --far 1.33499 1.36001 1.59375
./lp51_sub2_arb --far 1.32999 1.33501 1.796875
./lp51_sub2_arb --far 1.30999 1.33001 2.59375
./lp51_sub2_arb --far 1.28999 1.31001 4.00
./lp51_sub2_arb --far 1.27499 1.29001 6.50
./lp51_sub2_arb --far 1.26499 1.27501 9.50
./lp51_sub2_arb --far 1.25749 1.26501 15.00
./lp51_sub2_arb --far 1.25249 1.25751 22.00
./lp51_sub2_arb --far 1.25000 1.25251 32.00
