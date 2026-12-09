#!/usr/bin/env bash
set -euo pipefail
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-4}

# 128-bit FLINT/Arb continuous super-2 far-field wing certification: p in [4.0000, 6.0000]
# Uses lp51_kappa_arb --far-tilt (Theorem 2.1(2); 15 contiguous slabs).
# Each non-dyadic interior decimal endpoint is widened outward by 1e-5 (>10^10 binary64 ULPs),
# while 4.0000, 5.5000, 6.0000 and all integer R_0 thresholds are exact dyadics, so every
# claimed decimal box in Theorem 2.1(2) is strictly contained inside its binary64 replay box.

./lp51_kappa_arb --far-tilt 4.00000 5.50000 12.0
./lp51_kappa_arb --far-tilt 5.50000 5.90001 100.0
./lp51_kappa_arb --far-tilt 5.89999 5.91001 250.0
./lp51_kappa_arb --far-tilt 5.90999 5.92001 250.0
./lp51_kappa_arb --far-tilt 5.91999 5.93001 250.0
./lp51_kappa_arb --far-tilt 5.92999 5.94001 250.0
./lp51_kappa_arb --far-tilt 5.93999 5.95001 250.0
./lp51_kappa_arb --far-tilt 5.94999 5.96001 250.0
./lp51_kappa_arb --far-tilt 5.95999 5.97001 350.0
./lp51_kappa_arb --far-tilt 5.96999 5.98001 400.0
./lp51_kappa_arb --far-tilt 5.97999 5.98501 600.0
./lp51_kappa_arb --far-tilt 5.98499 5.99001 600.0
./lp51_kappa_arb --far-tilt 5.98999 5.99501 600.0
./lp51_kappa_arb --far-tilt 5.99499 5.99751 1500.0
./lp51_kappa_arb --far-tilt 5.99749 6.00000 2500.0
