#!/usr/bin/env bash
set -euo pipefail
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-4}

# 128-bit FLINT/Arb zero-gap super-2 bridge: p in [2.7500, 3.2600], R in [0, inf)
# Uses lp48_kappa_arb to overlap the analytic central core [1.50, 2.80] at exact dyadic p = 2.7500 = 11/4
# and join continuously to run_lp_upper_32600_35750.sh at p = 3.2600 (Theorem 2.1(1)).

# Part 1: Analytic far-field tails R >= 0.50 across [2.7500, 3.2600] (26 contiguous bands)
./lp48_kappa_arb --far 2.7500 2.7700 0.50
./lp48_kappa_arb --far 2.7700 2.7900 0.50
./lp48_kappa_arb --far 2.7900 2.8100 0.50
./lp48_kappa_arb --far 2.8100 2.8300 0.50
./lp48_kappa_arb --far 2.8300 2.8500 0.50
./lp48_kappa_arb --far 2.8500 2.8700 0.50
./lp48_kappa_arb --far 2.8700 2.8900 0.50
./lp48_kappa_arb --far 2.8900 2.9100 0.50
./lp48_kappa_arb --far 2.9100 2.9300 0.50
./lp48_kappa_arb --far 2.9300 2.9500 0.50
./lp48_kappa_arb --far 2.9500 2.9700 0.50
./lp48_kappa_arb --far 2.9700 2.9900 0.50
./lp48_kappa_arb --far 2.9900 3.0100 0.50
./lp48_kappa_arb --far 3.0100 3.0300 0.50
./lp48_kappa_arb --far 3.0300 3.0500 0.50
./lp48_kappa_arb --far 3.0500 3.0700 0.50
./lp48_kappa_arb --far 3.0700 3.0900 0.50
./lp48_kappa_arb --far 3.0900 3.1100 0.50
./lp48_kappa_arb --far 3.1100 3.1300 0.50
./lp48_kappa_arb --far 3.1300 3.1500 0.50
./lp48_kappa_arb --far 3.1500 3.1700 0.50
./lp48_kappa_arb --far 3.1700 3.1900 0.50
./lp48_kappa_arb --far 3.1900 3.2100 0.50
./lp48_kappa_arb --far 3.2100 3.2300 0.50
./lp48_kappa_arb --far 3.2300 3.2500 0.50
./lp48_kappa_arb --far 3.2500 3.2600 0.50

# Part 2: Finite radial slabs R in [0.00, 0.50] across [2.7500, 3.2600] (4 contiguous bands x 2 slabs)
./lp48_kappa_arb 2.7500 2.9000 0.00 0.25 10 16.20 1.440 0.65 0.0 7.0 0 0 0 0 0 0 0.000 0.00 +0.0000 +0.000 +0.000
./lp48_kappa_arb 2.7500 2.9000 0.25 0.50 16 12.82 2.361 1.58 0.0 7.0 0 0 0 0 0 0 0.000 0.03 +0.1077 +0.896 +0.281
./lp48_kappa_arb 2.9000 3.0500 0.00 0.25 10 16.20 1.440 0.65 0.0 7.0 0 0 0 0 0 0 0.000 0.00 +0.0000 +0.000 +0.000
./lp48_kappa_arb 2.9000 3.0500 0.25 0.50 16 12.82 2.361 1.58 0.0 7.0 0 0 0 0 0 0 0.000 0.03 +0.1077 +0.896 +0.281
./lp48_kappa_arb 3.0500 3.2000 0.00 0.25 10 16.20 1.440 0.65 0.0 7.0 0 0 0 0 0 0 0.000 0.00 +0.0000 +0.000 +0.000
./lp48_kappa_arb 3.0500 3.2000 0.25 0.50 16 12.82 2.361 1.58 0.0 7.0 0 0 0 0 0 0 0.000 0.03 +0.1077 +0.896 +0.281
./lp48_kappa_arb 3.2000 3.2600 0.00 0.25 10 16.20 1.440 0.65 0.0 7.0 0 0 0 0 0 0 0.000 0.00 +0.0000 +0.000 +0.000
./lp48_kappa_arb 3.2000 3.2600 0.25 0.50 16 12.82 2.361 1.58 0.0 7.0 0 0 0 0 0 0 0.000 0.03 +0.1077 +0.896 +0.281
