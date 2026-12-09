# Certified 128-Bit FLINT/Arb Verifiers for Global $L_p$ Busemann Convexity ($k = 3$)

This directory contains the standalone C verification engines and zero-gap replay scripts supporting **Theorem 2.1** (Global All-Dimension $L_p$ Busemann Convexity for $k = 3$ across $p \in [1.4275, 3.6000]$ and the continuous far-field wings $p \in [1.2500, 1.4350]$ and $p \in [4.0000, 6.0000]$).

Together with the elementary analytic central core on $[1.6000, 2.8000]$ (bridging the Euclidean point $p = 2$, strictly overlapped on $[1.6000, 1.6250]$ and $[2.7500, 2.8000]$ at the exact dyadic seams $p = 1.6250 = 13/8$ and $p = 2.7500 = 11/4$) and the elementary analytic large-tilt tail on $[1.5000, 1.6250] \times [\frac{9}{16}, \infty)$ (strictly overlapping the finite-slab domain $[0, 0.580]$), these scripts tile **100% of $[1.4275, 1.5000] \times [0, \infty)$** (`20` contiguous elementary $p$-bands), **100% of $[1.5000, 1.6250] \times [0, 0.580]$** (the replayed endpoint `0.58` parses to fl(0.58) = 0.58 - 4.0e-17, which still contains $[0, 37/64] \supset [0, 9/16]$) (`4` contiguous exact-dyadic $p$-bands), and **100% of $[2.7500, 3.6000] \times [0, \infty)$** (`67` contiguous elementary $p$-bands, bounded by `68` distinct endpoints / `64` tail runs across `63` distinct tail intervals, since `[3.5850, 3.5950]` is replayed in two scripts), plus both continuous far-field wings (every claimed decimal box strictly contained inside its outward-widened binary64 replay box), with zero gaps in $p$ or $R$.

Every computation uses outward-rounded 128-bit ball arithmetic (`arb_t`) via FLINT/Arb (`libflint >= 3.0`), compiles cleanly under `-O3 -Wall -Wextra -Werror`, and runs built-in startup self-tests automatically before evaluating any parameter slab.

## Contents (Checksummed in `SHA256SUMS`, `18` Deterministic Files)

### C Verification Engines (128-Bit FLINT/Arb)
- `lp51_sub2_arb.c` — Sub-$2$ ($p \in (1, 2)$) zero-gap radial-slab and `--far` continuous-wing Arb verifier (`7/7` startup self-tests).
- `lp51_kappa_arb.c` — Super-$2$ ($p > 2$) critical-ridge slab and `--far-tilt` ($p \in [4.0000, 6.0000]$) continuous-wing Arb verifier (`13/13` startup self-tests).
- `lp48_kappa_arb.c` — Super-$2$ ($p \in (2, 4]$) interior-slab, inner-slab, and `--far` tail Arb verifier (`9/9` startup self-tests).

### Zero-Gap Replay Scripts (`14` Scripts)
- `run_lp_far_sub2.sh` — Continuous sub-$2$ far-field wing $[1.2500, 1.4350]$ (`12` outward-widened contiguous subintervals).
- `run_lp_far_sup2.sh` — Continuous super-$2$ far-field wing $[4.0000, 6.0000]$ (`15` outward-widened contiguous slabs).
- `run_lp_sub2_14275_14300.sh` — Sub-$2$ record $[1.4275, 1.4300] \times [0, \infty)$ (`42` runs).
- `run_lp_sub2_14300_14325.sh` — Sub-$2$ frontier $[1.4300, 1.4325] \times [0, \infty)$ (`19` runs).
- `run_lp_sub2_14325_14350.sh` — Sub-$2$ slab $[1.4325, 1.4350] \times [0, \infty)$ (`14` runs).
- `run_lp_sub2_14350_14700.sh` — Sub-$2$ interior bridge $[1.4350, 1.4700] \times [0, \infty)$ (`14` contiguous bands, `127` runs).
- `run_lp_sub2_14700_15000.sh` — Sub-$2$ exact-dyadic bridge $[1.4700, 1.5000] \times [0, \infty)$ (`3` contiguous bands, `18` runs).
- `run_lp_sub2_15000_16250.sh` — Sub-$2$ exact-dyadic finite-slab bridge $[1.5000, 1.6250] \times [0, 0.580]$ (`4` contiguous bands, `24` runs; paired with the analytic large-tilt tail $[\frac{9}{16}, \infty)$).
- `run_lp_upper_27500_32600.sh` — Super-$2$ exact-dyadic bridge $[2.7500, 3.2600] \times [0, \infty)$ (`26` tail bands + `4` slab bands, `34` runs).
- `run_lp_upper_32600_35750.sh` — Super-$2$ interior bridge $[3.2600, 3.5750] \times [0, \infty)$ (`34` contiguous bands, `275` runs).
- `run_lp_upper_35750_35850.sh` — Super-$2$ bridge $[3.5750, 3.5850] \times [0, \infty)$ (`17` runs).
- `run_lp_upper_35850_35900.sh` — Super-$2$ bridge $[3.5850, 3.5900] \times [0, \infty)$ (`15` runs).
- `run_lp_upper_35900_35950.sh` — Super-$2$ record $[3.5900, 3.5950] \times [0, \infty)$ (`15` runs).
- `run_lp_upper_35950_36000.sh` — Super-$2$ milestone $[3.5950, 3.6000] \times [0, \infty)$ (`17` runs).

## Build and Replay Procedure

Requires GCC (with OpenMP) and `libflint` ($\ge 3.0$), `libgmp`, and `libmpfr`.

```bash
sha256sum -c SHA256SUMS

gcc -O3 -Wall -Wextra -Werror -fopenmp lp51_sub2_arb.c  -lflint -lgmp -lmpfr -lm -o lp51_sub2_arb
gcc -O3 -Wall -Wextra -Werror -fopenmp lp51_kappa_arb.c -lflint -lgmp -lmpfr -lm -o lp51_kappa_arb
gcc -O3 -Wall -Wextra -Werror -fopenmp lp48_kappa_arb.c -lflint -lgmp -lmpfr -lm -o lp48_kappa_arb

for s in run_lp_*.sh; do bash "$s"; done
```

Every invocation runs its built-in startup self-tests automatically and exits non-zero if any self-test or interval box fails to certify strict positivity. `SHA256SUMS` hashes only deterministic source, script, and documentation files.
