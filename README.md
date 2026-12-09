# Busemann's (1949) Convex Extension Conjecture Holds for Three-Dimensional Area in $L_p$, $1.4275 \le p \le 3.6$

**Author:** Dave Goel  
**First version:** December 9, 2026 (v1.01)  
**Zenodo Concept DOI:** https://doi.org/10.5281/zenodo.25012861  
**Zenodo v1.01 DOI:** https://doi.org/10.5281/zenodo.25012862  
**Hexagon:** https://hexagonmath.org/2612.00934

## Abstract

Busemann's convex extension conjecture (1949; Busemann–Petty Problem 10, 1956) asks whether the $k$-dimensional Busemann–Hausdorff area density of every $d$-dimensional normed space extends from simple $k$-vectors to a norm on the $k$-th exterior power. Lines, two-planes, and hyperplanes are settled, whereas intermediate dimensions $3 \le k \le d-2$ remain open in general. We prove global convex extension for three-dimensional area in every $L_p$ space ($d \ge 4$, including infinite-dimensional $L_p$) with $1.4275 \le p \le 3.6000$, alongside large-tilt bounds on $[1.25,1.435]$ and $[4,6]$ and general Banach-space support theorems. At second variation in every $(k,d)$, we prove polyconvexity on $C^2$ ellipsoid neighborhoods, two-sided $\ell_p^k$ intervals around $p=2$, and polar dual classes of inherited products, cross-polytopes, iterated bipyramids, and factor-additive $\ell_1$-joins, with global Grassmannian support upgrades at $E_0$ (and smooth collars) for coercive/gauge-fixed transversely stiffened norms. Finally, we prove constructive spectral floors against Choi's biquadratic witnesses and construct genuine Busemann Hessians separating positive semidefiniteness, polyconvexity, and rank-one convexity.

## Contents

- `paper/Goel_Busemann_3Area_Lp_v1.01.pdf` — Compiled preprint PDF (37 pages, 5 figures, 2 tables).
- `tex/busemann_059A_v1.01.tex` — Complete standalone LaTeX source (`pdflatex`, two passes).
- `arb_verifiers/` — 18-file 128-bit FLINT/Arb verification supplement (`lp51_sub2_arb.c`, `lp51_kappa_arb.c`, `lp48_kappa_arb.c`, 14 deterministic replay shell scripts, `README.md`, and `SHA256SUMS`).

## How to verify

From `arb_verifiers/`:

```bash
sha256sum -c SHA256SUMS
```

See `arb_verifiers/README.md` for compilation (`gcc -O3 ... -lflint -lm`, `libflint >= 3.0`) and full replay commands across all 14 band scripts.

## Rights

All rights reserved.
