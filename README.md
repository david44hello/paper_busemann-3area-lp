# An exact gap between minor correction and rank-one bounds for the pyritohedron quadratic form

Consider the real 3 × 3 matrix form Q with coefficients (d, c, a, b) =
(20, −6, 16, 37) in Theorem 5.6(3). The largest μ for which **one fixed
linear combination** of the nine signed minors of order two can be added
to Q so that the result is at least μ times the squared Frobenius norm
for every matrix is **(110 − 2√1261)/3**. On all real outer products the
largest such coefficient for Q itself is **528/37**, strictly larger.

Only `Busemann.pyritohedron_exact_gap` is compared. The proof takes the form
as given. It makes no claim about its geometric realization, the classification
of invariant forms or the global convex extension conjecture. The other nine
results remain in the library.

All the minors vanish on rank-one matrices. The gap shows exactly how much
the optimal bound drops when a single correction must work on every matrix.

## What is in this repository

The [Lean project](lean/) contains the proof, [verification instructions](lean/README.md#how-to-verify)
and [claim map](lean/CLAIM_MAP.tsv). The [guide](lean/WHAT_TO_READ.md) gives
the formula, the two optimizations and the proof. The [preflight workflow](.github/workflows/palomar-preflight.yml)
specifies the build environment.

Dave Goel, [*Busemann's (1949) Convex Extension Conjecture Holds for Three-Dimensional
Area in Lp, 1.4275 ≤ p ≤ 3.6*, version 1.01](https://doi.org/10.5281/zenodo.25012862).
[All versions](https://doi.org/10.5281/zenodo.25012861) · [Hexagon](https://hexagonmath.org/2612.00934)

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0.
