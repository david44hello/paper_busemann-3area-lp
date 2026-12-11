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

The [guide](WHAT_TO_READ.md) gives the definitions and proof. The [claim map](CLAIM_MAP.tsv)
distinguishes library results from claims outside the formalization.

## How to verify

Install [Lean with elan](https://lean-lang.org/install/). In `lean/`, using the
pinned Lean and Mathlib 4.35.0 dependencies, run

```sh
bash scripts/check.sh
lake comparator --config=comparator.json
```

The first command checks statement hashes, builds the library and audits 20
mapped declarations. It ends with `PASS Build, source scan and mapped declaration audit.`
The second compares one theorem with its statement in `RegistryChallenge.lean`,
which contains the only deliberate proof placeholder. On success it prints
`Your solution is okay!`

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0.
