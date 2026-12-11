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

## The form and the two bounds

In [ChoiData.lean](Busemann/ChoiData.lean), each cyclic pair (i,j) runs through
(1,2), (2,3), (3,1), using one-based labels here. For X with entries xᵢⱼ the
form is

```text
Q(X) = 20 Σᵢ xᵢᵢ² + Σcyclic [16 xᵢⱼ² + 37 xⱼᵢ² − 12 (xᵢᵢ xⱼⱼ + xᵢⱼ xⱼᵢ)].
```

The squared Frobenius norm sums the squares of all nine entries.
`calibratedFloors` permits a real coefficient for each of the nine cofactors.
The coefficients may depend on μ and must work simultaneously for every X.
The signs and cyclic indexing span the same corrections as all two-row,
two-column minors. In `rankOneFloors`, X ranges over outer products of two
real triples. Homogeneity gives the unit-vector formulation in the paper,
and the zero product imposes no restriction.

## Why the constants are sharp

[Calibration.lean](Busemann/Calibration.lean) supplies a correction attaining
the first coefficient. Four test matrices cancel every minor in the upper-bound
argument, so even nonsymmetric choices cannot improve it.
[Pyritohedron.lean](Busemann/Pyritohedron.lean) proves the lower bound on
outer products and tests the vectors (√232, 8, 0) and (8, √232, 0) for equality.
The two greatest coefficients differ strictly.

The [audit notes](AUDIT_NOTES.md) and [claim map](CLAIM_MAP.tsv) describe
other library results. They include the frame inequalities, a derivative identity
on flat faces, a Walsh inequality and other separation certificates. The proof
above uses the explicit coefficients directly.

## Verification

The [two commands](README.md#how-to-verify) build the library and compare the
single statement. The unchanged proof modules have no placeholders or custom
axioms. The separate library audit covered 20 mapped declarations and a public
theorem probe covered 63, with only `propext`, `Classical.choice` and `Quot.sound`
permitted. Lean replayed 28 modules and found one declaration-free parent.
The export included all 408 requested safe names. Seven unsafe or partial
declarations were outside the export. The 48,828 records have SHA-256
`11a1b2990bc82835d71363a2827a52bd1cf2d639a3dd5f75b88f2f41609d9404`.

All seven checker runs passed on the library export. Lean 4.35.0 ran in
default and paranoid modes (`leanchecker --from-export` and
`leanchecker-paranoid --from-export`). `lean4lean --import` counted 48,825
declarations. `con-leche --verified` and `con-ron --verified` each counted
48,828. Bundled NanoDa and standalone NanoDa 0.4.32 each checked 50,822.
These are two runs of one implementation. The standalone run reported a
diagnostic when printing axioms and no typechecking errors. Counts follow
each tool's convention.
