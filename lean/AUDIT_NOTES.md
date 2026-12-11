# Audit Notes (Paper v1.01)

## Frozen Manuscript Reference

All theorem numbers, labels, and line ranges in `CLAIM_MAP.tsv` refer to the frozen `v1.01`
LaTeX source of *Busemann's (1949) Convex Extension Conjecture Holds for Three-Dimensional Area
in $L_p$, $1.4275 \le p \le 3.6$* (Dave Goel, December 9, 2026, 37 pp.; Zenodo
`10.5281/zenodo.25012862`, Concept DOI `10.5281/zenodo.25012861`, Hexagon `2612.00934`):

| File | MD5 |
| --- | --- |
| `busemann_059A_v1.01.tex` | `45827bb2173c91af4c282b08b0105775` |
| `busemann_059A_v1.01.pdf` | `365214279a5a5ffda88b4ef1b1aaca97` |

## Scope

Only `Busemann.pyritohedron_exact_gap` is compared. The proof takes the form
as given. It makes no claim about its geometric realization, the classification
of invariant forms or the global convex extension conjecture. The other nine
results remain in the library.

The two bounds use all nine cofactors and all real outer products respectively.
[The guide](WHAT_TO_READ.md) states the form explicitly. The paper's volume
calculation and the general symmetry discussion are outside the proof. None
of the interval computations in the paper's supplement is imported into Lean.

The [claim map](CLAIM_MAP.tsv) records the other results. The frame and volume
estimates do not prove a global extension of the area functional. The derivative
identity on a flat face does not prove product-body inheritance. The ridge bound
is a finite-difference inequality. The guide distinguishes these library results
from the one theorem being compared.

The command `python3 scripts/audit.py --markdown` produces [AUDIT.md](AUDIT.md)
from the mapped declarations. [PrintAxioms.lean](PrintAxioms.lean) shows the
types and dependencies of ten library theorems, including the selected one.
