# Kernel axiom audit

Lean reported dependencies for 20 distinct declarations in 9 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 10.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `Busemann.Laguerre.laguerre_parity_spectrum` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `Busemann.Laguerre.tensor_laguerre_modes` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `Busemann.Spherical.Block.constructive_block_bound` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `Busemann.Spherical.choi_parity_block_floor` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `Busemann.Spherical.round_integral_three_cones` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `Busemann.coordinate_Lp_graph_support` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `Busemann.core_variance_margins` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `Busemann.cross_polytope_ridge_floor` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `Busemann.cross_polytope_walsh_floor` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `Busemann.hilbert_global_support` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `Busemann.product_face_tilt_rigidity` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `Busemann.pyritohedron_exact_gap` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `Busemann.rational_three_cone_separation` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `Busemann.ridge_diagonalization` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `Busemann.shear_second_variation` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `Busemann.singular_schur_energy` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `Busemann.sphere_choi_certificate` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `Busemann.strict_frame_calibration` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `Busemann.subquadratic_tilt_tail` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `Busemann.tilt_minimum` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
