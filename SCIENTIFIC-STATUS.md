# Scientific status

The public inventory is a dependency-closed selection of finite correctness and geometric results. Source files for executable algorithms are included. The theorem list includes supporting and previously known mathematical facts. The axiom audit accepts the standard Lean foundations propext, Classical.choice and Quot.sound. Exact elaborated assumptions, dependency imports and source pointers are available in [the raw audit](verification/THEOREM-AUDIT.txt) and [the theorem index](verification/theorem-index.tsv).

| Module | Principal declarations and assumptions | Executable and scientific scope |
|---|---|---|
| Geometry | Rectangular.Shape.orient_spec and Rectangular.analytic_bound, with denominator_positive, analytic_first and analytic_second. Positive real total with balanced legal cuts. | Universal real theorems. Real orientation uses mathematical choice or real comparisons; the Python fixtures use exact integer or rational inputs. |
| Convex hull | Rectangular.exact_hull, vertex_extreme, vertex_values. Unit degree with balanced, oriented constraints. weighted_interpolation and vertex_implication take ExponentLaws and, for the latter, MinEnvelope. | Exact hull and vertex values are unconditional. The interpolated exponent conclusion uses explicit mathematical premises. This code neither assumes a global rank axiom nor formalizes the asymptotic estimate. |
| Boolean verification | IntegerVectorChecks.booleanity, and_consistency and or_consistency on finite integer vectors. BooleanVerification.soundness, completeness, unsat_correct, exact_count and unique_count for the checked finite topological circuit and layout. | Dense records and truth arrays are executable. Count claims refer to correct certification, with no nondeterministic or deterministic time claim. Layouts may explicitly zero out padding. The represented-kernel theorem requires a proof of the input representation. |
| Polynomial norm | ExactNorm.Circuit.schoolbook_correct, guarded_exact and guarded_promised, along with frontier and stored factor lemmas. The type shape, arithmetic and degree constraints belong to the encoded Lean circuit type. Honest success requires Promised L. | Executable reference functions evaluate typed rows and exact signed integers. The proof concerns successful numerical values. Structural table, index and path lemmas are not a bit-step analysis of the program. |
| Matrix witness | Rectangular.Witness.check_iff and correct, Witness.tensor_valid, crop_mm_pad, strassen_valid, cleared_exact and runStack_correct. Finite axes and valid coefficient identities are explicit. | Executable exact arithmetic for supplied witnesses and coordinate plans. General noncomputable size embeddings are existence results. The finite witness tests do not provide near-optimal rank constructions or a fast PIT implementation. |
| Verification | Scripts and examples target boundary cases, signed computations, malformed rows and failed witnesses. | Lean proves universal statements, while finite Python and executable Lean cases witness only tested inputs. Symbolic software exercises the labeled identities and constraints. |

## Scientific boundaries

P versus BPP remains unresolved. The repository studies restricted arithmetic-circuit models and finite exact verification. The labels below describe the evidence available in this public artifact.

| Evidence | What it establishes |
|---|---|
| Lean theorem | The exact elaborated statement under its stated hypotheses and audited foundations. |
| Conditional result | An implication from the supplied hypotheses. The rank and exponent inputs are visible in the checked interfaces. |
| Written proof | A mathematical argument whose assumptions and dependencies must be checked by its reader. |
| Executable finite check | The reported outcome on the enumerated cases or encoded constraint. |
| Independent human expert review | A separate evaluation of the mathematics, specification and scientific significance. This artifact records no completed independent expert review. |

The \(49/72\) envelope is an upper bound from a particular numerical rank formula within a geometric framework. Attainment by that envelope at two vertices does not imply a lower bound for tensor rank, PIT, or any implementation. The source includes no fixed-tape runtime theorem or measured speedup. Recent literature reports a different tensor-network contraction route to a smaller leading width exponent at growing degree. Priority and relative practical performance have not been established. [Literature notes](docs/LITERATURE.md)

## Scope of the two formalization strands

The source audit covers the declarations in the [public inventory](verification/INVENTORY.md). The table describes the public components and remaining obligations of the two strands. Its scope is the public source and inventory.

| Phase | Verified scope and open obligation |
|---|---|
| Uniform witnesses | Six fixed shapes from one rank ray, rounding and a common rank bound; constructing verified plans for all legal circuit pairs remains open. |
| Integer PIT refinement | Correct guard semantics and local record / magnitude bounds; the full fixed-tape bit-time theorem remains open. |
| Rectangular rank | Exact-rank foundations, real homogeneity and subadditivity, rational slack, finite-base witnesses; the upper rank premise at (3,1,1) is external. |
| Boolean certificate generation | Unique dense extension, substitutions, projection and structural counting; a compiler from the universal partition-polynomial hypothesis is open. |
| Boolean execution and time | Independent classical norm, ordered composition and conditional cost calculation; full fixed-tape time and off-promise branch costs are open. |
| Adversarial review | Proofs, negative cases, axiom checks and local archive replay were audited; independent human expert review and priority assessment remain open. |
