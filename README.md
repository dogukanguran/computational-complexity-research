# Computational Complexity Research

Doğukan Güran (Independent Researcher, Türkiye) leads this independent research project. It studies when randomness can be removed from efficient computation. Does every bounded-error randomized polynomial-time decision algorithm admit a deterministic polynomial-time algorithm? The current work examines polynomial identity testing (PIT) for structured arithmetic circuits and exact Boolean verification. It establishes results about these subproblems. The relationship between P and BPP remains open in this work.

## Checked results

- **Balanced contraction geometry.** For a positively scaled legal four-region shape, the displayed rectangular numerical envelope is at most $49d/72$ after orientation. A separate six-vertex proof evaluates the envelope exactly at each vertex. The exact-rank interpretation assumes an external envelope theorem and, for the vertex route, the stated exponent laws.
- **Exact integer polynomial norms.** The typed schoolbook kernel computes the squared coefficient norm under its stated guard semantics. Successful answers are exact and guaranteed within the implemented promise for the stated degree range. Valid supplied rational matrix witnesses support a separate exact contraction.
- **Dense Boolean verification.** Finite integer truth arrays represent a topologically ordered Boolean circuit. The checked local equations yield soundness, completeness, UNSAT certification, and the unique exact count within the specified layout. A compressed representation requires a separate proved compiler and assumptions.
- **Exact multiplication.** Finite bilinear witness identities support tensor composition, padding and cropping, Strassen's seven-product fixture, denominator clearing, and recursively scaled exact integer multiplication under the validity hypotheses.

See [contribution traceability](CONTRIBUTIONS.md), the [scientific status](SCIENTIFIC-STATUS.md), and the [theorem inventory](verification/INVENTORY.md). The Lean sources state the exact hypotheses.

## Evidence and limitations

P versus BPP remains unresolved. The statements in the public Lean inventory have explicit model and validity hypotheses. The geometric bound is a theorem about a numerical envelope. An exact-rank conclusion also needs its external rank premise. The Boolean and norm results apply to the given finite representations and typed inputs. The repository contains written arguments and runnable examples alongside the checked components, with their evidence and scope identified separately.

The source package includes 241 audited Lean theorem declarations and 55 executable Lean checks. The theorem count includes earlier results and supporting lemmas. The boundary between functional correctness, running-time claims, and external evidence is documented in [Limitations](LIMITATIONS.md). In particular, the package supplies neither end-to-end fixed-tape complexity bounds for the underlying research claims nor a claim to the fastest PIT. The [literature review](LITERATURE-REVIEW.md) discusses the integer PIT baseline, a reported stronger leading width exponent at growing degree, external rectangular matrix multiplication, and the arithmetic lower-bound candidates relevant to compressed Boolean certification.

## Reproduce and cite

Use [the reproduction instructions](REPRODUCE.md) to verify a clean source export and run the pinned replay. Compare your outputs with [the recorded verification results](verification/RESULTS.md). Source attribution is in [References](REFERENCES.md) and [BibTeX](references.bib). For a release citation, record the tag and archive SHA-256, along with the relevant theorem or source file. The [v0.1.0 release](https://github.com/dogukanguran/computational-complexity-research/releases/tag/v0.1.0) is the original proof artifact. [CITATION.cff](CITATION.cff) identifies the software artifact. The project-owned sources are licensed under the [Apache License, Version 2.0](LICENSE). See [NOTICE](NOTICE) and [dependency attribution](docs/DEPENDENCIES.md).

The [research methodology](RESEARCH-METHODOLOGY.md) describes evidence and attribution standards. [AI disclosure](AI-DISCLOSURE.md) records substantial assistance and the limits of internal review. The [responsible research policy](RESPONSIBLE-RESEARCH.md) sets the review and disclosure process. Use [the security policy](SECURITY.md) for private vulnerability reporting. Independent academic criticism is welcome, particularly of statement fidelity, scope, and the relationship between the checked components and external claims. [Review guidance](CONTRIBUTING.md)
