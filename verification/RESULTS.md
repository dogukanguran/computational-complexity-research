# Reproduced verification

| Check | Result |
|---|---|
| Build | Lean 4.19.0 (6caaee842e94), Lake 5.0.0, Mathlib v4.19.0 pinned at c44e0c8ee63ca166450922a373c7409c5d26b00b |
| Proof audit | 241 exact elaborated types and transitive axiom sets. All observed foundations are drawn from propext, Classical.choice and Quot.sound. Nine Lake dependency pins match. |
| Executable Lean | 29 dense Boolean tests, 16 grouped schoolbook norm tests and 10 rectangular witness tests |
| Exact rational Python | Six vertex values, 14,332 balanced integral shapes through degree 32, and 300 seeded rational convex combinations |
| SymPy and Z3 | One exact geometric factorization. Negated denominator and factor sign checks were unsatisfiable. Integer Booleanity fixture also had no counterexample. |
| Adversarial cases | Invalid witnesses and crops, signed arithmetic, rational Booleanity cancellation, zero modulo 5 for a nonzero integer norm, empty/unequal-width regions and typed guard edge cases |

The local tests ran on arm64 macOS with Python 3.9.6, SymPy 1.13.3 and Z3 4.13.3. This report contains finite test results and proof checks. No runtime benchmarks are provided. The proposed GitHub Actions workflow was reviewed locally and has no remote run record.
