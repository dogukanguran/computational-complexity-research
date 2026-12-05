# Academic references

Audit date: 5 December 2026. Each entry identifies its primary record, reviewed version, scope of inspection and role. “Inspected” records a targeted reading, and external preprints retain the status of reported claims. The bibliography combines the public antecedents of both manuscript strands and related source audits. Unpublished project records and private evidence are excluded from the citation list. See the [model comparison](LITERATURE-REVIEW.md).

### cggm

Nikolai Chukhin, Karthik Gajulapalli, Alexander Golovnev, Ivan Mihajlin. *A Little Derandomization Goes a Long Way: Unconditional Circuit Lower Bounds using Low-Degree PIT*. 2026-11-05. arXiv:2611.07972v1. [Primary source](https://arxiv.org/html/2611.07972v1)

**Evidence.** Sections inspected. Theorem 5, §§8.2–8.4, Lemmas 8.3–8.7. Integer typed PIT, balanced frontier and coefficient norm baseline, and assignment-polynomial specialization. Uses its asymmetric norm promise.

### avz

Alimzhan Amanov, Maxim van den Berg, Jeroen Zuiddam. *Multiplying matrices via polynomials: exposition and barriers*. 2026-10-21. arXiv:2610.30054v1. [Primary source](https://arxiv.org/html/2610.30054v1)

**Evidence.** Sections inspected. Theorem 1.2 and §§2–4. Every-field exact asymptotic rank upper envelope. Spectral proof remains external.

### uznanski

Przemysław Uznański. *Rectangular matrix multiplication from polynomial products*. 2026-10-11. arXiv:2610.10494v2. [Primary source](https://arxiv.org/html/2610.10494v2)

**Evidence.** Sections inspected. Theorems 1.1–1.2 and general shape/complex character argument. Characteristic-zero comparison; establishing exact rational witnesses requires an appropriate descent/model argument.

### pass

Rafael Pass. *Matrix Multiplication from Polynomial Packings: A Constructive and Elementary Proof of ω≤9/4*. 2026-10-30. arXiv:2610.28627v2. [Primary source](https://arxiv.org/html/2610.28627v2)

**Evidence.** Sections inspected. Corollary 4.4 and §4.3. Fixed rational square identities with slack and integer recursion, historical square-exponent route.

### strassen

Volker Strassen. *Gaussian elimination is not optimal*. 1969. Numerische Mathematik 13, 354–356. [Primary source](https://doi.org/10.1007/BF02165411)

**Evidence.** Identity inspected. Seven-product square identity reproduced algebraically and in Lean. Finite correctness is independent of runtime benchmarking.

### spectrum

Volker Strassen. *The asymptotic spectrum of tensors*. 1988. Journal für die reine und angewandte Mathematik 384, 102–152. [Primary source](https://www.degruyterbrill.com/document/doi/10.1515/crll.1988.384.102/html)

**Evidence.** Publisher record and later exposition inspected. Spectrum characterization used by AVZ, §§2–4. The original full text was unavailable in the earlier inspection. No formal import.

### razshpilka

Ran Raz, Amir Shpilka. *Deterministic polynomial identity testing in non-commutative models*. 2005. Computational Complexity 14, 1–19. [Primary source](https://www.cs.tau.ac.il/~shpilka/publications/RazShpilka_PIT.pdf)

**Evidence.** Sections inspected. White-box pure set-multilinear and noncommutative ABP tests. Fixed common structure is a restriction.

### acdmdepth

Vikraman Arvind, Abhranil Chatterjee, Rajit Datta, Partha Mukhopadhyay. *Beating Brute Force for Polynomial Identity Testing of General Depth-3 Circuits*. 2018-06-04. ECCC TR18-111, original. [Primary source](https://eccc.weizmann.ac.il/report/2018/111/)

**Evidence.** Sections inspected. Theorem 1 and §4, depth-three product constraints over Q or C. Different input class.

### shpilka

Amir Shpilka. *Polynomial-size hitting sets for any-order read-once algebraic branching programs with bounded individual degrees*. 2026-11-21. ECCC TR26-314, revision 1. [Primary source](https://eccc.weizmann.ac.il/report/2026/314/)

**Evidence.** Sections inspected. Hitting sets for structured ROABPs. Earlier audit compares Theorem 1.2 of the original. Different guarantee and width parameters.

### andrews

Robert Andrews. *On Matrix Multiplication and Polynomial Identity Testing*. 2022-08-01. arXiv:2208.01078v1. [Primary source](https://arxiv.org/abs/2208.01078v1)

**Evidence.** Abstract and comparison inspected. Border-rank lower bounds give hitting-set generators, a distinct direction and access model.

### graph

Zhengyang Wang, Yichuan Cao, Hongbo Li, Xiao-Shan Gao. *Three-Block Bounds for the Asymptotic Rank of Weighted Graph Tensors*. 2026-11-27. arXiv:2611.37796v1. [Primary source](https://arxiv.org/abs/2611.37796v1)

**Evidence.** Metadata and comparison inspected. Main three-block bounds, adjacent tensor contraction context. No bit-time PIT consequence imported.

### ajs

Vikraman Arvind, Pushkar S. Joglekar, Srikanth Srinivasan. *Arithmetic Circuits and the Hadamard Product of Polynomials*. 2009. FSTTCS 2009 proceedings. [Primary source](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.FSTTCS.2009.2304)

**Evidence.** Sections inspected. Theorem 4, noncommutative Hadamard product ABP construction. Prior coefficientwise technique; different representation.

### acdmhadamard

Vikraman Arvind, Abhranil Chatterjee, Rajit Datta, Partha Mukhopadhyay. *Fast Exact Algorithms Using Hadamard Product of Polynomials*. 2020-06-01. arXiv:1807.04496v2 (v1 2018-07-12). [Primary source](https://arxiv.org/abs/1807.04496v2)

**Evidence.** Sections inspected. Exact multilinear coefficient computation and support detection. ECCC TR18-111 identifies the separate depth-three report, not this arXiv title.

### gp

Joshua A. Grochow, Toniann Pitassi. *Circuit complexity, proof complexity, and polynomial identity testing*. 2014-04-15. arXiv:1404.3820v1. [Primary source](https://arxiv.org/abs/1404.3820v1)

**Evidence.** Introduction and abstract inspected. Ideal Proof System relates algebraic identities to UNSAT, via different certificates.

### williams

Ryan Williams. *Strong ETH Breaks With Merlin and Arthur: Short Non-Interactive Proofs of Batch Evaluation*. 2016. CCC 2016 proceedings. [Primary source](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2016.2)

**Evidence.** Sections inspected. Theorems 3.2–3.3 and Corollary 3.5. Batch evaluation and counting protocols with different verifier resources.

### mw

Cody D. Murray, R. Ryan Williams. *Circuit Lower Bounds for Nondeterministic Quasi-Polytime: An Easy Witness Lemma for NP and NQP*. 2017-12-22. ECCC TR17-188, original. [Primary source](https://eccc.weizmann.ac.il/report/2017/188/)

**Evidence.** Sections inspected. Theorem 1.1. Fine-grained GAP-UNSAT premise; separate lower-bound route.

### mazorpass

Noam Mazor, Rafael Pass. *Counting from Geographic Information Retrieval: An Elementary Refutation of ETH*. 2026-11-27. ECCC TR26-347, original. [Primary source](https://eccc.weizmann.ac.il/report/2026/347/)

**Evidence.** Abstract and model inspected. Fixed-width counting, different gate-encoding size regime. External result only.

### sheshadri

Karthik Sheshadri. *Coefficient-space computation and arithmetic tensor complexity: Deterministic algorithms, integral descent, and smoothability*. 2026-12-01. arXiv:2612.00999v1. [Primary source](https://arxiv.org/pdf/2612.00999v1)

**Evidence.** Sections inspected. Theorems 9.4, 9.11, 9.20, 9.21 and Lemma 18.8. Stronger reported leading width exponent at growing degree, square-blocking overlap, and supplied truth-array verification.

### ki

Valentine Kabanets, Russell Impagliazzo. *Derandomizing Polynomial Identity Tests Means Proving Circuit Lower Bounds*. 2004. Computational Complexity 13, 1–46. [Primary source](https://www.cs.sfu.ca/~kabanets/Research/poly.html)

**Evidence.** Author abstract and versions inspected. General integer PIT disjunction for circuit lower bounds, background only.

### iw

Russell Impagliazzo, Avi Wigderson. *P = BPP if E requires exponential circuits: derandomizing the XOR lemma*. 1997-05. STOC 1997 proceedings. [Primary source](https://doi.org/10.1145/258533.258590)

**Evidence.** Publisher and author preprint inspected. Main theorem, worst-case exponential Boolean circuit hardness in E gives P = BPP. Its hypothesis is outside this package.

### nw

Noam Nisan, Avi Wigderson. *Hardness vs randomness*. 1994-10. Journal of Computer and System Sciences 49(2). [Primary source](https://www.sciencedirect.com/science/article/pii/S0022000005800431)

**Evidence.** Publisher abstract inspected. Hardness-based pseudorandom generators, historical context.

### fs

Michael A. Forbes, Amir Shpilka. *On Identity Testing of Tensors, Low-rank Recovery and Compressed Sensing*. 2011-11-02. arXiv:1111.0663v1. [Primary source](https://arxiv.org/abs/1111.0663v1)

**Evidence.** Abstract and comparison inspected. Tensor/PIT results for structured inputs, not the typed DAG cost.

### agks

Manindra Agrawal, Rohit Gurjar, Arpita Korwar, Nitin Saxena. *Hitting-sets for ROABP and Sum of Set-Multilinear circuits*. 2014-06-29. arXiv:1406.7535v1. [Primary source](https://arxiv.org/abs/1406.7535v1)

**Evidence.** Sections inspected. Theorems 1–2 use unknown-order ROABPs and restricted sums of depth-three circuits.

### gkst

Rohit Gurjar, Arpita Korwar, Nitin Saxena, Thomas Thierauf. *Deterministic Identity Testing for Sum of Read-Once Oblivious Arithmetic Branching Programs*. 2015-05-16. arXiv:1411.7341v2. [Primary source](https://arxiv.org/abs/1411.7341v2)

**Evidence.** Abstract and comparison inspected. Sums of ROABPs with structural restrictions.

### fss

Michael A. Forbes, Ramprasad Saptharishi, Amir Shpilka. *Pseudorandomness for Multilinear Read-Once Algebraic Branching Programs, in any Order*. 2013-09-22. arXiv:1309.5668v1. [Primary source](https://arxiv.org/abs/1309.5668v1)

**Evidence.** Sections inspected. Lemma 2.2 uses group-order layers; a bound for this model does not give one for arbitrary mixed frontier cuts.

### ayz

Noga Alon, Raphael Yuster, Uri Zwick. *Color-coding*. 1995-07. Journal of the ACM, journal version. [Primary source](https://doi.org/10.1145/195058.195179)

**Evidence.** Published paper inspected. Perfect-hash and colorful-selection antecedent; historical finite-field transfer context.

### ax

James Ax. *Zeroes of Polynomials Over Finite Fields*. 1964-04. American Journal of Mathematics 86(2). [Primary source](https://doi.org/10.2307/2373163)

**Evidence.** Original paper inspected. §2, proof of Chevalley–Warning used for degree/count obstruction outside shipped proof dependencies.

### oseledets

Ivan V. Oseledets. *Tensor-Train Decomposition*. 2011. SIAM Journal on Scientific Computing 33(5). [Primary source](https://epubs.siam.org/doi/abs/10.1137/090752286)

**Evidence.** Publisher record and earlier comparison inspected. Unfolding ranks and tensor train representation; not a uniform Turing PIT theorem.

### hvm

Ivan Hu, Dieter van Melkebeek, Andrew Morgan. *Polynomial Identity Testing via Evaluation of Rational Functions*. 2025-01-02. arXiv:2211.01062v4. [Primary source](https://arxiv.org/abs/2211.01062v4)

**Evidence.** Abstract inspected. Rational-function evaluation is a different derandomization route.

### minpart

Théo Borém Fabris, Nutan Limaye, Srikanth Srinivasan, Amir Yehudayoff. *Multilinear Algebraic Branching Programs and the Min-Partition Rank Method*. 2026. CCC 2026 proceedings. [Primary source](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2026.22)

**Evidence.** Sections inspected. Related full-rank constructions and partition restrictions for ABPs.

### bdlz

Arthur Bik, Jan Draisma, Amichai Lampert, Tamar Ziegler. *Strength and partition rank under limits and field extensions*. 2026-08-03. arXiv:2502.10007v2. [Primary source](https://arxiv.org/html/2502.10007v2)

**Evidence.** Sections inspected. Definition 1.12 and Theorem 1.14 context, field-extension and partition-rank results; no certified norm algorithm.

### bdes

Arthur Bik, Jan Draisma, Rob Eggermont, Andrew Snowden. *Uniformity for limits of tensors*. 2024-02-20. arXiv:2305.19866v2. [Primary source](https://arxiv.org/abs/2305.19866v2)

**Evidence.** Abstract and earlier comparison inspected. Limits over algebraically closed characteristic-zero fields differ from finite exact typed circuits.

### bkw

Cornelius Brand, Petteri Kaski, Jiaheng Wang. *Partition Rank and Algebraic Circuit Lower Bounds*. 2026. ESA 2026 proceedings. [Primary source](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ESA.2026.63)

**Evidence.** Sections inspected. Theorem 2 relates rank and multiplicative complexity; distinct from an exact contraction upper bound.

### sin

Peter Sin. *Smith Normal Forms of Incidence Matrices*. 2014-01. arXiv:1401.8210v1. [Primary source](https://arxiv.org/abs/1401.8210v1)

**Evidence.** Sections inspected. §§1–2.1, Smith form background for earlier modular-quotient work. Survey by the author.

### kb

Ravindran Kannan, Achim Bachem. *Polynomial Algorithms for Computing the Smith and Hermite Normal Forms of an Integer Matrix*. 1979. SIAM Journal on Computing 8(4). [Primary source](https://epubs.siam.org/doi/10.1137/0208040)

**Evidence.** Publisher record and abstract inspected. Polynomial bit algorithms for integer normal forms, no typed-DAG speed implication.

### strassen73

Volker Strassen. *Vermeidung von Divisionen*. 1973. Journal für die reine und angewandte Mathematik 264. [Primary source](https://doi.org/10.1515/crll.1973.264.184)

**Evidence.** Original cited in verified proceedings comparison. Division elimination antecedent. No standalone reliance on inaccessible original in this release.

### djps

Pranjal Dutta, Gorav Jindal, Anurag Pandey, Amit Sinhababu. *Arithmetic Circuit Complexity of Division and Truncation*. 2021. CCC 2021 proceedings. [Primary source](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2021.25)

**Evidence.** Publisher abstract inspected. Division and truncation, distinct rational-circuit controls.

### chenye

Qiyuan Chen, Ke Ye. *Partition rank and analytic rank over finite field*. 2026-11-23. arXiv:2611.30721v1. [Primary source](https://arxiv.org/html/2611.30721v1)

**Evidence.** Sections inspected. Theorem 1.1, fixed-tensor-order rank comparison; no exact integer sum-of-squares guarantee.

### oai107

OpenAI. *Exact square and rectangular matrix multiplication exponents over every field*. 2026-11-24. Scope note and pinned Lean source at 3344da59991ed94f9ba711217b29c1d760badfa6. [Primary source](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/107.md)

**Evidence.** Scope note and rectangular_exponent statement inspected. Formal division-free circuit exponent; the model bridge and external replay remain open locally.

### oai379

OpenAI. *Circuit lower bounds for Hamiltonian cycle and the permanent*. 2026-11-24. Manuscript and scope note at 3344da59991ed94f9ba711217b29c1d760badfa6. [Primary source](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/379.md)

**Evidence.** Formalization scope inspected. Eventual exact superpolynomial circuit lower bounds reported; stronger rates and statement fidelity require separate checks.

### anthropic

Anthropic. *VP ≠ VNP over every field*. 2026-11-23. Issuing repository vp-vnp branch, paper and scope note. [Primary source](https://raw.githubusercontent.com/anthropics/formal-math/vp-vnp/vp-vnp/README.md)

**Evidence.** Primary release and scope inspected. Theorems 1.1/1.4 and Appendix Q are the proof/statement-fidelity targets; release describes exact and approximation claims. Unreplayed candidate. Source credits Claude; institutional label identifies the issuer.

### vvw

Virginia Vassilevska Williams. *The exponents for rectangular matrix multiplication are also tight*. 2026. Author-hosted manuscript, undated copy consulted 2026-12-05. [Primary source](https://people.csail.mit.edu/virgi/rectangularmultopt.pdf)

**Evidence.** Theorem 1 and model inspected. Reports matching lower bounds for the full rectangular formula over every field via tripod optimization. Upper-bound package is independent of this lower-bound claim.

### lu

Houxi Lü. *Polynomial Separation of a Shared Tensor Leg and Matrix Multiplication in Arbitrary Characteristic*. 2026-10-12. arXiv:2610.18914v1. [Primary source](https://arxiv.org/abs/2610.18914v1)

**Evidence.** Abstract inspected. Improved common-leg degeneration, square bound over algebraic closures, no local model bridge.

### shpilkamm

Amir Shpilka. *Exposition of OpenAI’s Matrix Multiplication in Exponent 9/4 (and an explicit algorithm)*. 2026-10-27. ECCC TR26-281. [Primary source](https://eccc.weizmann.ac.il/report/2026/281/)

**Evidence.** Abstract inspected. Reports explicit square base-size bound and weaker rectangular examples via a different construction.

### wuwang

Mengyang Wu, Minghao Wang. *Circuit Lower Bounds for Extended Gate Bases from Subexponential Counting*. 2026-11-02. arXiv:2611.02560v1. [Primary source](https://arxiv.org/abs/2611.02560v1)

**Evidence.** Abstract and main-result comparison inspected. Local reductions and CNF counting for extended gate bases; neither the dense certificate proof nor a comparable typed-PIT bound.
