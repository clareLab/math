# math

- [B0001](batches/B0001)
  - R0001 Levin's universal search on Mathlib multi-stack Turing machines: for every polynomial-time verifier there is a sound searcher that finds an accepted witness within a fixed polynomial of the running time of any machine that finds one
  - R0002 A Levin universal searcher for satisfiability runs in polynomial time on all satisfiable formulas if and only if P = NP
  - R0003 Every satisfiable formula has a satisfying assignment of logarithmic time-bounded Kolmogorov complexity (Levin's Kt) given the formula if and only if P = NP
  - R0004 Time hierarchy on Mathlib multi-stack Turing machines: some language decidable in exponential time is not decidable in polynomial time
  - R0005 Every polynomial-time decider errs on the exponential-time diagonal language at inputs of infinitely many lengths
  - R0006 No multi-stack Turing machine decides whether a stack program halts on its own code
  - R0007 Busy beaver dominance: for every computable function g and all large n, some stack program of at most n bits halts on empty input but not within g(n) steps
- [B0002](batches/B0002)
  - R0008 Cook's theorem: for every n the pigeonhole formula PHP(n+1, n) has an extended-resolution refutation with at most 2(n+1)^3 extension variables and 7(n+1)^4 resolution lines
- [B0003](batches/B0003)
  - R0009 Half-radius recovery of unique 3-SAT witnesses: an explicit adaptive decoder making at most 256 n N^4 queries returns the unique satisfying assignment of every uniquely satisfiable exact-3 CNF from any answers within Hamming distance floor(N/2) of the unique solutions of its cross-masked gadget formulas on N variables
  - R0010 Few-solution half-radius search: with deterministic isolation by linear tests over GF(2^m), (n-1) C(s,2) < 2^m, half-radius answers yield a satisfying assignment of every exact-3 CNF with between 1 and s solutions, within an explicit query bound
  - R0011 Padded half-radius recovery: answers within Hamming distance floor(M/2) on gadget formulas padded to any odd M >= N variables recover the unique satisfying assignment with at most 256 n (2N-1)^4 queries, independent of M
- [B0004](batches/B0004)
  - R0012 NP-hardness of exact 3-SAT under a near-independence promise: for every eps > 0 an explicit satisfiability-preserving reduction from 3-SAT to exact 3-CNFs whose uniform law on satisfying assignments has single and pairwise biases at most M^(-1+eps), M the number of clauses
  - R0013 Parameterised reduction from k-Clique to exact 3-SAT with single and pairwise solution biases at most C log2(M+2)/M and at most 2^(14+a k^2) (k^2+1) (N+1)^4 clauses
  - R0014 Parameterised reduction from k-Clique to exact 3-SAT with single and pairwise solution biases at most f(M)/M for any monotone unbounded f, with at most h(k) (N+1)^4 clauses
  - R0015 Search at bias C/M: an explicit deterministic algorithm with a GF(2) affine-system oracle returns a satisfying assignment of every exact 3-CNF that admits a law on its solutions with single and pairwise biases at most C/M, using at most the sum over j <= 3C of binom(3M, j) oracle calls
  - R0016 Parameter-preserving reduction from binary k-Vector-Sum to exact 3-SAT in which every model has exactly 6k clauses with exactly two true literals
- [B0005](batches/B0005)
  - R0017 Nordström–Razborov conjecture: every minimally unsatisfiable set of m k-DNF formulas with no complementary literals in a term, minimal in that replacing one term of one formula by any proper subterm makes the set satisfiable, has at most (km)^k variables
- [B0006](batches/B0006)
  - R0018 Exponent k for precise implication: if m k-DNF formulas precisely imply a CNF over disjoint (k+1)-bit XOR blocks whose clauses contain no complementary literals, those blocks contain at most (k+1)(1+k+k·2^(k+1))^(k-1)·m^k variables
  - R0019 Space transfer from semantic k-DNF resolution to resolution: if a CNF with clauses of width at most c is substituted through k-non-authoritarian functions on disjoint blocks of at most r bits, a semantic R(k) refutation of the substituted formula in formula space s with d axiom downloads yields a resolution refutation of the original formula in variable space at most 2b, with at most d downloads and length at most d(1+3^b·c), where b = (1+k+k·2^r)^(k-1)·s^k
  - R0020 Black-white pebbling from semantic k-DNF resolution: a semantic R(k) refutation in formula space s, with d axiom downloads and length l, of the (k+1)-bit XOR substitution of the pebbling formula of a graph yields a black-white pebbling of its target with at most 2(1+k+k·2^(k+1))^(k-1)·s^k + 1 pebbles in fewer than min(4d, 4l) moves
  - R0021 Constant-space time-space gap for semantic k-DNF resolution: for every k ≥ 1 and every large enough constant formula space s there are a larger constant space s' and constants a, b, c such that for every n some CNF with between (n+1)/(3(k+1)) and a(n+1) clauses of width at most 3(k+1) makes every semantic R(k) refutation in space s use more than n²/4 axiom downloads, while resolution with weakening refutes it in space s with length at most b(n+1)² and in space s' with length at most c(n+1)
- [B0007](batches/B0007)
  - R0022 Short counterexample certificates for two-block QBF: in a CNF of width d with an inner block of k variables, every outer assignment with no inner completion has none on a whole subcube fixed by at most R_d(k) = sum_{j<d} (d-j)·C(k,j) outer positions occurring in the formula
  - R0023 Universal tests for forall-exists CNFs of width d: for every inner block of k variables and index bound N, one set of at most (2(2^(R_d(k))·N+1))^2 outer assignments decides, for every width-d CNF with indices below N, whether every outer assignment has an inner completion
  - R0024 Width lower bound for OR encodings: if a width-d CNF has an inner completion exactly when one of n inputs is true, with an inner block of k variables, then n <= R_d(k) = sum_{j<d} (d-j)·C(k,j)
- [B0008](batches/B0008)
  - R0025 Attachment principle for spectral placement prices: for a finite spectral space X, a point u, a set C not containing u, a subset Y0 of C and lam >= 0, X embeds with all prices kept into a finite spectral space containing a copy of C glued at u that keeps every price of placements into C with u, with joint diagonal delta(X) + delta(C with u)/(lam+1), and for each y in Y0 a point at distance lam/(lam+1)·d(u,y) from u and d(u,y)/(lam+1) from both y and its copy
  - R0026 Books with any number of pages are spectral: if Euclidean (n+1)-space carries spectral prices and every complete geodesic space with spectral prices is CAT(0), then for every m the bounded piece of the m-page Euclidean book over an n-dimensional spine (heights in [0,1], spine cube [-1,1]^n) is realised in a space with spectral prices
  - R0027 Spectral metrics need not be of negative type: under the same two hypotheses for the plane, the ten-point metric with eight points at mutual distance 2 and two points at distance 2/sqrt(3) from all others is realised in a space with spectral prices and is not of negative type
  - R0028 Spectral metrics need not embed in L1: under the same two hypotheses for the plane, the five-point metric with three points at mutual distance 2, two at distance 1 and cross distances sqrt(5)/2 is realised in a space with spectral prices and embeds isometrically in no L1 space
  - R0029 Spectral metrics need not embed in l2-products of trees: under the same two hypotheses for the plane, an explicit seven-point metric is realised in a space with spectral prices and embeds isometrically in no l2-product of spaces satisfying the four-point condition, Hilbert spaces included
  - R0030 The square-root-rank metric on the five binary 2x2 matrices 0, I, e11, e22 and e11+e12 is realised in a space with spectral prices, if Euclidean 3-space carries spectral prices and every complete geodesic space with spectral prices is CAT(0)
- [B0009](batches/B0009)
  - R0031 Tight length-space trade-off for resolution: for a constant C and all 1 ≤ r ≤ n some CNF with Θ(rn) clauses of width at most 6 has refutations in formula space s taking Θ(rn²/s) axiom downloads and length for every C ≤ s ≤ r/12, and Θ(rn) in space Cr, lower bounds holding for every semantic R(1) refutation and upper bounds attained by resolution with weakening
  - R0032 Tight cumulative-space curve for resolution: for a constant C and all 1 ≤ r ≤ n with rn ≥ 3 some CNF with Θ(rn) clauses of width at most 6 has least cumulative space (the sum over all steps of the number of formulas held) Θ(rn²) at every peak formula space C ≤ s ≤ r/4, where the length is Θ(rn²/s), and Θ(r²n) over all peaks, attained at peak Cr, lower bounds holding for every semantic R(1) refutation and upper bounds attained by resolution with weakening
  - R0033 Simultaneous length and cumulative-space gain from relaxing peak space by a constant factor: for a constant C, every peak formula space s ≥ C and every factor g there are arbitrarily large CNFs of width at most 6 refutable by resolution with weakening in peak space s that have such a refutation in peak space 4Cs whose length and cumulative space are below 1/g of the axiom downloads and of the cumulative space of every semantic R(1) refutation in peak space s

Each batch is a standalone Lake project under `batches/`; `batches/<batch>/<batch>/Verify.lean` proves every statement of `batches/<batch>/<batch>/Statements` and prints its axioms. `just build <batch>` builds a batch.

License: MIT, except the third-party code in `batches/B0008/OAI` (Apache-2.0) and
`batches/B0008/FixedPointTheorems` (MIT, with an Apache-2.0 patch); see `batches/B0008/NOTICE`.
