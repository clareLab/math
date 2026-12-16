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

Each batch is a standalone Lake project under `batches/`; `batches/<batch>/<batch>/Verify.lean` proves every statement of `batches/<batch>/<batch>/Statements` and prints its axioms. `just build <batch>` builds a batch.

License: MIT.
