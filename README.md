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

Each batch is a standalone Lake project under `batches/`; `batches/<batch>/<batch>/Verify.lean` proves every statement of `batches/<batch>/<batch>/Statements` and prints its axioms. `just build <batch>` builds a batch.

License: MIT.
