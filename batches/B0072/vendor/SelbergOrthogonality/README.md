# The Riemann hypothesis, the orthogonality conjectures and the degree conjecture fail in the Selberg class

[![Lean](https://github.com/FireflySentinel/selberg-class-counterexamples/actions/workflows/lean.yml/badge.svg)](https://github.com/FireflySentinel/selberg-class-counterexamples/actions/workflows/lean.yml)

For every integer $d\ge 5$, the [paper](paper/selberg.pdf) determines the possible leading terms of matrices of prime sums for primitive functions of degree $d$ in the Selberg class with $d$ distinct unimodular parameters at each prime. A single pair violates Selberg's Conjectures A and B, the Riemann hypothesis, the Lindelöf hypothesis and the density hypothesis.

In every integer degree $d\ge 11$, two distinct primitive functions have mixed and diagonal sums $\log\log x+O(1)$. Every primitive Dirichlet character gives distinct primitive twists satisfying the Riemann hypothesis. The paper gives counterexamples to Piatetski-Shapiro's converse conjecture for every integer $d\ge 9$. For every real $d>3$, it constructs a primitive function whose completion has no zeros on the critical line.

## Lean formalization

The [Comparator configuration](lean/comparator.json) lists all 16 theorems in the paper. The [challenge](lean/SelbergChallenge.lean) imports only the [definitions](lean/SelbergDefinitions.lean) and their Mathlib dependencies. The [proofs](lean/SelbergOrthogonality.lean) use the same definitions. Each theorem number below links to its statement, and each Lean name links to its proof in the `Selberg` namespace.

| Theorem | Result | Lean declaration |
| --- | --- | --- |
| [1.3](lean/SelbergChallenge.lean#L11) | The range of prime sum matrices | [`range_theorem`](lean/SelbergOrthogonality.lean#L25) |
| [1.4](lean/SelbergChallenge.lean#L19) | Failure of orthogonality under the Riemann hypothesis for every primitive Dirichlet twist | [`twists_theorem`](lean/SelbergOrthogonality.lean#L44) |
| [1.5](lean/SelbergChallenge.lean#L31) | Simultaneous construction from local Euler factors | [`main_theorem`](lean/SelbergOrthogonality.lean#L56) |
| [3.1](lean/SelbergChallenge.lean#L41) | Prescribed products of prime coefficients | [`prescription_theorem`](lean/SelbergOrthogonality.lean#L67) |
| [4.3](lean/SelbergChallenge.lean#L47) | Natural boundaries for Rankin–Selberg convolutions and coefficientwise products | [`boundary_theorem`](lean/SelbergOrthogonality.lean#L73) |
| [4.4](lean/SelbergChallenge.lean#L57) | Diagonal and mixed sums of order $\log x$ | [`large_theorem`](lean/SelbergOrthogonality.lean#L84) |
| [6.8](lean/SelbergChallenge.lean#L65) | Lower bounds for the number of zeros off the critical line | [`density_theorem`](lean/SelbergOrthogonality.lean#L93) |
| [7.2](lean/SelbergChallenge.lean#L70) | Positive coefficients and simple real zeros near one | [`nearOne_theorem`](lean/SelbergOrthogonality.lean#L98) |
| [7.3](lean/SelbergChallenge.lean#L79) | A simple zero at one and a prime sum asymptotic | [`one_theorem`](lean/SelbergOrthogonality.lean#L107) |
| [9.1](lean/SelbergChallenge.lean#L86) | A bound for the diagonal sum under a zero-free condition | [`rhDiag_theorem`](lean/SelbergOrthogonality.lean#L114) |
| [11.1](lean/SelbergChallenge.lean#L92) | Square-summability at the primes with weight $1/p$ and simple zeros on the critical line | [`rh_theorem`](lean/SelbergOrthogonality.lean#L120) |
| [14.1](lean/SelbergChallenge.lean#L111) | Real degrees above four with simple zeros on the critical line | [`rhDegree_theorem`](lean/SelbergOrthogonality.lean#L140) |
| [14.2](lean/SelbergChallenge.lean#L118) | Absence of prime elements | [`noPrime_theorem`](lean/SelbergOrthogonality.lean#L147) |
| [14.3](lean/SelbergChallenge.lean#L122) | Two distinct factorizations into primitive functions in degree seven | [`ufd_theorem`](lean/SelbergOrthogonality.lean#L151) |
| [15.1](lean/SelbergChallenge.lean#L136) | An upper bound for the zero-density exponent | [`densityUpper_theorem`](lean/SelbergOrthogonality.lean#L165) |
| [15.4](lean/SelbergChallenge.lean#L143) | Sharp zero-density exponents in every real degree above three | [`combined_theorem`](lean/SelbergOrthogonality.lean#L172) |

## Building and comparing the proofs

On Linux x86-64, install elan, Zstandard and Bubblewrap. The [release cache](https://github.com/FireflySentinel/selberg-class-counterexamples/releases/tag/selberg-deps-lean4.35.0) supplies the compiled dependencies for Lean 4.35.0. From the repository root, run

```sh
cd lean
lake exe mathlib/cache get
curl -fsSL https://github.com/FireflySentinel/selberg-class-counterexamples/releases/download/selberg-deps-lean4.35.0/selberg-deps-lean4.35.0-linux-x86_64.tar.zst | tar --zstd -xf -
lake build
ulimit -s unlimited
lake comparator --config comparator.json
```

The 16 `sorry` warnings come from the statements in `SelbergChallenge.lean`. CI rejects `sorry` and `admit` in the proof library and its dependencies in this repository.

The [vendored libraries](lean/vendor/) contain adapted portions of [abc-lean](https://github.com/lsernau/abc-lean) and [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd). Their source revisions and notices are recorded in [Arithmetic](lean/vendor/Arithmetic/NOTICE) and [PrimeNumberTheoremAnd](lean/vendor/PrimeNumberTheoremAnd/ATTRIBUTION.md).
