# Prime Number Theorem and More

The 68 Lean files in [PrimeNumberTheoremAnd](PrimeNumberTheoremAnd/) are adapted from [AlexKontorovich/PrimeNumberTheoremAnd at commit `127b50e33f6033e2147921167a117af96d9ba4ea`](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/127b50e33f6033e2147921167a117af96d9ba4ea). Each file retains its upstream path relative to this directory. The upstream [toolchain](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/127b50e33f6033e2147921167a117af96d9ba4ea/lean-toolchain) uses Lean 4.35.0 and its [manifest](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/127b50e33f6033e2147921167a117af96d9ba4ea/lake-manifest.json) pins Mathlib to `56a005855ea17e0b0958f73ec801ae140b0a1679`.

The [Apache License, Version 2.0](LICENSE) is reproduced from that commit. [NOTICE](NOTICE) records the original copyright and authorship notices by file.

## Changes for the Selberg class formalization

The local package retains the declarations needed for the proofs and uses Lean modules with explicit public imports and sections. Unused declarations, comments, blueprint annotations and the dependency on LeanArchitect were removed. Imports, local notation and some proof steps were adjusted. For example, [MediumPNT.lean](PrimeNumberTheoremAnd/MediumPNT.lean) uses `ENNReal.mul_lt_top`, and [Rectangle.lean](PrimeNumberTheoremAnd/Rectangle.lean) proves the preimage identity locally.
