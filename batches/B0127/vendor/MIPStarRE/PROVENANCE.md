# Provenance

Repository: https://github.com/LionSR/MIPStarRE
Revision: 3692b0006ac09224ae640c945fb46d6025821ce4.
Licence: Apache License 2.0 (MIPStarRE/LDT/LICENSE, MIPStarRE/Quantum/LICENSE).

Shipped: the directories MIPStarRE/LDT and MIPStarRE/Quantum, the 322 Lean files in the import
closure of the modules of B0127, at their upstream paths, unchanged except as listed below.

Changes:
- lakefile.toml is written for B0127: Mathlib pinned to fc4f59e5, sibling packages required by path,
  linter warnings switched off.
- The files below have compatibility edits for Lean v4.36.0 and Mathlib fc4f59e5 (see ../../NOTICE) and
  say so on their first line:
  - MIPStarRE/LDT/Basic/DistributionAvg.lean
  - MIPStarRE/LDT/Basic/Distribution.lean
  - MIPStarRE/LDT/Basic/DistributionPMF.lean
  - MIPStarRE/LDT/Basic/DistributionUniformSums.lean
  - MIPStarRE/LDT/Basic/PMFAverages.lean
  - MIPStarRE/LDT/Basic/PMFUniformAverages.lean
  - MIPStarRE/LDT/CommutativityPoints/Defs.lean
  - MIPStarRE/LDT/ExpansionHypercubeGraph/Defs/Core.lean
  - MIPStarRE/LDT/ExpansionHypercubeGraph/Defs/Fourier.lean
  - MIPStarRE/LDT/GlobalVariance/Defs/Core.lean
  - MIPStarRE/LDT/GlobalVariance/Theorems/SelfConsistencyTransport/Utilities.lean
  - MIPStarRE/LDT/MainInductionStep/Theorems/InductionParameterBounds/Averaging.lean
  - MIPStarRE/LDT/MakingMeasurementsProjective/QXPLayerIdentities/PositiveGram/Sigma.lean
  - MIPStarRE/LDT/MakingMeasurementsProjective/QXPLayer/RankReduction/Sigma.lean
  - MIPStarRE/LDT/MakingMeasurementsProjective/QXPLayer/TruncationCombinatorics.lean
  - MIPStarRE/LDT/Pasting/Bernoulli/MatrixChernoff.lean
  - MIPStarRE/LDT/Pasting/Bernoulli/Scalar.lean
  - MIPStarRE/LDT/Pasting/Defs/Tuples.lean
  - MIPStarRE/LDT/Pasting/Sandwich/GHatSandwich.lean
  - MIPStarRE/LDT/Preliminaries/PolynomialAgreement.lean
  - MIPStarRE/LDT/Preliminaries/Polynomials.lean
  - MIPStarRE/LDT/SelfImprovement/MatrixRealization/Canonical/StrongDuality/Separation.lean
  - MIPStarRE/Quantum/FiniteHilbert.lean
  - MIPStarRE/Quantum/ProjectorONB.lean
