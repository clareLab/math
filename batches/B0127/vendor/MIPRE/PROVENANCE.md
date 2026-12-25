# Provenance

Repository: https://github.com/vidick/MIPRE-formalization
Revision: 5926bdff5db621f44682a101007ef2fe3ae8d970.
Licence: Apache License 2.0 (MIPRE/LICENSE).

Shipped: the library MIPRE, the 902 Lean files in the import closure of the modules of B0127, at
their upstream paths, unchanged except as listed below. MIPRE/Background/Repetition/TenProofs is a
copy, made by that repository, of part of openai/ten-proofs (Apache License 2.0); its README.md is
kept.

Changes:
- lakefile.toml is written for B0127: Mathlib pinned to fc4f59e5, sibling packages required by path,
  linter warnings switched off.
- The files below have compatibility edits for Lean v4.36.0 and Mathlib fc4f59e5 (see ../../NOTICE) and
  say so on their first line:
  - MIPRE/Background/LIDT/Adapter/Parameters.lean
  - MIPRE/Background/LIDT/Bridge/Field.lean
  - MIPRE/Background/LIDT/Game.lean
  - MIPRE/Background/LIDT/Presentation.lean
  - MIPRE/Background/QLD/Lines.lean
  - MIPRE/Background/QLD/PauliRowPrograms.lean
  - MIPRE/Background/QLD/Regime.lean
  - MIPRE/Cslib/Computability/Machines/Turing/MultiTape/Deterministic.lean
  - MIPRE/Foundations/AmplCommutant.lean
  - MIPRE/Foundations/AncillaModel.lean
  - MIPRE/Foundations/BipartiteModel.lean
  - MIPRE/Foundations/BlockOrder.lean
  - MIPRE/Foundations/Blocks.lean
  - MIPRE/Foundations/CL/Canonical.lean
  - MIPRE/Foundations/CL/Closure.lean
  - MIPRE/Foundations/CL/DetypingProgBits.lean
  - MIPRE/Foundations/CL/DetypingProgCost.lean
  - MIPRE/Foundations/CL/Downsize.lean
  - MIPRE/Foundations/CL/Embedding.lean
  - MIPRE/Foundations/CL/Graph.lean
  - MIPRE/Foundations/CL/Register.lean
  - MIPRE/Foundations/CommutingDilation.lean
  - MIPRE/Foundations/CommutingModel.lean
  - MIPRE/Foundations/CommutingOperator.lean
  - MIPRE/Foundations/Compression.lean
  - MIPRE/Foundations/Correlations.lean
  - MIPRE/Foundations/Cost/FromPartrec.lean
  - MIPRE/Foundations/Cost/PolyTime.lean
  - MIPRE/Foundations/Cost/Semidecide.lean
  - MIPRE/Foundations/Dilation.lean
  - MIPRE/Foundations/DyadicPair.lean
  - MIPRE/Foundations/EPRContraction.lean
  - MIPRE/Foundations/FinitePairExpand.lean
  - MIPRE/Foundations/Games.lean
  - MIPRE/Foundations/GNS.lean
  - MIPRE/Foundations/HalmosDilation.lean
  - MIPRE/Foundations/Halting/LambdaBound.lean
  - MIPRE/Foundations/Introspection/AdaptiveResidual.lean
  - MIPRE/Foundations/Introspection/ErrorBounds.lean
  - MIPRE/Foundations/Introspection/RegisterModel.lean
  - MIPRE/Foundations/LowDegree/Anticomm.lean
  - MIPRE/Foundations/LowDegree/BinaryArtinSchreier.lean
  - MIPRE/Foundations/LowDegree/BinaryCanonical.lean
  - MIPRE/Foundations/LowDegree/BinaryCirculant.lean
  - MIPRE/Foundations/LowDegree/BinaryCirculantProg.lean
  - MIPRE/Foundations/LowDegree/BinaryCyclotomicSeed.lean
  - MIPRE/Foundations/LowDegree/BinaryDegreeFactors.lean
  - MIPRE/Foundations/LowDegree/BinaryEchelon.lean
  - MIPRE/Foundations/LowDegree/BinaryFiniteFieldDegree.lean
  - MIPRE/Foundations/LowDegree/BinaryGCD.lean
  - MIPRE/Foundations/LowDegree/BinaryInverse.lean
  - MIPRE/Foundations/LowDegree/BinaryKummerComposition.lean
  - MIPRE/Foundations/LowDegree/BinaryLinear.lean
  - MIPRE/Foundations/LowDegree/BinaryMatrixSolve.lean
  - MIPRE/Foundations/LowDegree/BinaryNonresidueAlgebra.lean
  - MIPRE/Foundations/LowDegree/BinaryPolynomial.lean
  - MIPRE/Foundations/LowDegree/BinaryPrimePowerTrace.lean
  - MIPRE/Foundations/LowDegree/BinaryQuotientFactors.lean
  - MIPRE/Foundations/LowDegree/BinaryQuotientFrobenius.lean
  - MIPRE/Foundations/LowDegree/BinaryQuotient.lean
  - MIPRE/Foundations/LowDegree/BinaryRepresentation.lean
  - MIPRE/Foundations/LowDegree/LineRestrict.lean
  - MIPRE/Foundations/LowDegree/NormalBasis.lean
  - MIPRE/Foundations/LowDegree/SchwartzZippel.lean
  - MIPRE/Foundations/LowDegree/SelfDualize.lean
  - MIPRE/Foundations/LowDegree/SelfDual.lean
  - MIPRE/Foundations/LowDegree/UnaryDegreeArithmetic.lean
  - MIPRE/Foundations/LowDegree/ZeroBasis.lean
  - MIPRE/Foundations/MatUnits.lean
  - MIPRE/Foundations/Measurement.lean
  - MIPRE/Foundations/NCPoly/Basic.lean
  - MIPRE/Foundations/NCPoly/Cone.lean
  - MIPRE/Foundations/OpBound.lean
  - MIPRE/Foundations/OpCalculus.lean
  - MIPRE/Foundations/OperatorMatrix.lean
  - MIPRE/Foundations/Pipeline/Margin.lean
  - MIPRE/Foundations/PVM.lean
  - MIPRE/Foundations/SAT/CircuitArithmetization.lean
  - MIPRE/Foundations/SAT/Cnf.lean
  - MIPRE/Foundations/SAT/FiniteCircuitArithmetization.lean
  - MIPRE/Foundations/SAT/QuotientField.lean
  - MIPRE/Foundations/StateModel.lean
  - MIPRE/Foundations/TensorExpand.lean
  - MIPRE/Foundations/TensorFamily.lean
  - MIPRE/Foundations/Tsirelson/Conditional.lean
  - MIPRE/Foundations/Tsirelson/Separation.lean
  - MIPRE/Foundations/ValueApprox/Cayley.lean
  - MIPRE/Foundations/ValueApprox/Norms.lean
  - MIPRE/Foundations/ValueApprox/Projective.lean
  - MIPRE/Foundations/ValueApprox/RawComplete.lean
  - MIPRE/Foundations/ValueModel.lean
  - MIPRE/Foundations/Weyl.lean
  - MIPRE/HaltingGameValue.lean
  - MIPRE/LCS/Basic.lean
  - MIPRE/LCS/MatrixSOS.lean
  - MIPRE/LCS/Observable.lean
  - MIPRE/LCS/Strategy/ObservableStrategy.lean
  - MIPRE/LCS/WinningCondition.lean
  - MIPRE/Tactics.lean
  - MIPRE/TM/CookLevin/Index.lean
  - MIPRE/TM/CookLevin/LayoutProg.lean
  - MIPRE/TM/CookLevin/Local.lean
  - MIPRE/TM/Interp/Instr.lean
- The files below are changed to remove a warning, statements unchanged, and say so on their first line:
  - MIPRE/Foundations/Repeat/DecMain.lean: in the proof of prepProg_wellScoped the alternative
    exact Nat.le.refl is tried before constructor (constructor applied Nat.le.refl where Nat.le.step
    also matched and gave a warning each time).
  - MIPRE/Foundations/SAT/FrobeniusAction.lean: in the proof of
    shoupFrobeniusAction_exists_basis_image the step push_neg at h is replaced by push Not at h
    (push_neg is deprecated and gave a warning).
