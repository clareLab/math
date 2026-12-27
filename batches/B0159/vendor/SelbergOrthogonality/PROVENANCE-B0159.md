# Provenance of the files added for B0159

PROVENANCE.md describes the files of this package as shipped with the published batch B0095; those
files are unchanged. The files listed below are added from the same source: repository
https://github.com/FireflySentinel/selberg-class-counterexamples, revision
0a819232e84c0cb302ac8f26cf301112ae8d0836 (2026-12-22), directory lean, Apache License 2.0
(LICENSE). They are the import closure of SelbergOrthogonality.TwistPrimitive.MovingMain,
SelbergOrthogonality.Artin.MovingAvoid, Artin.MovingLocal, Artin.MovingTwo, Artin.MovingFields,
Artin.MovingCont, Artin.MovingPhase, Artin.MovingBounds and Artin.MovingBridge that is not
already shipped. They are copied unchanged except the files whose first line says otherwise:

- SelbergOrthogonality/TwistPrimitive/MovingBasic.lean: the structure Explicit.Moving has the
  pole order mF of F as a field (it was the literal 0) in the fields cont, ord_mov, ord_fix.
- SelbergOrthogonality/TwistPrimitive/FactorData.lean, Data.lean, MovingMain.lean: the statements
  and proofs that use the continuation of F carry this pole order (prod_relation gains the factor
  (s - 1) ^ mF on the right; order_add, label_add, zero_of_factor, zero_mem_poleSet, data_mem,
  win, split and the lemmas on the order of F at moving and fixed points follow).
- SelbergOrthogonality/Artin/MovingAvoid.lean: cont_unique, ae_ne, ae_ne_at for continuations
  with any pole order.
- SelbergOrthogonality/Artin/Coeff.lean: ported to Lean v4.36.0 and Mathlib fc4f59e5, statements
  unchanged.

Added files:
- SelbergDefinitions/Artin/ArtinGamma.lean
- SelbergDefinitions/Artin/Conductor.lean
- SelbergDefinitions/Artin/Eisenstein.lean
- SelbergDefinitions/Artin/MovingCont.lean
- SelbergDefinitions/Artin/MovingFix.lean
- SelbergDefinitions/Artin/MovingPhase.lean
- SelbergDefinitions/Artin/Psi.lean
- SelbergDefinitions/Reflection/CharsP.lean
- SelbergDefinitions/TwistPrimitive/Laplace.lean
- SelbergDefinitions/TwistPrimitive/MovingBasic.lean
- SelbergOrthogonality/Artin/Arith.lean
- SelbergOrthogonality/Artin/ArtinGamma.lean
- SelbergOrthogonality/Artin/Coeff.lean
- SelbergOrthogonality/Artin/Conductor.lean
- SelbergOrthogonality/Artin/Eisenstein.lean
- SelbergOrthogonality/Artin/GammaAsym.lean
- SelbergOrthogonality/Artin/MovingAvoid.lean
- SelbergOrthogonality/Artin/MovingBounds.lean
- SelbergOrthogonality/Artin/MovingBridge.lean
- SelbergOrthogonality/Artin/MovingCont.lean
- SelbergOrthogonality/Artin/MovingFields.lean
- SelbergOrthogonality/Artin/MovingFix.lean
- SelbergOrthogonality/Artin/MovingLocal.lean
- SelbergOrthogonality/Artin/MovingPhase.lean
- SelbergOrthogonality/Artin/MovingProfile.lean
- SelbergOrthogonality/Artin/MovingTwo.lean
- SelbergOrthogonality/Artin/Psi.lean
- SelbergOrthogonality/Artin/Split.lean
- SelbergOrthogonality/Artin/Witness.lean
- SelbergOrthogonality/Reflection/CharsP.lean
- SelbergOrthogonality/TwistPrimitive/Average.lean
- SelbergOrthogonality/TwistPrimitive/Contour.lean
- SelbergOrthogonality/TwistPrimitive/Core.lean
- SelbergOrthogonality/TwistPrimitive/Data.lean
- SelbergOrthogonality/TwistPrimitive/DegreeCmp.lean
- SelbergOrthogonality/TwistPrimitive/Euler.lean
- SelbergOrthogonality/TwistPrimitive/ExplicitFormula.lean
- SelbergOrthogonality/TwistPrimitive/ExplicitZeros.lean
- SelbergOrthogonality/TwistPrimitive/FactorData.lean
- SelbergOrthogonality/TwistPrimitive/FineLip.lean
- SelbergOrthogonality/TwistPrimitive/FixResp.lean
- SelbergOrthogonality/TwistPrimitive/Growth.lean
- SelbergOrthogonality/TwistPrimitive/HadamardLog.lean
- SelbergOrthogonality/TwistPrimitive/Laplace.lean
- SelbergOrthogonality/TwistPrimitive/Moment.lean
- SelbergOrthogonality/TwistPrimitive/MovingAsym.lean
- SelbergOrthogonality/TwistPrimitive/MovingBasic.lean
- SelbergOrthogonality/TwistPrimitive/MovingCore.lean
- SelbergOrthogonality/TwistPrimitive/MovingMain.lean
- SelbergOrthogonality/TwistPrimitive/MovingMeasure.lean
- SelbergOrthogonality/TwistPrimitive/PeakSum.lean
- SelbergOrthogonality/TwistPrimitive/Phase.lean
- SelbergOrthogonality/TwistPrimitive/Slice.lean
- SelbergOrthogonality/TwistPrimitive/SliceVolume.lean
- SelbergOrthogonality/TwistPrimitive/TestFamily.lean
- SelbergOrthogonality/TwistPrimitive/Window.lean
- SelbergOrthogonality/TwistPrimitive/WindowTest.lean
- SelbergOrthogonality/TwistPrimitive/Witness.lean
- SelbergOrthogonality/ZeroCount/RvMComp.lean
- SelbergOrthogonality/ZeroCount/RvMConj.lean
- SelbergOrthogonality/ZeroCount/RvMCount.lean
- SelbergOrthogonality/ZeroCount/RvMXi.lean
