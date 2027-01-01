module

public import B0199.Moment.Local.LocalCocycle

public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic NumberField B0199.Moment
open Finset

variable {D : Datum} {d : LowDatum D} {m : ℕ} {Q : Cube.CubeData D d m}
  {K : Cube.ControlData D d m} {C : Gal(D.L/D.F) → Cube.BoolVal D m}
  {v : B0198.Arithmetic.Place D.F} {Cl : decomposition D.L v → Cube.BoolVal D m}

variable (hBC : Algebra.BooleanCoefficients) (hOC : Algebra.OperatorCoefficients)
  (hBR : Algebra.BooleanExpansion)
include hBC hOC hBR

theorem jv_evaluation (hGL : Cube.IsGlobalLift Q K C) (hRH : Cube.ValueHyp Q C K)
    (hCl : Cube.IsNormalisedLocalInterpolant Q v Cl) (g h : decomposition D.L v) :
    Cube.JvValue Q K C v Cl g h =
      Cube.residueForm D d.lattice
          (K.coeff g univ - Cube.boolResidue D d.lattice (Cl g) univ)
          (sqActRes d.lattice g (fun s => Q.η s g) (K.coeff h) ∅) -
        Cube.residueForm D d.lattice
          (K.coeff g (univ.erase (Cube.posA m)) -
            Cube.boolResidue D d.lattice (Cl g) (univ.erase (Cube.posA m)))
          (sqActRes d.lattice g (fun s => Q.η s g) (K.coeff h) {Cube.posA m}) -
        Cube.residueForm D d.lattice
          (K.coeff g (univ.erase (Cube.posB m)) -
            Cube.boolResidue D d.lattice (Cl g) (univ.erase (Cube.posB m)))
          (sqActRes d.lattice g (fun s => Q.η s g) (K.coeff h) {Cube.posB m}) -
        ∑ i, Cube.residueForm D d.lattice
          (K.coeff g (univ.erase (Sum.inl i)) -
            Cube.boolResidue D d.lattice (Cl g) (univ.erase (Sum.inl i)))
          (sqActRes d.lattice g (fun s => Q.η s g) (K.coeff h) {Sum.inl i}) -
        Hval Q K g h := by
  have hT := lattice_stable d
  have hm := Q.three_le
  obtain ⟨hAm, hAn, hAr⟩ := cubeAction_spec hBC hT Q g (C h) (global_mem hGL h)
    (global_normalised hGL h)
  have hXn := normalised_sub (global_normalised hGL g) (hCl.2.1 g)
  have hXh : Algebra.HighB D.Z (Cube.latSub D d.lattice) m (fun ε => C g ε - Cl g ε) :=
    fun ε => lamPowSet_iff.mpr (difference_high hGL hCl g ε)
  have hR : Cube.boolResidue D d.lattice (fun ε => C g ε - Cl g ε) =
      fun J => K.coeff g J - Cube.boolResidue D d.lattice (Cl g) J := by
    funext J
    rw [boolResidue_sub (global_normalised hGL g) (hCl.2.1 g), hRH.1]
  have hR' : Cube.boolResidue D d.lattice (Q.cubeAction g (C h)) =
      fun J => sqActRes d.lattice g (fun s => Q.η s g) (K.coeff h) J := by
    funext J
    rw [hAr]
    congr 1
    funext J'
    exact hRH.1 h J'
  change Cube.torsionValue D.p (Algebra.topPairing (Cube.scaledForm D d.lattice) D.Z m
    (fun ε => C g ε - Cl g ε) (Q.cubeAction g (C h))) - Hval Q K g h = _
  rw [topPairing_evaluation hOC hBR hT hm _ _ (mem_of_normalised hXn) hAm hXn hXh hAn,
    evaluation_sum hOC hT hm, hR, hR']

omit hBC hOC hBR in
theorem action_residue_emb (g h : Gal(D.L/D.F))
    (J : Finset (Fin (m - 2))) :
    sqActRes d.lattice g (fun s => Q.η s g) (K.coeff h) (emb J) = Q.prefixAct g (K.F h) J := by
  rw [sqActRes_emb, (coeff_funs (K := K) h).2.2.2]
  rfl

omit hBC hOC hBR in
theorem action_residue_A (hRH : Cube.ValueHyp Q C K) (g h : Gal(D.L/D.F)) :
    sqActRes d.lattice g (fun s => Q.η s g) (K.coeff h) {Cube.posA m} =
      Q.prefixAct g (K.Y h) ∅ + (K.u g).val • Q.prefixAct g (K.F h) ∅ := by
  rw [singleton_posA, sqActRes_insertA, (coeff_funs (K := K) h).2.1,
    (coeff_funs (K := K) h).2.2.2, ← (hRH.2.2.2 g).1]
  rfl

omit hBC hOC hBR in
theorem action_residue_B (hRH : Cube.ValueHyp Q C K) (g h : Gal(D.L/D.F)) :
    sqActRes d.lattice g (fun s => Q.η s g) (K.coeff h) {Cube.posB m} =
      Q.prefixAct g (K.Z h) ∅ + (K.v' g).val • Q.prefixAct g (K.F h) ∅ := by
  rw [singleton_posB, sqActRes_insertB, (coeff_funs (K := K) h).2.2.1,
    (coeff_funs (K := K) h).2.2.2, ← (hRH.2.2.2 g).2]
  rfl

end B0199.Moment.Local
