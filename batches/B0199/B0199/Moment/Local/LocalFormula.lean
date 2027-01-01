module

public import B0199.Moment.Local.CandidateConstruction

public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic NumberField B0199.Moment
open Finset

variable {D : Datum} {d : LowDatum D} {m : ℕ} {Q : Cube.CubeData D d m}
  {K : Cube.ControlData D d m} {C : Gal(D.L/D.F) → Cube.BoolVal D m}
  {v : B0198.Arithmetic.Place D.F} {Cl : decomposition D.L v → Cube.BoolVal D m}

@[expose] noncomputable def interpolantMixed (d : LowDatum D) (X : Cube.BoolVal D m) :
    PrefixRingP D d.lattice (m - 2) :=
  fun J => Cube.boolResidue D d.lattice X (insert (Cube.posA m) (insert (Cube.posB m) (emb J)))

theorem prefixAct_zero (g : Gal(D.L/D.F)) : Q.prefixAct g 0 = 0 := by
  rw [prefixAct_sqAct, map_zero]

variable (hBC : Algebra.BooleanCoefficients) (hOC : Algebra.OperatorCoefficients)
  (hBR : Algebra.BooleanExpansion)
include hBC hOC hBR

theorem jv_local (hGL : Cube.IsGlobalLift Q K C) (hRH : Cube.ValueHyp Q C K)
    (hCl : Cube.IsNormalisedLocalInterpolant Q v Cl) (g h : decomposition D.L v) :
    Cube.JvValue Q K C v Cl g h =
      -Cube.residueForm D d.lattice
          (K.Z g univ - Cube.boolResidue D d.lattice (Cl g) (univ.erase (Cube.posA m)))
          (Q.prefixAct g (K.Y h) ∅ + (K.u g).val • Q.prefixAct g (K.F h) ∅) -
        Cube.residueForm D d.lattice
          (K.Y g univ - Cube.boolResidue D d.lattice (Cl g) (univ.erase (Cube.posB m)))
          (Q.prefixAct g (K.Z h) ∅ + (K.v' g).val • Q.prefixAct g (K.F h) ∅) -
        Cube.cochainH Q K g h -
        Cube.prefixForm D d.lattice (m - 2) (interpolantMixed d (Cl g))
          (Q.prefixAct g (K.F h)) := by
  have hT := lattice_stable d
  have hlow : ∀ J : Finset (Fin (m - 2)), J.card + 1 < m - 2 →
      (K.mixed g.1 - interpolantMixed d (Cl g)) J = 0 := fun J hJ => by
    rw [Pi.sub_apply, mixed_low hGL hRH hCl g J hJ]
    exact sub_self _
  have hsplit : Cube.prefixForm D d.lattice (m - 2) (K.mixed g.1) (Q.prefixAct g.1 (K.F h.1)) =
      Cube.prefixForm D d.lattice (m - 2) (interpolantMixed d (Cl g))
          (Q.prefixAct g.1 (K.F h.1)) +
        Cube.prefixForm D d.lattice (m - 2) (K.mixed g.1 - interpolantMixed d (Cl g))
          (Q.prefixAct g.1 (K.F h.1)) := by
    rw [← prefixPair_eq hOC, ← prefixPair_eq hOC, ← prefixPair_eq hOC, map_sub,
      LinearMap.sub_apply]
    ring
  have hps := prefix_sum hOC hT (K.mixed g.1 - interpolantMixed d (Cl g))
    (Q.prefixAct g.1 (K.F h.1)) hlow
  have e1 : Cube.boolResidue D d.lattice (Cl g) univ = interpolantMixed d (Cl g) univ := by
    unfold interpolantMixed
    rw [← univ_position]
  have e2 : ∀ i, Cube.boolResidue D d.lattice (Cl g) (univ.erase (Sum.inl i)) =
      interpolantMixed d (Cl g) (univ.erase i) := by
    intro i
    unfold interpolantMixed
    rw [← erase_inl]
  rw [jv_evaluation hBC hOC hBR hGL hRH hCl, coeff_univ, coeff_erase_posA, coeff_erase_posB,
    action_residue_empty, action_residue_A hRH, action_residue_B hRH, e1]
  simp only [coeff_erase_inl, action_residue_inl, e2]
  unfold Hval
  rw [hsplit, hps, show Cube.c₁ D = 1 from rfl, one_mul]
  simp only [Pi.sub_apply]
  ring

theorem jv_gamma (hGL : Cube.IsGlobalLift Q K C) (hRH : Cube.ValueHyp Q C K)
    (hCl : Cube.IsNormalisedLocalInterpolant Q v Cl)
    (hcol : ∀ g ∈ decomposition D.L v, K.ZA g = 0 ∧ K.ZB g = 0) (g h : decomposition D.L v) :
    Cube.JvValue Q K C v Cl g h =
      -Cube.prefixForm D d.lattice (m - 2) (interpolantMixed d (Cl g))
        (Q.prefixAct g (K.F h)) := by
  have hT := lattice_stable d
  obtain ⟨hαg, hug, hYg⟩ := zA_zero (hcol g.1 g.2).1
  obtain ⟨-, hvg, hZg⟩ := zB_zero (hcol g.1 g.2).2
  obtain ⟨-, -, hYh⟩ := zA_zero (hcol h.1 h.2).1
  obtain ⟨-, hvh, hZh⟩ := zB_zero (hcol h.1 h.2).2
  have hH : Cube.cochainH Q K g h = 0 := by
    unfold Cube.cochainH Cube.cochainValue
    rw [hZg, hαg, hYg, hug, hvg, hvh, hYh, prefixAct_sqAct, map_zero]
    simp only [← prefixPair_eq hOC, map_zero, LinearMap.zero_apply]
    ring
  rw [jv_local hBC hOC hBR hGL hRH hCl, hH, hYh, hZh, hug, hvg, prefixAct_zero]
  simp only [Pi.zero_apply, ZMod.val_zero, zero_smul, add_zero, rf_zero_right hOC hT]
  ring

end B0199.Moment.Local
