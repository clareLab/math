module

public import B0199.Moment.Local.AlphaPlaces

public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic NumberField B0199.Moment
open Finset

variable {D : Datum} {d : LowDatum D} {m : ℕ} {Q : Cube.CubeData D d m}
  {K : Cube.ControlData D d m} {C : Gal(D.L/D.F) → Cube.BoolVal D m}
  {v : B0198.Arithmetic.Place D.F} {Cl : decomposition D.L v → Cube.BoolVal D m}

theorem zA_zero {g : Gal(D.L/D.F)} (h : K.ZA g = 0) : K.α g = 0 ∧ K.u g = 0 ∧ K.Y g = 0 := by
  simp only [Cube.ControlData.ZA, Prod.mk_eq_zero, neg_eq_zero] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h3, ?_⟩
  rw [h3, ZMod.val_zero, zero_smul, sub_zero] at h2
  exact h2

theorem zB_zero {g : Gal(D.L/D.F)} (h : K.ZB g = 0) : K.α' g = 0 ∧ K.v' g = 0 ∧ K.Z g = 0 := by
  simp only [Cube.ControlData.ZB, Prod.mk_eq_zero, neg_eq_zero] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h3, ?_⟩
  rw [h3, ZMod.val_zero, zero_smul, sub_zero] at h2
  exact h2

theorem rootPow_zero : Cube.rootPow D 0 = 0 := by
  unfold Cube.rootPow
  split_ifs
  · change Additive.ofMul (⟨zetaL D ^ (0 : ZMod D.p).val, _⟩ : rootsOfUnity D.p D.L) =
      Additive.ofMul 1
    congr 1
    exact Subtype.ext (by simp)
  · rfl

theorem jvUnits_eq_zero (h0 : ∀ g h, Cube.JvValue Q K C v Cl g h = 0) :
    Cube.JvUnits Q K C v Cl = 0 := by
  funext g h
  unfold Cube.JvUnits Cube.Jv
  rw [h0, rootPow_zero]
  rfl

theorem coeff_univ (g : Gal(D.L/D.F)) :
    K.coeff g univ = K.mixed g univ := by
  rw [univ_position]
  exact coeff_insertAB K g univ

theorem coeff_erase_inl (g : Gal(D.L/D.F)) (i : Fin (m - 2)) :
    K.coeff g (univ.erase (Sum.inl i)) = K.mixed g (univ.erase i) := by
  rw [erase_inl]
  exact coeff_insertAB K g _

theorem coeff_erase_posA (g : Gal(D.L/D.F)) :
    K.coeff g (univ.erase (Cube.posA m)) = K.Z g univ := by
  rw [erase_posA]
  exact coeff_insertB K g univ

theorem coeff_erase_posB (g : Gal(D.L/D.F)) :
    K.coeff g (univ.erase (Cube.posB m)) = K.Y g univ := by
  rw [erase_posB]
  exact coeff_insertA K g univ

theorem action_residue_empty (g h : Gal(D.L/D.F)) :
    sqActRes d.lattice g (fun s => Q.η s g) (K.coeff h) ∅ = Q.prefixAct g (K.F h) ∅ := by
  rw [empty_position]
  exact action_residue_emb g h ∅

theorem action_residue_inl (g h : Gal(D.L/D.F)) (i : Fin (m - 2)) :
    sqActRes d.lattice g (fun s => Q.η s g) (K.coeff h) {Sum.inl i} =
      Q.prefixAct g (K.F h) {i} := by
  rw [singleton_inl]
  exact action_residue_emb g h {i}

theorem mixed_low (hGL : Cube.IsGlobalLift Q K C) (hRH : Cube.ValueHyp Q C K)
    (hCl : Cube.IsNormalisedLocalInterpolant Q v Cl) (g : decomposition D.L v)
    (J : Finset (Fin (m - 2))) (hJ : J.card + 1 < m - 2) :
    K.mixed g J = Cube.boolResidue D d.lattice (Cl g)
      (insert (Cube.posA m) (insert (Cube.posB m) (emb J))) := by
  have hXh : Algebra.HighB D.Z (Cube.latSub D d.lattice) m (fun ε => C g ε - Cl g ε) :=
    fun ε => lamPowSet_iff.mpr (difference_high hGL hCl g ε)
  have h0 := boolResidue_of_high hXh (J := insert (Cube.posA m) (insert (Cube.posB m) (emb J)))
    (by rw [card_insertAB]; omega)
  rw [boolResidue_sub (global_normalised hGL g) (hCl.2.1 g), hRH.1, coeff_insertAB,
    sub_eq_zero] at h0
  exact h0

theorem position_nonempty_erase (hm : 3 ≤ m) (s : Cube.Position m) :
    (univ.erase s).Nonempty := by
  have h : 1 < (univ : Finset (Cube.Position m)).card := by
    rw [card_univ, card_position hm]
    omega
  obtain ⟨a, -, b, -, hab⟩ := one_lt_card.mp h
  by_cases has : a = s
  · exact ⟨b, mem_erase.mpr ⟨fun hb => hab (has.trans hb.symm), mem_univ b⟩⟩
  · exact ⟨a, mem_erase.mpr ⟨has, mem_univ a⟩⟩

variable (hBC : Algebra.BooleanCoefficients) (hOC : Algebra.OperatorCoefficients)
  (hBR : Algebra.BooleanExpansion)
include hBC hOC hBR

theorem alpha_jv_zero (hGL : Cube.IsGlobalLift Q K C) (hRH : Cube.ValueHyp Q C K)
    (hCl : Cube.IsNormalisedLocalInterpolant Q v Cl)
    (hres : ∀ g J, J.Nonempty → Cube.boolResidue D d.lattice (Cl g) J = 0)
    (hcol : ∀ g ∈ decomposition D.L v, K.ZA g = 0 ∧ K.ZB g = 0) (g h : decomposition D.L v) :
    Cube.JvValue Q K C v Cl g h = 0 := by
  have hT := lattice_stable d
  have hm := Q.three_le
  obtain ⟨hαg, hug, hYg⟩ := zA_zero (hcol g.1 g.2).1
  obtain ⟨-, hvg, hZg⟩ := zB_zero (hcol g.1 g.2).2
  obtain ⟨-, -, hYh⟩ := zA_zero (hcol h.1 h.2).1
  obtain ⟨-, hvh, -⟩ := zB_zero (hcol h.1 h.2).2
  have hne : (univ : Finset (Cube.Position m)).Nonempty := ⟨Cube.posA m, mem_univ _⟩
  rw [jv_evaluation hBC hOC hBR hGL hRH hCl, hres g _ hne, hres g _ (position_nonempty_erase hm _),
    hres g _ (position_nonempty_erase hm _), coeff_univ, coeff_erase_posA,
    coeff_erase_posB, hZg, hYg, action_residue_empty]
  simp only [hres g _ (position_nonempty_erase hm _), coeff_erase_inl, action_residue_inl,
    sub_zero, Pi.zero_apply, rf_zero_left hOC hT]
  have hlow : ∀ J : Finset (Fin (m - 2)), J.card + 1 < m - 2 → K.mixed g J = 0 := fun J hJ => by
    rw [mixed_low hGL hRH hCl g J hJ]
    exact hres g _ ⟨Cube.posA m, mem_insert_self _ _⟩
  have hH : Cube.cochainH Q K g h = 0 := by
    unfold Cube.cochainH Cube.cochainValue
    rw [hZg, hαg, hYg, hug, hvg, hvh, hYh, prefixAct_sqAct, map_zero]
    simp only [← prefixPair_eq hOC, map_zero, LinearMap.zero_apply]
    ring
  unfold Hval
  rw [hH, zero_add, prefix_sum hOC hT _ _ hlow, show Cube.c₁ D = 1 from rfl, one_mul]
  ring

end B0199.Moment.Local
