module

public import B0163.Subspace.AlmostInvariant
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

namespace B0163

open Module

variable {k U : Type*} [Field k] [AddCommGroup U] [Module k U] [FiniteDimensional k U]

theorem exists_greatest_minimizer (Φ : Submodule k U → ℝ) (hfin : (Set.range Φ).Finite)
    (hsub : ∀ Y Z, Φ (Y ⊔ Z) + Φ (Y ⊓ Z) ≤ Φ Y + Φ Z) :
    ∃ L, (∀ Y, Φ L ≤ Φ Y) ∧ ∀ Y, (∀ Z, Φ Y ≤ Φ Z) → Y ≤ L := by
  classical
  obtain ⟨_, ⟨Y0, rfl⟩, hY0⟩ := Set.exists_min_image (Set.range Φ) id hfin ⟨Φ ⊥, ⊥, rfl⟩
  have hmin : ∀ Y, Φ Y0 ≤ Φ Y := fun Y => hY0 _ ⟨Y, rfl⟩
  let P : ℕ → Prop := fun d => ∃ Y, (∀ Z, Φ Y ≤ Φ Z) ∧ finrank k Y = d
  have hP : P (finrank k Y0) := ⟨Y0, hmin, rfl⟩
  obtain ⟨L, hL, hLd⟩ := Nat.findGreatest_spec (Submodule.finrank_le Y0) hP
  refine ⟨L, hL, fun Y hY => ?_⟩
  have hsup : ∀ Z, Φ (L ⊔ Y) ≤ Φ Z := fun Z => by
    have h1 := hsub L Y
    have h2 := hL (L ⊓ Y)
    have h3 := hY Z
    linarith
  have h4 : finrank k ↥(L ⊔ Y) ≤ finrank k L := by
    rw [hLd]
    exact Nat.le_findGreatest (Submodule.finrank_le _) ⟨L ⊔ Y, hsup, rfl⟩
  have h5 : L ⊔ Y = L :=
    (Submodule.eq_of_le_of_finrank_eq le_sup_left
      (le_antisymm (Submodule.finrank_mono le_sup_left) h4)).symm
  rw [← h5]
  exact le_sup_right

omit [FiniteDimensional k U] in
theorem le_of_minimizer_of_minimizer (Φ₁ Φ₂ : Submodule k U → ℝ)
    (hsub : ∀ Y Z, Φ₂ (Y ⊔ Z) + Φ₂ (Y ⊓ Z) ≤ Φ₂ Y + Φ₂ Z)
    (hinc : ∀ Y Z, Y < Z → Φ₁ Z - Φ₁ Y < Φ₂ Z - Φ₂ Y) {X₁ X₂ : Submodule k U}
    (h₁ : ∀ Y, Φ₁ X₁ ≤ Φ₁ Y) (h₂ : ∀ Y, Φ₂ X₂ ≤ Φ₂ Y) : X₂ ≤ X₁ := by
  by_contra h
  have hlt : X₁ < X₁ ⊔ X₂ :=
    lt_of_le_of_ne le_sup_left fun he => h (le_sup_right.trans he.symm.le)
  have h3 := hinc _ _ hlt
  have h4 := hsub X₁ X₂
  have h5 := h₂ (X₁ ⊓ X₂)
  have h6 := h₁ (X₁ ⊔ X₂)
  linarith

theorem finrank_inf_add_finrank_inf_le_add (X A B : Submodule k U) :
    finrank k ↥(X ⊓ A) + finrank k ↥(A ⊓ B) ≤ finrank k ↥(X ⊓ B) + finrank k A := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (X ⊓ A) (A ⊓ B)
  have h2 : finrank k ↥((X ⊓ A) ⊔ (A ⊓ B)) ≤ finrank k A :=
    Submodule.finrank_mono (sup_le inf_le_right inf_le_left)
  have h3 : finrank k ↥((X ⊓ A) ⊓ (A ⊓ B)) ≤ finrank k ↥(X ⊓ B) :=
    Submodule.finrank_mono (le_inf (inf_le_left.trans inf_le_left)
      (inf_le_right.trans inf_le_right))
  omega

theorem finrank_inf_sub_le_of_le {Y Z : Submodule k U} (hYZ : Y ≤ Z) (X : Submodule k U) :
    finrank k ↥(Z ⊓ X) + finrank k Y ≤ finrank k ↥(Y ⊓ X) + finrank k Z := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Z ⊓ X) Y
  have h2 : finrank k ↥((Z ⊓ X) ⊔ Y) ≤ finrank k Z :=
    Submodule.finrank_mono (sup_le inf_le_left hYZ)
  have h3 : (Z ⊓ X) ⊓ Y = Y ⊓ X := by
    rw [inf_comm, ← inf_assoc, inf_eq_left.2 hYZ]
  rw [h3] at h1
  omega

theorem sum_sub_sum_le_card_sdiff_mul {G : Type*} [DecidableEq G] (A B : Finset G) (h : G → ℝ)
    (Δ : ℝ) (h0 : ∀ u, 0 ≤ h u) (h1 : ∀ u, h u ≤ Δ) :
    ∑ u ∈ A, h u - ∑ u ∈ B, h u ≤ (A \ B).card * Δ := by
  have e1 : ∑ u ∈ A, h u ≤ ∑ u ∈ (A \ B) ∪ B, h u :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => by
      by_cases huB : u ∈ B
      · exact Finset.mem_union_right _ huB
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hu, huB⟩)) fun u _ _ => h0 u
  rw [Finset.sum_union Finset.sdiff_disjoint] at e1
  have e2 : ∑ u ∈ A \ B, h u ≤ (A \ B).card * Δ := by
    have := Finset.sum_le_card_nsmul (A \ B) h Δ fun u _ => h1 u
    rwa [nsmul_eq_mul] at this
  linarith

variable {G : Type*} [Group G] (act : G → Submodule k U → Submodule k U)

noncomputable def finsetIntersectionAverage (W : Submodule k U) (Q : Finset G)
    (Y : Submodule k U) : ℝ :=
  (∑ u ∈ Q, (finrank k ↥(Y ⊓ act u W) : ℝ)) / Q.card

noncomputable def levelObjective (W : Submodule k U) (Q : Finset G) (t : ℝ)
    (Y : Submodule k U) : ℝ :=
  t * finrank k Y - finsetIntersectionAverage act W Q Y

variable {act}

omit [Group G] in
theorem levelObjective_sup_add_inf (W : Submodule k U) (Q : Finset G) (t : ℝ)
    (Y Z : Submodule k U) :
    levelObjective act W Q t (Y ⊔ Z) + levelObjective act W Q t (Y ⊓ Z) ≤
      levelObjective act W Q t Y + levelObjective act W Q t Z := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq Y Z
  have h2 : ∑ u ∈ Q, (finrank k ↥(Y ⊓ act u W) : ℝ) + ∑ u ∈ Q, (finrank k ↥(Z ⊓ act u W) : ℝ) ≤
      ∑ u ∈ Q, (finrank k ↥((Y ⊔ Z) ⊓ act u W) : ℝ) +
        ∑ u ∈ Q, (finrank k ↥(Y ⊓ Z ⊓ act u W) : ℝ) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun u _ => by
      exact_mod_cast finrank_inf_add_finrank_inf_le Y Z (act u W)
  have h3 := div_le_div_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) Q.card)
  rw [add_div, add_div] at h3
  have h4 : t * (finrank k ↥(Y ⊔ Z) : ℝ) + t * finrank k ↥(Y ⊓ Z) =
      t * finrank k Y + t * finrank k Z := by
    rw [← mul_add, ← mul_add]
    exact_mod_cast congrArg (fun x : ℕ => t * x) h1
  unfold levelObjective finsetIntersectionAverage
  linarith

omit [Group G] in
theorem finite_range_levelObjective (W : Submodule k U) (Q : Finset G) (t : ℝ) :
    (Set.range (levelObjective act W Q t)).Finite := by
  classical
  set n := finrank k U
  refine (((Finset.range (n + 1)) ×ˢ (Finset.range (Q.card * n + 1))).image
    (fun p : ℕ × ℕ => t * p.1 - (p.2 : ℝ) / Q.card)).finite_toSet.subset ?_
  rintro _ ⟨Y, rfl⟩
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product,
    Finset.mem_range, Prod.exists]
  refine ⟨finrank k Y, ∑ u ∈ Q, finrank k ↥(Y ⊓ act u W), ⟨Nat.lt_succ_of_le
    (Submodule.finrank_le Y), Nat.lt_succ_of_le ?_⟩, ?_⟩
  · have := Finset.sum_le_card_nsmul Q (fun u => finrank k ↥(Y ⊓ act u W)) n
      fun u _ => Submodule.finrank_le _
    simpa using this
  · simp [levelObjective, finsetIntersectionAverage]

namespace IsSubspaceAction

variable (ha : IsSubspaceAction act)
include ha

omit [FiniteDimensional k U] in
theorem act_inv_act' (g : G) (Y : Submodule k U) : act g⁻¹ (act g Y) = Y := by
  rw [ha.mul, inv_mul_cancel, ha.one]

theorem abs_finsetIntersectionAverage_sub_le (W : Submodule k U) {Q : Finset G}
    (hQ : Q.Nonempty) (ρ : ℕ) (hρ : ∀ u ∈ Q, finrank k W ≤ finrank k ↥(W ⊓ act u W) + ρ)
    (Y : Submodule k U) :
    finsetIntersectionAverage act W Q Y ≤ finrank k ↥(Y ⊓ W) + ρ ∧
      (finrank k ↥(Y ⊓ W) : ℝ) - ρ ≤ finsetIntersectionAverage act W Q Y := by
  have hQc : (0 : ℝ) < Q.card := by exact_mod_cast hQ.card_pos
  have hterm : ∀ u ∈ Q, (finrank k ↥(Y ⊓ act u W) : ℝ) ≤ finrank k ↥(Y ⊓ W) + ρ ∧
      (finrank k ↥(Y ⊓ W) : ℝ) ≤ finrank k ↥(Y ⊓ act u W) + ρ := fun u hu => by
    have h1 := finrank_inf_add_finrank_inf_le_add Y (act u W) W
    have h2 := finrank_inf_add_finrank_inf_le_add Y W (act u W)
    have h3 := hρ u hu
    rw [inf_comm (act u W) W, ha.finrank_eq] at h1
    constructor
    · exact_mod_cast (by omega : finrank k ↥(Y ⊓ act u W) ≤ finrank k ↥(Y ⊓ W) + ρ)
    · exact_mod_cast (by omega : finrank k ↥(Y ⊓ W) ≤ finrank k ↥(Y ⊓ act u W) + ρ)
  unfold finsetIntersectionAverage
  constructor
  · rw [div_le_iff₀ hQc]
    have := Finset.sum_le_card_nsmul Q (fun u => (finrank k ↥(Y ⊓ act u W) : ℝ))
      ((finrank k ↥(Y ⊓ W) : ℝ) + ρ) fun u hu => (hterm u hu).1
    rw [nsmul_eq_mul] at this
    linarith
  · rw [le_div_iff₀ hQc]
    have := Finset.card_nsmul_le_sum Q (fun u => (finrank k ↥(Y ⊓ act u W) : ℝ))
      ((finrank k ↥(Y ⊓ W) : ℝ) - ρ) fun u hu => by linarith [(hterm u hu).2]
    rw [nsmul_eq_mul] at this
    linarith

theorem distance_le_of_minimizer (W : Submodule k U) {Q : Finset G} (hQ : Q.Nonempty) (ρ : ℕ)
    (hρ : ∀ u ∈ Q, finrank k W ≤ finrank k ↥(W ⊓ act u W) + ρ) {t c : ℝ} (_hc : 0 ≤ c)
    (hct : c ≤ t) (htc : t ≤ 1 - c) {L : Submodule k U}
    (hL : ∀ Y, levelObjective act W Q t L ≤ levelObjective act W Q t Y) :
    c * ((finrank k W : ℝ) + finrank k L - 2 * finrank k ↥(W ⊓ L)) ≤ 2 * ρ := by
  have h1 := hL W
  have h2 := (ha.abs_finsetIntersectionAverage_sub_le W hQ ρ hρ L).1
  have h3 := (ha.abs_finsetIntersectionAverage_sub_le W hQ ρ hρ W).2
  rw [inf_idem] at h3
  unfold levelObjective at h1
  rw [inf_comm] at h2
  have hc1 : (finrank k ↥(W ⊓ L) : ℝ) ≤ finrank k W := by
    exact_mod_cast Submodule.finrank_mono inf_le_left
  have hc2 : (finrank k ↥(W ⊓ L) : ℝ) ≤ finrank k L := by
    exact_mod_cast Submodule.finrank_mono inf_le_right
  have p1 := mul_nonneg (show (0 : ℝ) ≤ 1 - t - c by linarith)
    (show (0 : ℝ) ≤ (finrank k W : ℝ) - finrank k ↥(W ⊓ L) by linarith)
  have p2 := mul_nonneg (show (0 : ℝ) ≤ t - c by linarith)
    (show (0 : ℝ) ≤ (finrank k L : ℝ) - finrank k ↥(W ⊓ L) by linarith)
  linarith

omit [FiniteDimensional k U] in
theorem finsetIntersectionAverage_act_inv (W : Submodule k U) (Q : Finset G) (v : G)
    (Y : Submodule k U) [DecidableEq G] :
    finsetIntersectionAverage act W Q (act v⁻¹ Y) =
      (∑ u ∈ Q.image (v * ·), (finrank k ↥(Y ⊓ act u W) : ℝ)) / Q.card := by
  unfold finsetIntersectionAverage
  rw [Finset.sum_image fun x _ y _ hxy => mul_left_cancel hxy]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [ha.finrank_inf_act_mul]

theorem abs_increment_sub_le (W : Submodule k U) {Q : Finset G} (hQ : Q.Nonempty) [DecidableEq G]
    {v : G} {δ' : ℝ} (hv : ((Q.image (v * ·)) \ Q).card ≤ δ' * Q.card) {Y Z : Submodule k U}
    (hYZ : Y ≤ Z) :
    |(finsetIntersectionAverage act W Q (act v⁻¹ Z) -
        finsetIntersectionAverage act W Q (act v⁻¹ Y)) -
      (finsetIntersectionAverage act W Q Z - finsetIntersectionAverage act W Q Y)| ≤
      δ' * ((finrank k Z : ℝ) - finrank k Y) := by
  have hQc : (0 : ℝ) < Q.card := by exact_mod_cast hQ.card_pos
  set Δ : ℝ := (finrank k Z : ℝ) - finrank k Y with hΔ
  set h : G → ℝ := fun u => (finrank k ↥(Z ⊓ act u W) : ℝ) - finrank k ↥(Y ⊓ act u W) with hh
  have h0 : ∀ u, 0 ≤ h u := fun u => by
    have : finrank k ↥(Y ⊓ act u W) ≤ finrank k ↥(Z ⊓ act u W) :=
      Submodule.finrank_mono (inf_le_inf_right _ hYZ)
    simp only [hh]
    have : (finrank k ↥(Y ⊓ act u W) : ℝ) ≤ finrank k ↥(Z ⊓ act u W) := by exact_mod_cast this
    linarith
  have h1 : ∀ u, h u ≤ Δ := fun u => by
    have := finrank_inf_sub_le_of_le hYZ (act u W)
    have : (finrank k ↥(Z ⊓ act u W) : ℝ) + finrank k Y ≤ finrank k ↥(Y ⊓ act u W) + finrank k Z :=
      by exact_mod_cast this
    simp only [hh, hΔ]
    linarith
  have hΔ0 : 0 ≤ Δ := (h0 v).trans (h1 v)
  obtain ⟨A, hA⟩ : ∃ A, A = Q.image (v * ·) := ⟨_, rfl⟩
  rw [← hA] at hv
  have hcardA : A.card = Q.card := by
    rw [hA]
    exact Finset.card_image_of_injective _ (mul_right_injective v)
  have hcard : (Q \ A).card = (A \ Q).card := by
    have e1 := Finset.card_sdiff_add_card_inter A Q
    have e2 := Finset.card_sdiff_add_card_inter Q A
    rw [Finset.inter_comm] at e2
    omega
  have e : (finsetIntersectionAverage act W Q (act v⁻¹ Z) -
        finsetIntersectionAverage act W Q (act v⁻¹ Y)) -
      (finsetIntersectionAverage act W Q Z - finsetIntersectionAverage act W Q Y) =
      (∑ u ∈ A, h u - ∑ u ∈ Q, h u) / Q.card := by
    rw [ha.finsetIntersectionAverage_act_inv, ha.finsetIntersectionAverage_act_inv, ← hA]
    unfold finsetIntersectionAverage
    simp only [hh, Finset.sum_sub_distrib]
    ring
  rw [e, abs_div, abs_of_pos hQc, div_le_iff₀ hQc, abs_le]
  have s1 := sum_sub_sum_le_card_sdiff_mul A Q h Δ h0 h1
  have s2 := sum_sub_sum_le_card_sdiff_mul Q A h Δ h0 h1
  rw [hcard] at s2
  have s3 := mul_le_mul_of_nonneg_right hv hΔ0
  constructor <;> linarith

theorem exists_nested_triple (W : Submodule k U) {Q : Finset G} (hQ : Q.Nonempty) (ρ : ℕ)
    (hρ : ∀ u ∈ Q, finrank k W ≤ finrank k ↥(W ⊓ act u W) + ρ) [DecidableEq G] (P : Finset G)
    {δ' : ℝ} (hδ0 : 0 < δ') (hδ1 : δ' ≤ 1 / 16)
    (hP : ∀ v ∈ P, ((Q.image (v * ·)) \ Q).card ≤ δ' * Q.card) :
    ∃ Lm L Lp : Submodule k U, Lm ≤ L ∧ L ≤ Lp ∧ (∀ v ∈ P, Lm ≤ act v L ∧ act v L ≤ Lp) ∧
      3 * ((finrank k W : ℝ) + finrank k L - 2 * finrank k ↥(W ⊓ L)) ≤ 16 * ρ ∧
      (finrank k Lp : ℝ) - finrank k Lm ≤ 256 * ρ * δ' := by
  choose Lt hLmin hLgr using fun t : ℝ => exists_greatest_minimizer (levelObjective act W Q t)
    (finite_range_levelObjective W Q t) (levelObjective_sup_add_inf W Q t)
  have hmono : ∀ t t' : ℝ, t < t' → Lt t' ≤ Lt t := fun t t' htt' =>
    le_of_minimizer_of_minimizer (levelObjective act W Q t) (levelObjective act W Q t')
      (levelObjective_sup_add_inf W Q t') (fun Y Z hYZ => by
        have h1 : (finrank k Y : ℝ) < finrank k Z := by
          exact_mod_cast Submodule.finrank_lt_finrank_of_lt hYZ
        have h2 := mul_pos (sub_pos.2 htt') (sub_pos.2 h1)
        unfold levelObjective
        linarith) (hLmin t) (hLmin t')
  have hshift : ∀ v ∈ P, ∀ t : ℝ, Lt (t + 2 * δ') ≤ act v (Lt t) ∧
      act v (Lt t) ≤ Lt (t - 2 * δ') := by
    intro v hv t
    have hcmp : ∀ Y Z : Submodule k U, Y < Z →
        |(finsetIntersectionAverage act W Q (act v⁻¹ Z) -
            finsetIntersectionAverage act W Q (act v⁻¹ Y)) -
          (finsetIntersectionAverage act W Q Z - finsetIntersectionAverage act W Q Y)| ≤
          δ' * ((finrank k Z : ℝ) - finrank k Y) ∧ (finrank k Y : ℝ) < finrank k Z :=
      fun Y Z hYZ => ⟨ha.abs_increment_sub_le W hQ (hP v hv) hYZ.le, by
        exact_mod_cast Submodule.finrank_lt_finrank_of_lt hYZ⟩
    have hmin1 : ∀ Y, levelObjective act W Q t (act v⁻¹ (act v (Lt t))) ≤
        levelObjective act W Q t (act v⁻¹ Y) := fun Y => by
      rw [ha.act_inv_act']
      exact hLmin t _
    constructor
    · refine le_of_minimizer_of_minimizer (fun Y => levelObjective act W Q t (act v⁻¹ Y))
        (levelObjective act W Q (t + 2 * δ')) (levelObjective_sup_add_inf W Q _)
        (fun Y Z hYZ => ?_) hmin1 (hLmin _)
      obtain ⟨h1, h2⟩ := hcmp Y Z hYZ
      have h3 := (abs_le.1 h1).1
      have h4 := mul_pos hδ0 (sub_pos.2 h2)
      simp only [levelObjective, ha.finrank_eq]
      linarith
    · refine le_of_minimizer_of_minimizer (levelObjective act W Q (t - 2 * δ'))
        (fun Y => levelObjective act W Q t (act v⁻¹ Y)) (fun Y Z => ?_)
        (fun Y Z hYZ => ?_) (hLmin _) hmin1
      · rw [ha.sup, ha.inf]
        exact levelObjective_sup_add_inf W Q t _ _
      · obtain ⟨h1, h2⟩ := hcmp Y Z hYZ
        have h3 := (abs_le.1 h1).2
        have h4 := mul_pos hδ0 (sub_pos.2 h2)
        simp only [levelObjective, ha.finrank_eq]
        linarith
  have hdist : ∀ t c : ℝ, 0 ≤ c → c ≤ t → t ≤ 1 - c →
      c * ((finrank k W : ℝ) + finrank k (Lt t) - 2 * finrank k ↥(W ⊓ Lt t)) ≤ 2 * ρ :=
    fun t c hc hct htc => ha.distance_le_of_minimizer W hQ ρ hρ hc hct htc (hLmin t)
  have hWL : ∀ t, (finrank k ↥(W ⊓ Lt t) : ℝ) ≤ finrank k W ∧
      (finrank k ↥(W ⊓ Lt t) : ℝ) ≤ finrank k (Lt t) := fun t =>
    ⟨by exact_mod_cast Submodule.finrank_mono inf_le_left,
      by exact_mod_cast Submodule.finrank_mono inf_le_right⟩
  set N : ℕ := ⌊1 / (16 * δ')⌋₊ + 1 with hN
  have hN1 : 1 / (16 * δ') < (N : ℝ) := by
    rw [hN]
    push_cast
    exact Nat.lt_floor_add_one _
  have hN2 : (N : ℝ) - 1 ≤ 1 / (16 * δ') := by
    rw [hN]
    push_cast
    have := Nat.floor_le (show (0 : ℝ) ≤ 1 / (16 * δ') by positivity)
    linarith
  have hNpos : (0 : ℝ) < N := by
    rw [hN]
    positivity
  have h16 : 16 * δ' * (1 / (16 * δ')) = 1 := by field_simp
  set b : ℕ → ℝ := fun i => 3 / 8 - 2 * δ' + 4 * δ' * i with hb
  have hb0 : ∀ i : ℕ, i ≤ N → 1 / 4 ≤ b i ∧ b i ≤ 3 / 4 := fun i hi => by
    have hi' : (i : ℝ) ≤ N := by exact_mod_cast hi
    have h1 : 4 * δ' * (i : ℝ) ≤ 4 * δ' * (1 / (16 * δ') + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : 0 ≤ 4 * δ' * (i : ℝ) := by positivity
    simp only [hb]
    constructor <;> linarith
  have hsum : ∑ i ∈ Finset.range N, ((finrank k (Lt (b i)) : ℝ) - finrank k (Lt (b (i + 1)))) ≤
      ∑ i ∈ Finset.range N, 16 * (ρ : ℝ) / N := by
    have hNN : (N : ℝ) * (16 * ρ / N) = 16 * ρ := by field_simp
    rw [Finset.sum_range_sub', Finset.sum_const, Finset.card_range, nsmul_eq_mul, hNN]
    obtain ⟨h0a, h0b⟩ := hb0 0 (Nat.zero_le _)
    obtain ⟨hNa, hNb⟩ := hb0 N le_rfl
    have d0 := hdist (b 0) (1 / 4) (by norm_num) h0a (by linarith)
    have dN := hdist (b N) (1 / 4) (by norm_num) hNa (by linarith)
    have w0 := hWL (b 0)
    have wN := hWL (b N)
    linarith
  obtain ⟨i, hi, hile⟩ := Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.2
    (by rw [hN]; exact Nat.succ_ne_zero _)) hsum
  have hiN : (i : ℝ) ≤ N - 1 := by
    have := Finset.mem_range.1 hi
    have : ((i + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast this
    push_cast at this
    linarith
  have e1 : b i + 2 * δ' + 2 * δ' = b (i + 1) := by
    simp only [hb]
    push_cast
    ring
  have e2 : b i + 2 * δ' - 2 * δ' = b i := by ring
  refine ⟨Lt (b (i + 1)), Lt (b i + 2 * δ'), Lt (b i), ?_, ?_, fun v hv => ?_, ?_, ?_⟩
  · exact hmono _ _ (by rw [← e1]; linarith)
  · exact hmono _ _ (by linarith)
  · have := hshift v hv (b i + 2 * δ')
    rwa [e1, e2] at this
  · have hc1 : 3 / 8 ≤ b i + 2 * δ' := by
      have : 0 ≤ 4 * δ' * (i : ℝ) := by positivity
      simp only [hb]
      linarith
    have hc2 : b i + 2 * δ' ≤ 1 - 3 / 8 := by
      have h1 : 4 * δ' * (i : ℝ) ≤ 4 * δ' * (1 / (16 * δ')) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      simp only [hb]
      linarith
    have := hdist (b i + 2 * δ') (3 / 8) (by norm_num) hc1 hc2
    linarith
  · have h1 : 16 * (ρ : ℝ) / N ≤ 256 * ρ * δ' := by
      rw [div_le_iff₀ hNpos]
      have hρ0 : (0 : ℝ) ≤ ρ := Nat.cast_nonneg _
      have h2 := mul_le_mul_of_nonneg_left hN1.le (show (0 : ℝ) ≤ 256 * ρ * δ' by positivity)
      have e : 256 * (ρ : ℝ) * δ' * (1 / (16 * δ')) = 16 * ρ := by
        rw [mul_one_div, div_eq_iff (by positivity)]
        ring
      linarith
    linarith

end IsSubspaceAction

end B0163
