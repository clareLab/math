module

public import B0114.Flag.WordCount
public import B0114.Haemers.Representation
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace B0114

open Matrix Module

theorem inv_mul_piKronecker_eq_zero {K : Type*} [Field K] {n l : ℕ} {J : Finset ℕ}
    (hJ : ∀ a ∈ J, 1 ≤ a ∧ a < n) (fl fl' : FlagPair K n J) {a a' : ℕ} (ha : a ∈ J)
    (ha' : a' ∈ J) (hP : fl'.P a = fl.Q a') {w w' : Fin l → Fin n}
    (hw : w ∈ thresholdWords n l J) (hw' : w' ∈ thresholdWords n l J) :
    ((piKronecker fun _ : Fin l => adaptedMatrix fl)⁻¹ *
      piKronecker fun _ : Fin l => adaptedMatrix fl') w w' = 0 := by
  have hsum := add_eq_of_P_eq_Q fl fl' ha ha' hJ hP
  obtain ⟨t, ht1, ht2⟩ := exists_lt_lt_of_mem_thresholdWords hw hw' ha ha' hsum
  rw [inv_piKronecker _ fun _ => isUnit_adaptedMatrix _ hJ, piKronecker_mul]
  simp only [piKronecker_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ t)
    (inv_mul_adaptedMatrix_eq_zero fl fl' hJ ha ha' hP _ _ ht2 ht1)

theorem card_signVertex {R S : Type*} [Fintype R] [Fintype S] (D : R → S → ℤˣ) :
    Fintype.card (SignVertex D) = 2 * Fintype.card R * Fintype.card S := by
  let e : SignVertex D ≃ R × S × ℤˣ :=
    { toFun := fun v => (v.r, v.s, v.a)
      invFun := fun x => ⟨x.1, x.2.1, x.2.2, x.2.2⁻¹ * D x.1 x.2.1, mul_inv_cancel_left _ _⟩
      left_inv := fun v => SignVertex.ext rfl rfl rfl (by
        change v.a⁻¹ * D v.r v.s = v.b
        rw [← v.mul_eq, inv_mul_cancel_left])
      right_inv := fun x => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod, Fintype.card_units_int]
  ring

theorem isCompl_span_singleton_ker {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (p : V) (φ : V →ₗ[F] F) (hp : φ p ≠ 0) : IsCompl (F ∙ p) (LinearMap.ker φ) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x hx hker
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [LinearMap.mem_ker, map_smul, smul_eq_mul] at hker
    rw [(mul_eq_zero.mp hker).resolve_right hp, zero_smul]
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    have hx : x = (φ x / φ p) • p + (x - (φ x / φ p) • p) := by abel
    rw [hx]
    refine Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨_, rfl⟩) ?_
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hp, sub_self]

def signBit (a : ℤˣ) : ZMod 2 := if a = 1 then 0 else 1

theorem signBit_b {h : ℕ} (v : SignVertex (innerProductSign h)) :
    signBit v.b = signBit v.a + v.r ⬝ᵥ v.s := by
  have hm : v.a * v.b = (-1) ^ (v.r ⬝ᵥ v.s).val := v.mul_eq
  generalize v.r ⬝ᵥ v.s = x at hm ⊢
  generalize v.a = a at hm ⊢
  generalize v.b = b at hm ⊢
  revert a b x
  decide

theorem signBit_of_ne {a a' : ℤˣ} (h : a ≠ a') : signBit a' = signBit a + 1 := by
  revert a a'
  decide

variable (F : Type*) [Field F] [CharP F 2]

noncomputable def bitCast : ZMod 2 →+* F := ZMod.castHom (dvd_refl 2) F

noncomputable def flagPoint {h : ℕ} (r : Fin h → ZMod 2) (u : ZMod 2) : Fin (h + 2) → F :=
  Matrix.vecCons 1 (Matrix.vecCons (bitCast F u) fun i => bitCast F (r i))

noncomputable def hyperplaneForm {h : ℕ} (s : Fin h → ZMod 2) (v : ZMod 2) :
    (Fin (h + 2) → F) →ₗ[F] F :=
  bitCast F v • LinearMap.proj 0 + LinearMap.proj 1 +
    ∑ i : Fin h, bitCast F (s i) • LinearMap.proj i.succ.succ

variable {F}

theorem hyperplaneForm_apply {h : ℕ} (s : Fin h → ZMod 2) (v : ZMod 2) (x : Fin (h + 2) → F) :
    hyperplaneForm F s v x = bitCast F v * x 0 + x 1 + ∑ i, bitCast F (s i) * x i.succ.succ := by
  simp [hyperplaneForm, LinearMap.coe_sum, Finset.sum_apply]

theorem hyperplaneForm_flagPoint {h : ℕ} (s r : Fin h → ZMod 2) (v u : ZMod 2) :
    hyperplaneForm F s v (flagPoint F r u) = bitCast F (v + u + r ⬝ᵥ s) := by
  rw [hyperplaneForm_apply]
  simp [flagPoint, dotProduct, map_add, map_sum, map_mul, mul_comm]

theorem flagPoint_ne_zero {h : ℕ} (r : Fin h → ZMod 2) (u : ZMod 2) : flagPoint F r u ≠ 0 :=
  fun h0 => one_ne_zero (congrFun h0 0)

theorem bitCast_one : bitCast F 1 = 1 := map_one _

theorem bitCast_zero : bitCast F 0 = 0 := map_zero _

theorem finrank_ker_hyperplaneForm {h : ℕ} (s : Fin h → ZMod 2) (v : ZMod 2) :
    finrank F (LinearMap.ker (hyperplaneForm F s v)) = h + 1 := by
  have hsurj : Function.Surjective (hyperplaneForm F s v) := fun c =>
    ⟨c • Matrix.vecCons 0 (Matrix.vecCons 1 0), by simp [hyperplaneForm_apply]⟩
  have := LinearMap.finrank_range_add_finrank_ker (hyperplaneForm F s v)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
    Module.finrank_fin_fun] at this
  omega

theorem succ_ne_one_of_one_le {h : ℕ} (hh : 1 ≤ h) : h + 1 ≠ 1 := by omega

theorem zmod_two_add_add (x y : ZMod 2) : x + y + x + y = 0 ∧ x + y + 1 + x + y = 1 ∧
    x + y + (x + 1) + y = 1 ∧ x + y + 1 + (x + 1) + y = 0 := by
  revert x y
  decide

variable (F)

noncomputable def innerFlagP {h : ℕ} (w : SignVertex (innerProductSign h)) (a : ℕ) :
    Submodule F (Fin (h + 2) → F) :=
  if a = 1 then F ∙ flagPoint F w.r (signBit w.a)
  else LinearMap.ker (hyperplaneForm F w.s (signBit w.b))

noncomputable def innerFlagQ {h : ℕ} (w : SignVertex (innerProductSign h)) (a : ℕ) :
    Submodule F (Fin (h + 2) → F) :=
  if a = 1 then LinearMap.ker (hyperplaneForm F w.s (signBit w.b + 1))
  else F ∙ flagPoint F w.r (signBit w.a + 1)

noncomputable def innerProductFlag {h : ℕ} (hh : 1 ≤ h) (w : SignVertex (innerProductSign h)) :
    FlagPair F (h + 2) {1, h + 1} where
  P := innerFlagP F w
  Q := innerFlagQ F w
  finrank_P a ha := by
    rcases Finset.mem_insert.mp ha with rfl | ha
    · rw [innerFlagP, ite_eq_left rfl, finrank_span_singleton (flagPoint_ne_zero _ _)]
    · rw [Finset.mem_singleton.mp ha, innerFlagP, ite_eq_right (succ_ne_one_of_one_le hh),
        finrank_ker_hyperplaneForm]
  finrank_Q a ha := by
    rcases Finset.mem_insert.mp ha with rfl | ha
    · rw [innerFlagQ, ite_eq_left rfl, finrank_ker_hyperplaneForm]
      omega
    · rw [Finset.mem_singleton.mp ha, innerFlagQ, ite_eq_right (succ_ne_one_of_one_le hh),
        finrank_span_singleton (flagPoint_ne_zero _ _)]
      omega
  isCompl a ha := by
    have hb := signBit_b w
    have hz := zmod_two_add_add (signBit w.a) (w.r ⬝ᵥ w.s)
    rcases Finset.mem_insert.mp ha with rfl | ha
    · rw [innerFlagP, innerFlagQ, ite_eq_left rfl, ite_eq_left rfl]
      refine isCompl_span_singleton_ker _ _ ?_
      rw [hyperplaneForm_flagPoint, hb, hz.2.1, bitCast_one]
      exact one_ne_zero
    · rw [Finset.mem_singleton.mp ha, innerFlagP, innerFlagQ,
        ite_eq_right (succ_ne_one_of_one_le hh),
        ite_eq_right (succ_ne_one_of_one_le hh)]
      refine (isCompl_span_singleton_ker _ _ ?_).symm
      rw [hyperplaneForm_flagPoint, hb, hz.2.2.1, bitCast_one]
      exact one_ne_zero
  mono_P a ha a' ha' haa' := by
    have hb := signBit_b w
    have hz := zmod_two_add_add (signBit w.a) (w.r ⬝ᵥ w.s)
    have hne := succ_ne_one_of_one_le hh
    rcases Finset.mem_insert.mp ha with rfl | ha <;>
      rcases Finset.mem_insert.mp ha' with rfl | ha'
    · exact le_rfl
    · obtain rfl := Finset.mem_singleton.mp ha'
      rw [innerFlagP, innerFlagP, ite_eq_left rfl, ite_eq_right hne,
        Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, hyperplaneForm_flagPoint, hb,
        hz.1, bitCast_zero]
    · obtain rfl := Finset.mem_singleton.mp ha
      omega
    · obtain rfl := Finset.mem_singleton.mp ha
      obtain rfl := Finset.mem_singleton.mp ha'
      exact le_rfl
  anti_Q a ha a' ha' haa' := by
    have hb := signBit_b w
    have hz := zmod_two_add_add (signBit w.a) (w.r ⬝ᵥ w.s)
    have hne := succ_ne_one_of_one_le hh
    rcases Finset.mem_insert.mp ha with rfl | ha <;>
      rcases Finset.mem_insert.mp ha' with rfl | ha'
    · exact le_rfl
    · obtain rfl := Finset.mem_singleton.mp ha'
      rw [innerFlagQ, innerFlagQ, ite_eq_left rfl, ite_eq_right hne,
        Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, hyperplaneForm_flagPoint, hb,
        hz.2.2.2, bitCast_zero]
    · obtain rfl := Finset.mem_singleton.mp ha
      omega
    · obtain rfl := Finset.mem_singleton.mp ha
      obtain rfl := Finset.mem_singleton.mp ha'
      exact le_rfl

variable {F}

theorem innerProductFlag_share {h : ℕ} (hh : 1 ≤ h) {w w' : SignVertex (innerProductSign h)}
    (hc : w.Conflict w') :
    ∃ a ∈ ({1, h + 1} : Finset ℕ), ∃ a' ∈ ({1, h + 1} : Finset ℕ),
      (innerProductFlag F hh w').P a = (innerProductFlag F hh w).Q a' := by
  have hne := succ_ne_one_of_one_le hh
  rcases hc with ⟨hr, ha⟩ | ⟨hs, hb⟩
  · refine ⟨1, by simp, h + 1, by simp, ?_⟩
    change innerFlagP F w' 1 = innerFlagQ F w (h + 1)
    rw [innerFlagP, innerFlagQ, ite_eq_left rfl, ite_eq_right hne, ← hr, signBit_of_ne ha]
  · refine ⟨h + 1, by simp, 1, by simp, ?_⟩
    change innerFlagP F w' (h + 1) = innerFlagQ F w 1
    rw [innerFlagP, innerFlagQ, ite_eq_left rfl, ite_eq_right hne, ← hs, signBit_of_ne hb]


theorem fractionalHaemers_compl_le {h : ℕ} (hh : 1 ≤ h) (l : ℕ)
    (hpos : 0 < (thresholdWords (h + 2) l {1, h + 1}).card) :
    fractionalHaemers (conflictGraph (innerProductSign h))ᶜ F ≤
      ((h + 2 : ℕ) : ℝ) ^ l / (thresholdWords (h + 2) l {1, h + 1}).card := by
  set W := thresholdWords (h + 2) l {1, h + 1}
  set d : ℕ+ := ⟨W.card, hpos⟩
  let e : Fin d → (Fin l → Fin (h + 2)) := fun i => (W.equivFin.symm i).1
  have he : ∀ i, e i ∈ W := fun i => (W.equivFin.symm i).2
  have he_inj : Function.Injective e := fun i j hij =>
    W.equivFin.symm.injective (Subtype.ext hij)
  have hJ : ∀ a ∈ ({1, h + 1} : Finset ℕ), 1 ≤ a ∧ a < h + 2 := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · omega
    · rw [Finset.mem_singleton.mp ha]
      omega
  let T : SignVertex (innerProductSign h) → Matrix (Fin l → Fin (h + 2))
      (Fin l → Fin (h + 2)) F :=
    fun w => piKronecker fun _ : Fin l => adaptedMatrix (innerProductFlag F hh w)
  have hT : ∀ w, IsUnit (T w) := fun w =>
    isUnit_piKronecker _ fun _ => isUnit_adaptedMatrix _ hJ
  let M : Matrix (SignVertex (innerProductSign h) × Fin d)
      (SignVertex (innerProductSign h) × Fin d) F :=
    Matrix.of fun p q => ((T p.1)⁻¹ * T q.1) (e p.2) (e q.2)
  have hM : IsRepresentation (conflictGraph (innerProductSign h))ᶜ d M := by
    constructor
    · intro v i j
      have h1 : (T v)⁻¹ * T v = 1 := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (hT v))
      simp only [M, Matrix.of_apply, h1, Matrix.one_apply, he_inj.eq_iff]
    · intro u v huv hadj i j
      have hconf : u.Conflict v := by
        by_contra hc
        exact hadj ((SimpleGraph.compl_adj _ _ _).mpr ⟨huv, hc⟩)
      obtain ⟨a, ha, a', ha', hP⟩ := innerProductFlag_share (F := F) hh hconf
      exact inv_mul_piKronecker_eq_zero hJ _ _ ha ha' hP (he i) (he j)
  have hrank : M.rank ≤ (h + 2) ^ l := by
    let A : Matrix (SignVertex (innerProductSign h) × Fin d) (Fin l → Fin (h + 2)) F :=
      Matrix.of fun p ω => (T p.1)⁻¹ (e p.2) ω
    let B : Matrix (Fin l → Fin (h + 2)) (SignVertex (innerProductSign h) × Fin d) F :=
      Matrix.of fun ω q => T q.1 ω (e q.2)
    have hMAB : M = A * B := by
      ext p q
      simp only [M, A, B, Matrix.of_apply, Matrix.mul_apply]
    rw [hMAB]
    refine (rank_mul_le_left A B).trans ((rank_le_card_width A).trans ?_)
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hle := fractionalHaemers_le _ d M hM
  have hdc : ((d : ℕ) : ℝ) = (W.card : ℝ) := rfl
  rw [hdc] at hle
  refine hle.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  exact_mod_cast hrank

end B0114
