module

public import B0176.Valuation.Coarsening
public import B0176.Valuation.Approximation

@[expose] public section

noncomputable section

namespace B0176.Series

open Matrix

universe u v w

variable {K : Type u} [Field K] {X : Type w} {m r : ℕ} {P : Mat (Series K X) m r}
  {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  {v : AddValuation K (WithTop Γ)} {D : AddSubgroup Γ}

theorem exists_integral_scalar {a b : K} (h : v a < v b) :
    ∃ c ∈ integer v, b + (a - b) * c = 0 := by
  have he : v (a - b) = v a := by
    rw [sub_eq_add_neg, v.map_add_eq_of_lt_left]
    rwa [v.map_neg]
  have h0 : a - b ≠ 0 := (v.ne_top_iff).mp (by rw [he]; exact ne_of_lt (h.trans_le le_top))
  refine ⟨-b * (a - b)⁻¹, ?_, ?_⟩
  · rw [mul_inv_mem_integer_iff h0, v.map_neg, he]
    exact h.le
  · rw [mul_comm (a - b), inv_mul_cancel_right₀ h0, add_neg_cancel]

theorem val_affine {a b c : K} {δ : WithTop Γ} (ha : δ ≤ v a) (hb : δ ≤ v b)
    (hc : c ∈ integer v) : δ ≤ v (b + (a - b) * c) := by
  apply v.map_le_add hb
  rw [v.map_mul]
  refine le_trans ?_ (le_add_of_nonneg_right hc)
  rw [sub_eq_add_neg]
  exact v.map_le_add ha (by rw [v.map_neg]; exact hb)

theorem exists_finite_lift
    {j : Fin r} {a : K} (h : ∀ δ ∈ D, ∃ u, CoefficientBound v δ (P *ᵥ u) ∧
      ConstantsVanish j (coeffs u) ∧ (u j).coeff [] = a)
    (F : Finset (Fin m × List X)) :
    ∀ δ ∈ D, ∃ u, CoefficientBound v δ (P *ᵥ u) ∧ ConstantsVanish j (coeffs u) ∧
      (u j).coeff [] = a ∧ ∀ p ∈ F, ∀ γ ∈ D, (γ : WithTop Γ) ≤ v (((P *ᵥ u) p.1).coeff p.2) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    intro δ hδ
    obtain ⟨u, hu, h0, ha⟩ := h δ hδ
    exact ⟨u, hu, h0, ha, by simp⟩
  | insert p F _ ih =>
    intro δ hδ
    obtain ⟨u, hu, hu0, hua, huF⟩ := ih δ hδ
    let x := ((P *ᵥ u) p.1).coeff p.2
    by_cases hx : ∀ γ ∈ D, (γ : WithTop Γ) ≤ v x
    · refine ⟨u, hu, hu0, hua, fun q hq => ?_⟩
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact hx
      · exact huF q hq
    push Not at hx
    obtain ⟨γ, hγ, hlt⟩ := hx
    have hδγ := WithTop.coe_lt_coe.mp ((hu p.1 p.2).trans_lt hlt)
    obtain ⟨y, hy, hy0, hya, hyF⟩ := ih γ hγ
    obtain ⟨c, hc, he⟩ := exists_integral_scalar (hlt.trans_le (hy p.1 p.2))
    let z := y + fun i => (u - y) i * C c
    have hz : ∀ i w, ((P *ᵥ z) i).coeff w = ((P *ᵥ y) i).coeff w +
        (((P *ᵥ u) i).coeff w - ((P *ᵥ y) i).coeff w) * c := by
      intro i w
      unfold z
      rw [Matrix.mulVec_add, mulVec_mul_C, Matrix.mulVec_sub, Pi.add_apply,
        Pi.sub_apply, coeff_add, coeff_mul_C, coeff_sub]
    refine ⟨z, fun i w => ?_, fun i hi => ?_, ?_, fun q hq ε hε => ?_⟩
    · rw [hz]
      exact val_affine (hu i w) ((CoefficientBound.mono hy hδγ.le) i w) hc
    · change (y i + (u i - y i) * C c).coeff [] = 0
      rw [coeff_add, coeff_mul_C, coeff_sub, show (y i).coeff [] = 0 from hy0 i hi,
        show (u i).coeff [] = 0 from hu0 i hi]
      simp
    · simp [z, coeff_mul_C, hua, hya]
    · rw [hz]
      rcases Finset.mem_insert.mp hq with hqp | hq
      · subst q
        rw [show ((P *ᵥ u) p.1).coeff p.2 = x from rfl, he, v.map_zero]
        exact le_top
      · exact val_affine (huF q hq ε hε) (hyF q hq ε hε) hc

theorem exists_coarsened_lift {d : Γ} (hd : d ∈ D) (hd0 : 0 < d)
    {j : Fin r} {a : K} (h : ∀ δ ∈ D, ∃ u, CoefficientBound v δ (P *ᵥ u) ∧
      ConstantsVanish j (coeffs u) ∧ (u j).coeff [] = a) :
    ∃ u, (∀ δ ∈ D, CoefficientBound v δ (P *ᵥ u)) ∧ ConstantsVanish j (coeffs u) ∧
      (u j).coeff [] = a := by
  classical
  obtain ⟨k, _, ψ, hψ, hres⟩ := exists_coarsening_residue v D
  let W := coarsening v D
  obtain ⟨F, hF⟩ := exists_coeffs_for_residueTail (mem_coarsening_of_nonneg v D) hψ P
  obtain ⟨u, hu, hu0, hua, huF⟩ := exists_finite_lift h (Finset.univ ×ˢ F) 0 D.zero_mem
  have huW : ∀ i, IsIntegralIn W ((P *ᵥ u) i) :=
    fun i w => mem_coarsening_of_nonneg v D _ (hu i w)
  have ht : residueVec W ψ (P *ᵥ u) ∈ residueTail W ψ P := by
    apply hF _ ⟨u, ⟨huW, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩, rfl⟩
    intro w hw
    funext i
    apply (hres _ (huW i w)).mpr
    intro δ hδ
    exact (WithTop.coe_lt_coe.mpr (lt_add_of_pos_right δ hd0)).trans_le
      (huF (i, w) (Finset.mem_product.mpr ⟨Finset.mem_univ _, hw⟩) _ (D.add_mem hδ hd))
  obtain ⟨y, hy, hy0, he⟩ := exists_lift_of_mem_residueTail ht
  refine ⟨u - y, fun δ hδ i w => ?_, fun i hi => ?_, ?_⟩
  · rw [Matrix.mulVec_sub, Pi.sub_apply, coeff_sub]
    have h1 := huW i w
    have h2 := hy.1 i w
    apply le_of_lt
    apply (hres _ (W.sub_mem h1 h2)).mp _ δ hδ
    rw [sub_eq_add_neg, residue_add _ _ h1 (W.neg_mem h2), residue_neg _ _ h2]
    have he' : residue W ψ (((P *ᵥ y) i).coeff w) = residue W ψ (((P *ᵥ u) i).coeff w) :=
      congrArg (fun f : Series k X => f.coeff w) (congrFun he i)
    rw [he', add_neg_cancel]
  · change (u i - y i).coeff [] = 0
    rw [coeff_sub, show (u i).coeff [] = 0 from hu0 i hi,
      show (y i).coeff [] = 0 from congrFun hy0 i, sub_zero]
  · rw [Pi.sub_apply, coeff_sub, hua, show (y j).coeff [] = 0 from congrFun hy0 j, sub_zero]

end B0176.Series
