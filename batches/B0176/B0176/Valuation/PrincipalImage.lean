module

public import B0176.Valuation.IntegralSolution
public import B0176.Valuation.RankOne

@[expose] public section

noncomputable section

namespace B0176

open Matrix

universe u v w

def HasInfima (Γ : Type v) [LinearOrder Γ] : Prop :=
  ∀ s : Set Γ, s.Nonempty → BddBelow s → ∃ γ, IsGLB s γ

theorem hasInfima_real : HasInfima (⊤ : AddSubgroup ℝ) := by
  intro s hs hbound
  let f : (⊤ : AddSubgroup ℝ) → ℝ := Subtype.val
  obtain ⟨b, hb⟩ := hbound
  have hb' : BddBelow (f '' s) := ⟨f b, by
    rintro _ ⟨x, hx, rfl⟩
    exact hb hx⟩
  have h := isGLB_csInf (hs.image f) hb'
  refine ⟨⟨sInf (f '' s), AddSubgroup.mem_top _⟩, fun x hx => h.1 ⟨x, hx, rfl⟩, fun a ha => ?_⟩
  change f a ≤ sInf (f '' s)
  apply h.2
  rintro _ ⟨x, hx, rfl⟩
  exact ha hx

theorem denselyOrdered_top_real : DenselyOrdered (⊤ : AddSubgroup ℝ) := by
  refine ⟨fun a b hab => ?_⟩
  obtain ⟨c, hc, hc'⟩ := exists_between (show (a : ℝ) < (b : ℝ) from hab)
  exact ⟨⟨c, AddSubgroup.mem_top _⟩, hc, hc'⟩

namespace Series

variable {K : Type u} [Field K] {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] {v : AddValuation K (WithTop Γ)} {X : Type w} {m r : ℕ}
  (P : Mat (Series K X) m r)

theorem mem_leadingIdeal_of_approximation [DenselyOrdered Γ]
    (hb : BoundedBallChainsIntersect v) (hsurj : ∀ γ : Γ, ∃ x, v x = γ) (j : Fin r)
    (a : K) (h : ∀ δ : Set.Iio (0 : Γ), a ∈ constantImage P v δ.val j) :
    a ∈ leadingIdeal v P j := by
  let d : Fin r → K := Pi.single j a
  have happ : Approximable P (Set.Iio (0 : Γ)) v 0 (j.val + 1) d := by
    intro δ
    obtain ⟨u, hu, hu0, huj⟩ := h δ
    refine ⟨u, by rw [zero_add]; exact hu, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
    · rw [show (u i).coeff [] = 0 from hu0 i hi]
      simp [d, ne_of_lt (show i < j from hi)]
    · rw [Fin.ext hi, huj]
      simp [d]
  obtain ⟨d', hd', hd⟩ := Approximable.complete P
    (constantCosetsIntersect_of_bounded P bddAbove_Iio hb hsurj) happ j.isLt
  obtain ⟨u, hu, hu0⟩ := Approximable.exists_solution P hb hsurj hd'
  rw [zero_add] at hu
  refine ⟨u, hu, fun i hi => ?_, ?_⟩
  · show (u i).coeff [] = 0
    rw [hu0, hd i (Nat.lt_succ_of_lt hi)]
    exact Pi.single_eq_of_ne (ne_of_lt (show i < j from hi)) _
  · rw [hu0, hd j (Nat.lt_succ_self _)]
    exact Pi.single_eq_same _ _

theorem exists_least_leadingIdeal [DenselyOrdered Γ] (hinf : HasInfima Γ)
    (hb : BoundedBallChainsIntersect v) (hsurj : ∀ γ : Γ, ∃ x, v x = γ)
    (hP : ∀ u, P *ᵥ u = 0 → u = 0) (j : Fin r) (hj : ∃ g ∈ leadingIdeal v P j, g ≠ 0) :
    ∃ a ∈ leadingIdeal v P j, a ≠ 0 ∧ ∀ g ∈ leadingIdeal v P j, v a ≤ v g := by
  let s : Set Γ := {γ | ∃ g ∈ leadingIdeal v P j, v g = γ}
  obtain ⟨g, hg, hg0⟩ := hj
  obtain ⟨γ₀, hγ₀⟩ := WithTop.ne_top_iff_exists.mp ((v.ne_top_iff).mpr hg0)
  obtain ⟨F, d, hd, hF⟩ := exists_const_bound (v := v) P hP
  obtain ⟨β, hβ⟩ := WithTop.ne_top_iff_exists.mp ((v.ne_top_iff).mpr hd)
  have hbound : BddBelow s := by
    refine ⟨-β, ?_⟩
    rintro γ ⟨b, ⟨u, hu, _, rfl⟩, hγ⟩
    have h : 0 ≤ v (d * (u j).coeff []) := hF _ (integralOn_coeffs hu F) j
    rw [v.map_mul, ← hβ, hγ, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_le_coe] at h
    exact neg_le_iff_add_nonneg'.mpr h
  obtain ⟨α, hα, hmax⟩ := hinf s ⟨γ₀, g, hg, hγ₀.symm⟩ hbound
  obtain ⟨a, ha⟩ := hsurj α
  refine ⟨a, mem_leadingIdeal_of_approximation P hb hsurj j a ?_, ne_zero_of_val_eq ha,
    fun b hb' => ?_⟩
  · intro δ
    have hex : ∃ γ ∈ s, γ < α - δ.val := by
      by_contra hn
      push Not at hn
      have hδ : δ.val < 0 := δ.property
      exact (not_le_of_gt (show α < α - δ.val by
        rw [lt_sub_iff_add_lt]
        exact add_lt_of_neg_right _ hδ)) (hmax hn)
    obtain ⟨γ, ⟨b, hbj, hγ⟩, hlt⟩ := hex
    have hb0 := ne_zero_of_val_eq hγ
    obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.mp
      ((v.ne_top_iff).mpr (mul_ne_zero (ne_zero_of_val_eq ha) (inv_ne_zero hb0)))
    have he : c + γ = α := by
      apply WithTop.coe_eq_coe.mp
      rw [WithTop.coe_add, hc, ← hγ, ← v.map_mul, inv_mul_cancel_right₀ hb0, ha]
    have hle : δ.val ≤ c := by
      rw [← he, lt_sub_iff_add_lt, add_comm γ, add_lt_add_iff_right] at hlt
      exact hlt.le
    have h0 : b ∈ constantImage P v 0 j := by
      obtain ⟨u, hu, hu0, rfl⟩ := hbj
      exact ⟨u, hu, hu0, rfl⟩
    have h := mul_mem_constantImage P (a := a * b⁻¹) (δ' := δ.val)
      (by rw [← hc, WithTop.coe_zero, zero_add]; exact WithTop.coe_le_coe.mpr hle) h0
    rwa [inv_mul_cancel_right₀ hb0] at h
  · by_cases hb0 : b = 0
    · rw [hb0, v.map_zero]
      exact le_top
    obtain ⟨γ, hγ⟩ := WithTop.ne_top_iff_exists.mp ((v.ne_top_iff).mpr hb0)
    rw [ha, ← hγ]
    exact WithTop.coe_le_coe.mpr (hα ⟨b, hb', hγ.symm⟩)

end Series

end B0176
