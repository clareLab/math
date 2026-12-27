module

public import B0172.Gaussian.MomentInequality

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

variable {N : ℕ}

local notation "γ" => stdGaussian (EuclideanSpace ℝ (Fin N))

theorem measureReal_le_abs_inner_le (v : EuclideanSpace ℝ (Fin N)) {s : ℝ} (hs : 0 < s) :
    (γ).real {x | s ≤ |⟪v, x⟫|} ≤ 161280 * ‖v‖ ^ 8 / s ^ 8 := by
  have hm := mul_meas_ge_le_integral_of_nonneg (μ := γ) (f := fun x ↦ ⟪v, x⟫ ^ 8)
    (ae_of_all _ fun x ↦ by positivity) (integrable_inner_pow v 8) (s ^ 8)
  have hsub : {x | s ≤ |⟪v, x⟫|} ⊆ {x | s ^ 8 ≤ ⟪v, x⟫ ^ 8} := by
    intro x hx
    simp only [mem_ofPred_eq] at hx ⊢
    have h := pow_le_pow_left₀ hs.le hx 8
    rwa [show (8 : ℕ) = 2 * 4 from rfl, pow_mul, pow_mul (|⟪v, x⟫|), sq_abs, ← pow_mul,
      ← pow_mul] at h
  have h1 := measureReal_mono (μ := γ) hsub
  have h8 := integral_inner_pow_eight_le v
  have hs8 : 0 < s ^ 8 := by positivity
  rw [le_div_iff₀ hs8]
  nlinarith

theorem measureReal_cell_le {m d : ℕ} (w : Fin m → EuclideanSpace ℝ (Fin N)) (i : Fin m)
    (M : Finset (Fin m)) (J : Fin d → Fin m) (hJ : ∀ r, J r ∈ M) {s l : ℝ} (hs : 0 < s)
    (hl : 0 < l) {K : ℝ}
    (hK : ∀ (a : Fin d → ℝ) (L : ℝ), 0 ≤ L →
      (γ).real {x | ∀ r, a r ≤ ⟪w (J r), x⟫ ∧ ⟪w (J r), x⟫ ≤ a r + L} ≤ K * L ^ d) :
    (γ).real {x | ∀ j, ⟪w j, x⟫ ≤ ⟪w i, x⟫} ≤
      161280 * ‖w i‖ ^ 8 / s ^ 8 + 161280 * ‖∑ j ∈ M, w j‖ ^ 8 / l ^ 8 +
        K * (l + (M.card + 1) * s) ^ d := by
  set a : Fin d → ℝ := fun _ ↦ -l - M.card * s
  set L := l + (M.card + 1) * s
  have hL : 0 ≤ L := by positivity
  have hsub : {x | ∀ j, ⟪w j, x⟫ ≤ ⟪w i, x⟫} ⊆ ({x | s ≤ |⟪w i, x⟫|} ∪
      {x | l ≤ |⟪∑ j ∈ M, w j, x⟫|}) ∪
        {x | ∀ r, a r ≤ ⟪w (J r), x⟫ ∧ ⟪w (J r), x⟫ ≤ a r + L} := by
    intro x hx
    simp only [mem_ofPred_eq] at hx
    by_cases h1 : s ≤ |⟪w i, x⟫|
    · exact Or.inl (Or.inl h1)
    by_cases h2 : l ≤ |⟪∑ j ∈ M, w j, x⟫|
    · exact Or.inl (Or.inr h2)
    right
    simp only [mem_ofPred_eq]
    have hlt : ∀ j, ⟪w j, x⟫ < s := fun j ↦
      (hx j).trans_lt ((le_abs_self _).trans_lt (not_le.1 h1))
    have hY : -l < ∑ j ∈ M, ⟪w j, x⟫ := by
      rw [← sum_inner]
      exact (neg_lt.2 ((neg_le_abs _).trans_lt (not_le.1 h2)))
    intro r
    have hsplit := Finset.add_sum_erase M (fun j ↦ ⟪w j, x⟫) (hJ r)
    have hrest : ∑ j ∈ M.erase (J r), ⟪w j, x⟫ ≤ M.card * s := by
      calc ∑ j ∈ M.erase (J r), ⟪w j, x⟫ ≤ ∑ j ∈ M.erase (J r), s :=
            Finset.sum_le_sum fun j _ ↦ (hlt j).le
        _ = (M.erase (J r)).card * s := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ M.card * s := by
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_erase_le) hs.le
    have hup := hlt (J r)
    constructor
    · simp only [a]
      linarith
    · simp only [a, L]
      nlinarith
  calc (γ).real {x | ∀ j, ⟪w j, x⟫ ≤ ⟪w i, x⟫}
      ≤ (γ).real (({x | s ≤ |⟪w i, x⟫|} ∪ {x | l ≤ |⟪∑ j ∈ M, w j, x⟫|}) ∪
        {x | ∀ r, a r ≤ ⟪w (J r), x⟫ ∧ ⟪w (J r), x⟫ ≤ a r + L}) := measureReal_mono hsub
    _ ≤ (γ).real ({x | s ≤ |⟪w i, x⟫|} ∪ {x | l ≤ |⟪∑ j ∈ M, w j, x⟫|}) +
        (γ).real {x | ∀ r, a r ≤ ⟪w (J r), x⟫ ∧ ⟪w (J r), x⟫ ≤ a r + L} :=
        measureReal_union_le _ _
    _ ≤ ((γ).real {x | s ≤ |⟪w i, x⟫|} + (γ).real {x | l ≤ |⟪∑ j ∈ M, w j, x⟫|}) +
        K * L ^ d := add_le_add (measureReal_union_le _ _) (hK a L hL)
    _ ≤ _ := by
        have := measureReal_le_abs_inner_le (w i) hs
        have := measureReal_le_abs_inner_le (∑ j ∈ M, w j) hl
        linarith

end B0172
