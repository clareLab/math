module

public import B0191.Hyperlinear.ProjectionImprovement

@[expose] public section

namespace B0191

noncomputable section

variable {d : ℕ}

theorem projection_trace_nat {p : ComplexMatrix d} (hp : star p = p) (hp' : p * p = p) :
    ∃ k : ℕ, p.trace.re = k := by
  have hh : p.IsHermitian := hp
  have he : p.trace.re = ∑ i, hh.eigenvalues i := by
    rw [hh.trace_eq_sum_eigenvalues, Complex.re_sum]
    rfl
  refine ⟨∑ i, if hh.eigenvalues i = 1 then 1 else 0, ?_⟩
  rw [he, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases Spectral.eigenvalues_eq_zero_or_one hh hp' i with h | h <;> simp [h]

theorem matrixVector_ne_zero {p : ComplexMatrix d} (hd : 0 < d) (hp : p ≠ 0) :
    matrixVector p ≠ 0 := by
  have hs : (Real.sqrt d : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by exact_mod_cast hd)).ne'
  intro h
  have hv := (smul_eq_zero.mp h).resolve_left (inv_ne_zero hs)
  apply hp
  exact (entryEquiv d).injective (hv.trans (map_zero _).symm)

theorem projection_sq_ge {p : ComplexMatrix d} (hd : 0 < d)
    (hp : star p = p) (hp' : p * p = p) (hn : p ≠ 0) :
    1 / (d : ℝ) ≤ ‖matrixVector p‖ ^ 2 := by
  obtain ⟨k, hk⟩ := projection_trace_nat hp hp'
  have ht := sq_pos_of_pos (norm_pos_iff.mpr (matrixVector_ne_zero hd hn))
  rw [matrixVector_projection_sq hp hp', hk] at ht ⊢
  have h : k ≠ 0 := by
    intro he
    simp [he] at ht
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)
    (Nat.cast_nonneg _)

theorem exists_least_projection (P : ComplexMatrix d → Prop)
    (h : ∃ p, star p = p ∧ p * p = p ∧ P p) :
    ∃ p, star p = p ∧ p * p = p ∧ P p ∧
      ∀ q, star q = q → q * q = q → P q → ‖matrixVector p‖ ^ 2 ≤ ‖matrixVector q‖ ^ 2 := by
  classical
  let R (k : ℕ) := ∃ p, star p = p ∧ p * p = p ∧ P p ∧ p.trace.re = k
  have he : ∃ k, R k := by
    obtain ⟨p, hp, hp', ht⟩ := h
    obtain ⟨k, hk⟩ := projection_trace_nat hp hp'
    exact ⟨k, p, hp, hp', ht, hk⟩
  obtain ⟨p, hp, hp', ht, hk⟩ := Nat.find_spec he
  refine ⟨p, hp, hp', ht, ?_⟩
  intro q hq hq' hQ
  obtain ⟨l, hl⟩ := projection_trace_nat hq hq'
  rw [matrixVector_projection_sq hp hp', matrixVector_projection_sq hq hq', hk, hl]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.find_min' he ⟨q, hq, hq', hQ, hl⟩))
    (Nat.cast_nonneg _)

theorem matrixVector_contraction {R : ComplexMatrix d} (hR : Spectral.IsContraction R)
    (x : ComplexMatrix d) : ‖matrixVector (R * x)‖ ^ 2 ≤ ‖matrixVector x‖ ^ 2 := by
  rw [matrixVector_sq_eq, matrixVector_sq_eq]
  exact div_le_div_of_nonneg_right (hR.hilbertSchmidtSq_mul_le _) (Nat.cast_nonneg _)

theorem projection_overlap_lower {R p f : ComplexMatrix d} (hR : Spectral.IsContraction R)
    (hp : 7 / 8 * ‖matrixVector p‖ ^ 2 ≤ ‖matrixVector (R * p)‖ ^ 2)
    (hf : ‖matrixVector (f - p)‖ ^ 2 ≤ 9 / 32 * ‖matrixVector p‖ ^ 2) :
    5 / 32 * ‖matrixVector p‖ ^ 2 ≤ ‖matrixVector (R * f)‖ ^ 2 := by
  have h := matrixVector_contraction hR (f - p)
  rw [mul_sub, matrixVector_sub] at h
  let x := matrixVector (R * f)
  let y := matrixVector (R * p)
  have he : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
    simpa using norm_sub_le x (x - y)
  have hu := pow_le_pow_left₀ (norm_nonneg y) he 2
  change 7 / 8 * ‖matrixVector p‖ ^ 2 ≤ ‖y‖ ^ 2 at hp
  change ‖x - y‖ ^ 2 ≤ _ at h
  change _ ≤ ‖x‖ ^ 2
  linarith only [hu, h, hp, hf, sq_nonneg (‖x‖ - ‖x - y‖)]

end

end B0191
