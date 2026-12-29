module

public import B0187.Envelope.Parity
public import B0187.Algebra.Powers

@[expose] public section

namespace B0187

noncomputable section

open Module Submodule Finsupp
open scoped Pointwise

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]

theorem not_isShiftClass_target {x : ℤ} {e : ℕ} (h : IsShiftClass e x) :
    ¬ IsShiftClass (twoAdicValuation (x + 2 ^ (e + 1))) (x + 2 ^ (e + 1)) := by
  have he := twoAdicValuation_of_isShiftClass h
  have he' : twoAdicValuation (x + 2 ^ (e + 1)) = twoAdicValuation x :=
    twoAdicValuation_eq_of_dvd (by rw [he]; simp)
  rw [he', he]
  intro h'
  apply not_two_mul_pow_dvd_three_mul_pow (e + 1)
  convert dvd_sub h' h using 1
  ring

theorem dyadicShift_eq_zero {γ : ℕ → A} {q : ℕ} (hγ : ∀ i < q, γ i = 0)
    {x : ℤ} {e : ℕ} (he : q ≤ e) (h : IsShiftClass e x)
    {d : ℤ} (hd : |d| < 2 ^ q) (a : A) :
    dyadicShift γ (single (x + 2 ^ (e + 1) + d) a) = 0 := by
  let y := x + 2 ^ (e + 1)
  by_cases hv : q ≤ twoAdicValuation (y + d)
  · have hy : q ≤ twoAdicValuation y := by
      have heq : twoAdicValuation y = twoAdicValuation x :=
        twoAdicValuation_eq_of_dvd (by rw [twoAdicValuation_of_isShiftClass h]; simp [y])
      rwa [heq, twoAdicValuation_of_isShiftClass h]
    rw [← pow_dvd_iff_le_twoAdicValuation] at hv hy
    have hh := dvd_sub hv hy
    rw [show 3 * (y + d) + 1 - (3 * y + 1) = 3 * d by ring] at hh
    have h0 := eq_zero_of_dvd_of_abs_lt ((isCoprime_three_two_pow q).symm.dvd_of_dvd_mul_left hh) hd
    subst d
    simp [dyadicShift, not_isShiftClass_target h]
  · have hz := hγ _ (lt_of_not_ge hv)
    unfold y at hz
    simp [dyadicShift, hz]

theorem dyadicShift_mul_eq_bot {β γ : ℕ → A} {m q : ℕ} (hβ : ∀ i ≥ m, β i = 0)
    (hγ : ∀ i < q, γ i = 0) (hq : m + 2 ≤ q) (n : ℕ)
    (hr : (n : ℤ) * 2 ^ m < 2 ^ q) :
    span k {dyadicShift γ} * span k (columnGenerators β) ^ n * span k {dyadicShift γ} = ⊥ := by
  refine span_mul_span_eq_bot n fun F hF => Operator.eq_zero_of_single fun x => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  by_cases hx : IsShiftClass (twoAdicValuation x) x
  · by_cases he : q ≤ twoAdicValuation x
    · let y := x + 2 ^ (twoAdicValuation x + 1)
      obtain ⟨d, a, hd, _, h, _⟩ := word_columns hβ hq (W := (⊤ : Submodule k A)) le_top
        (fun _ => Submodule.mem_top) n hF y y (by simp) (fun _ _ => Iff.rfl)
      have hs : dyadicShift γ (single x 1) = single y (γ (twoAdicValuation x)) := by
        simp [dyadicShift, hx, y]
      rw [hs, F.apply_single, h, op_smul_single]
      exact dyadicShift_eq_zero hγ he hx (hd.trans_lt hr) _
    · simp [dyadicShift, hγ _ (lt_of_not_ge he)]
  · simp [dyadicShift, hx]

theorem columnGenerators_finite (β : ℕ → A) : (columnGenerators β).Finite := by
  simp [columnGenerators, envelopeGenerators]

theorem columnGenerators_one_le (β : ℕ → A) :
    1 ≤ span k (columnGenerators β) :=
  Submodule.one_le.mpr (subset_span (Set.mem_insert _ _))

theorem columnGenerators_add_le (β γ : ℕ → A) :
    span k (columnGenerators (β + γ)) ≤
      span k (columnGenerators β) ⊔ span k {dyadicShift γ} := by
  have hadd : dyadicShift (β + γ) = dyadicShift β + dyadicShift γ := by
    apply Operator.ext_single
    intro x
    by_cases h : IsShiftClass (twoAdicValuation x) x <;>
      simp [dyadicShift, h, single_add]
  refine span_le.mpr fun F hF => ?_
  simp only [columnGenerators, envelopeGenerators, Set.mem_insert_iff, Set.mem_singleton_iff] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact mem_sup_left (subset_span (by simp [columnGenerators]))
  · exact mem_sup_left (subset_span (by simp [columnGenerators, envelopeGenerators]))
  · exact mem_sup_left (subset_span (by simp [columnGenerators, envelopeGenerators]))
  · exact mem_sup_left (subset_span (by simp [columnGenerators, envelopeGenerators]))
  · rw [hadd]
    exact add_mem (mem_sup_left (subset_span (by simp [columnGenerators, envelopeGenerators])))
      (mem_sup_right (subset_span (Set.mem_singleton _)))

end

end B0187
