module

public import B0187.Envelope.Generators
public import B0187.Algebra.Growth

@[expose] public section

namespace B0187

noncomputable section

open Module Submodule Finsupp
open scoped Pointwise

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]

def columnGenerators (β : ℕ → A) : Set (Operator A) :=
  insert 1 (envelopeGenerators β)

def SameParity (r : ℤ) (x y : ℤ) : Prop :=
  ∀ d : ℤ, |d| ≤ r → (Even (twoAdicValuation (x + d)) ↔ Even (twoAdicValuation (y + d)))

theorem generator_columns {β : ℕ → A} {m q : ℕ} (hβ : ∀ i ≥ m, β i = 0)
    (hq : m + 2 ≤ q) {W : Submodule k A} (hW : 1 ≤ W) (hb : ∀ i, β i ∈ W)
    {F : Operator A} (hF : F ∈ columnGenerators β) (x y : ℤ)
    (hd : (2 : ℤ) ^ q ∣ y - x)
    (he : Even (twoAdicValuation x) ↔ Even (twoAdicValuation y)) :
    ∃ (d : ℤ) (a : A), |d| ≤ 2 ^ m ∧ a ∈ W ∧
      F (single x 1) = single (x + d) a ∧ F (single y 1) = single (y + d) a := by
  have hw := Submodule.one_le.mp hW
  have h1 : (1 : ℤ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  simp only [columnGenerators, envelopeGenerators, Set.mem_insert_iff, Set.mem_singleton_iff] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, 1, by simp, hw, by simp [one_apply_eq_self], by simp [one_apply_eq_self]⟩
  · exact ⟨1, 1, by simpa, hw, by simp, by simp⟩
  · exact ⟨-1, 1, by simpa, hw, by simp, by simp⟩
  · refine ⟨0, if Even (twoAdicValuation y) then 1 else 0, by simp, ?_,
      by simp [parityProjection, he], by simp [parityProjection]⟩
    split <;> simp [hw]
  · by_cases hx : twoAdicValuation x < m
    · have hxy := twoAdicValuation_eq_of_dvd
        ((pow_dvd_pow (2 : ℤ) (show twoAdicValuation x + 1 ≤ q by omega)).trans hd)
      have hs := isShiftClass_iff_of_dvd
        ((pow_dvd_pow (2 : ℤ) (show twoAdicValuation x + 2 ≤ q by omega)).trans hd)
      refine ⟨2 ^ (twoAdicValuation x + 1),
        if IsShiftClass (twoAdicValuation x) x then β (twoAdicValuation x) else 0, ?_,
        ?_, by simp [dyadicShift], by simp [dyadicShift, hxy, hs]⟩
      · rw [abs_of_nonneg (by positivity)]
        exact pow_le_pow_right₀ (by norm_num) hx
      · split
        · exact hb _
        · exact W.zero_mem
    · have hy : m ≤ twoAdicValuation y := by
        by_contra! h
        have hxy := twoAdicValuation_eq_of_dvd
          ((pow_dvd_pow (2 : ℤ) (show twoAdicValuation y + 1 ≤ q by omega)).trans
            (by simpa using dvd_neg.mpr hd : (2 : ℤ) ^ q ∣ x - y))
        omega
      exact ⟨0, 0, by simp, W.zero_mem, by simp [dyadicShift, hβ _ (le_of_not_gt hx)],
        by simp [dyadicShift, hβ _ hy]⟩

theorem word_columns {β : ℕ → A} {m q : ℕ} (hβ : ∀ i ≥ m, β i = 0)
    (hq : m + 2 ≤ q) {W : Submodule k A} (hW : 1 ≤ W) (hb : ∀ i, β i ∈ W)
    (n : ℕ) {F : Operator A} (hF : F ∈ columnGenerators β ^ n) (x y : ℤ)
    (hd : (2 : ℤ) ^ q ∣ y - x) (he : SameParity (n * 2 ^ m) x y) :
    ∃ (d : ℤ) (a : A), |d| ≤ n * 2 ^ m ∧ a ∈ W ^ n ∧
      F (single x 1) = single (x + d) a ∧ F (single y 1) = single (y + d) a := by
  induction n generalizing F with
  | zero =>
    rw [pow_zero, Set.mem_one] at hF
    subst F
    exact ⟨0, 1, by simp, by rw [pow_zero]; exact Submodule.one_le.mp le_rfl,
      by simp [one_apply_eq_self], by simp [one_apply_eq_self]⟩
  | succ n ih =>
    rw [pow_succ'] at hF
    obtain ⟨G, hG, F, hF, rfl⟩ := hF
    have hl : (n : ℤ) * 2 ^ m ≤ (↑(n + 1 : ℕ) : ℤ) * 2 ^ m :=
      mul_le_mul_of_nonneg_right (by simp) (by positivity)
    obtain ⟨d, a, hd₁, ha, hx, hy⟩ := ih hF (fun e h => he e (h.trans hl))
    obtain ⟨e, b, he₁, hb', hx', hy'⟩ := generator_columns hβ hq hW hb hG
      (x + d) (y + d) (by simpa using hd) (he d (hd₁.trans hl))
    refine ⟨d + e, b * a, ?_, ?_, ?_, ?_⟩
    · rw [Nat.cast_succ, add_mul, one_mul]
      exact (abs_add_le ..).trans (add_le_add hd₁ he₁)
    · rw [pow_succ']
      exact mul_mem_mul hb' ha
    · rw [mul_apply_eq_comp, hx, G.apply_single, hx', op_smul_single, add_assoc]
    · rw [mul_apply_eq_comp, hy, G.apply_single, hy', op_smul_single, add_assoc]

end

end B0187
