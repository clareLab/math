module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace B0166

open Polynomial

variable {F : Type*} [Field F] [IsAlgClosed F]

omit [IsAlgClosed F] in
theorem finite_roots_of_unity {n : ℕ} (hn : 0 < n) : {ζ : F | ζ ^ n = 1}.Finite := by
  have hp : (X ^ n - 1 : F[X]) ≠ 0 := X_pow_sub_C_ne_zero hn 1
  refine (finite_setOfPred_isRoot hp).subset fun ζ hζ => ?_
  simp only [Set.mem_ofPred_eq, IsRoot.def, eval_sub, eval_pow, eval_X, eval_one] at hζ ⊢
  rw [hζ, sub_self]

theorem exists_parameter {n : ℕ} (hn : 3 ≤ n) :
    ∃ l : F, l ≠ 0 ∧ 1 - l ≠ 0 ∧ l ^ (n - 1) ≠ l ∧
      ∀ ζ η : F, ζ ^ n = 1 → η ^ n = 1 → ζ ≠ η → l * ζ + (1 - l) * η ≠ 1 := by
  have hR := finite_roots_of_unity (F := F) (n := n) (by omega)
  have hq : (X ^ (n - 1) - X : F[X]) ≠ 0 := by
    intro h
    have := congrArg (fun p => p.coeff (n - 1)) h
    have h1 : (1 : ℕ) ≠ n - 1 := by omega
    simp [coeff_X, coeff_X_pow, h1] at this
  have hbad : (({0, 1} : Set F) ∪ {l : F | l ^ (n - 1) = l} ∪
      (fun p : F × F => (1 - p.2) / (p.1 - p.2)) '' ({ζ : F | ζ ^ n = 1} ×ˢ
        {ζ : F | ζ ^ n = 1})).Finite := by
    refine ((Set.toFinite _).union ((finite_setOfPred_isRoot hq).subset fun l hl => ?_)).union
      ((hR.prod hR).image _)
    simp only [Set.mem_ofPred_eq, IsRoot.def, eval_sub, eval_pow, eval_X] at hl ⊢
    rw [hl, sub_self]
  obtain ⟨l, hl⟩ := hbad.infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, not_or, not_exists, not_and, Prod.exists]
    at hl
  obtain ⟨⟨⟨hl0, hl1⟩, hl2⟩, hl3⟩ := hl
  refine ⟨l, hl0, sub_ne_zero.mpr (Ne.symm hl1), hl2, fun ζ η hζ hη hne h => ?_⟩
  exact hl3 ζ η ⟨hζ, hη⟩ (by
    rw [div_eq_iff (sub_ne_zero.mpr hne)]
    linear_combination -h)

theorem exists_power_pair {n : ℕ} (hn : 3 ≤ n) (hnF : (n : F) ≠ 0) {l : F} (_hl0 : l ≠ 0)
    (_hl1 : 1 - l ≠ 0) (hl2 : l ^ (n - 1) ≠ l)
    (hl3 : ∀ ζ η : F, ζ ^ n = 1 → η ^ n = 1 → ζ ≠ η → l * ζ + (1 - l) * η ≠ 1) (a b : F) :
    ∃ x y : F, (x ≠ 0 ∨ y ≠ 0) ∧ x ^ n - (l * x + (1 - l) * y) ^ n = a ∧
      y ^ n - (l * x + (1 - l) * y) ^ n = b := by
  by_cases hab : a = 0 ∧ b = 0
  · refine ⟨1, 1, Or.inl one_ne_zero, ?_, ?_⟩ <;> simp [hab.1, hab.2]
  let f : F[X] := C b * (X + C 1) ^ n - C a * X ^ n + C (a - b) * (X + C l) ^ n
  have hcoeff : ∀ k, k ≠ n → f.coeff k =
      (b * 1 ^ (n - k) + (a - b) * l ^ (n - k)) * (n.choose k : F) := by
    intro k hk
    simp only [f, coeff_add, coeff_sub, coeff_C_mul, coeff_X_add_C_pow, coeff_X_pow,
      ite_eq_right hk]
    ring
  have hdeg : f.degree ≠ 0 := by
    intro h0
    obtain ⟨c, hc⟩ : ∃ c, f = C c := ⟨_, eq_C_of_degree_eq_zero h0⟩
    have h1 := hcoeff (n - 1) (by omega)
    have h2 := hcoeff 1 (by omega)
    rw [hc, coeff_C, ite_eq_right (by omega)] at h1 h2
    rw [show n - (n - 1) = 1 by omega, Nat.choose_symm (by omega), Nat.choose_one_right] at h1
    rw [Nat.choose_one_right] at h2
    have e1 : b + (a - b) * l = 0 := by
      have := h1.symm
      rw [mul_eq_zero] at this
      rcases this with h | h
      · simpa using h
      · exact absurd h hnF
    have e2 : b + (a - b) * l ^ (n - 1) = 0 := by
      have := h2.symm
      rw [mul_eq_zero] at this
      rcases this with h | h
      · simpa using h
      · exact absurd h hnF
    have e3 : (a - b) * (l ^ (n - 1) - l) = 0 := by linear_combination e2 - e1
    rcases mul_eq_zero.mp e3 with h | h
    · have hab' : a = b := sub_eq_zero.mp h
      rw [hab', sub_self, zero_mul, add_zero] at e1
      exact hab ⟨hab'.trans e1, e1⟩
    · exact hl2 (sub_eq_zero.mp h)
  obtain ⟨y₀, hy₀⟩ := IsAlgClosed.exists_root f hdeg
  set x₀ := y₀ + 1
  have ht : l * x₀ + (1 - l) * y₀ = y₀ + l := by simp only [x₀]; ring
  set P := x₀ ^ n - (y₀ + l) ^ n
  set Q := y₀ ^ n - (y₀ + l) ^ n
  have hPQ : b * P = a * Q := by
    have := hy₀
    simp only [IsRoot.def, f, eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X] at this
    simp only [P, Q, x₀]
    linear_combination this
  have hPQ0 : P ≠ 0 ∨ Q ≠ 0 := by
    by_contra h
    push Not at h
    have hx : x₀ ^ n = (y₀ + l) ^ n := sub_eq_zero.mp h.1
    have hy : y₀ ^ n = (y₀ + l) ^ n := sub_eq_zero.mp h.2
    by_cases ht0 : y₀ + l = 0
    · rw [ht0, zero_pow (by omega)] at hx hy
      have := pow_eq_zero_iff (by omega) |>.mp hx
      have := pow_eq_zero_iff (by omega) |>.mp hy
      simp only [x₀] at *
      have h1 : (1 : F) = 0 := by linear_combination ‹y₀ + 1 = 0› - ‹y₀ = 0›
      exact one_ne_zero h1
    · apply hl3 (x₀ / (y₀ + l)) (y₀ / (y₀ + l))
      · rw [div_pow, hx, div_self (pow_ne_zero _ ht0)]
      · rw [div_pow, hy, div_self (pow_ne_zero _ ht0)]
      · intro he
        rw [div_left_inj₀ ht0] at he
        simp only [x₀] at he
        exact one_ne_zero (by linear_combination he)
      · rw [← ht] at ht0 ⊢
        field_simp
  obtain ⟨κ, hκ0, hκ⟩ : ∃ κ : F, κ ≠ 0 ∧ P = κ * a ∧ Q = κ * b := by
    by_cases ha : a = 0
    · have hb : b ≠ 0 := fun hb => hab ⟨ha, hb⟩
      have hP : P = 0 := by
        rw [ha, zero_mul] at hPQ
        exact (mul_eq_zero.mp hPQ).resolve_left hb
      have hQ : Q ≠ 0 := hPQ0.resolve_left (not_not.mpr hP)
      refine ⟨Q / b, div_ne_zero hQ hb, by rw [hP, ha, mul_zero], (div_mul_cancel₀ Q hb).symm⟩
    · refine ⟨P / a, ?_, (div_mul_cancel₀ P ha).symm, ?_⟩
      · intro h0
        rw [div_eq_zero_iff] at h0
        rcases h0 with hP | ha'
        · rw [hP, mul_zero] at hPQ
          exact hPQ0.elim (fun h => h hP)
            (fun hQ => hQ ((mul_eq_zero.mp hPQ.symm).resolve_left ha))
        · exact ha ha'
      · rw [div_mul_eq_mul_div, eq_div_iff ha]
        linear_combination -hPQ
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq κ⁻¹ (by omega : 0 < n)
  have hρ0 : ρ ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hρ
    exact inv_ne_zero hκ0 hρ.symm
  refine ⟨ρ * x₀, ρ * y₀, ?_, ?_, ?_⟩
  · by_cases hy : y₀ = 0
    · left
      simp [x₀, hy, hρ0]
    · right
      exact mul_ne_zero hρ0 hy
  · have e : l * (ρ * x₀) + (1 - l) * (ρ * y₀) = ρ * (y₀ + l) := by rw [← ht]; ring
    rw [e, mul_pow, mul_pow, ← mul_sub, hρ, show x₀ ^ n - (y₀ + l) ^ n = P from rfl, hκ.1,
      ← mul_assoc, inv_mul_cancel₀ hκ0, one_mul]
  · have e : l * (ρ * x₀) + (1 - l) * (ρ * y₀) = ρ * (y₀ + l) := by rw [← ht]; ring
    rw [e, mul_pow, mul_pow, ← mul_sub, hρ, show y₀ ^ n - (y₀ + l) ^ n = Q from rfl, hκ.2,
      ← mul_assoc, inv_mul_cancel₀ hκ0, one_mul]

end B0166
