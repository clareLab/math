module

public import B0173.Comparison.BoundedField
public import B0173.Comparison.PathEnergy
public import B0173.Statements.Main

@[expose] public section

namespace B0173

open Finset Matrix B0118 B0167

variable {n : ℕ}

theorem fieldComparison_exp {K : ℝ} (hK : 1 ≤ K) (s : Fin n → ℝ)
    (hs : ∀ i, 1 ≤ s i ∧ s i ≤ K) :
    FieldComparison s (146 * 2 ^ ⌈16 * K ^ 2 * Real.log K⌉₊ * K ^ 4) := by
  rcases eq_or_lt_of_le hK with h1 | h1
  · subst K
    have e : s = fun _ => 1 := funext fun i => le_antisymm (hs i).2 (hs i).1
    rw [e]
    simpa using (fieldComparison_one (n := n))
  let N := ⌈16 * K ^ 2 * Real.log K⌉₊
  have hL : 0 < Real.log K := Real.log_pos h1
  have hN : 16 * K ^ 2 * Real.log K ≤ (N : ℝ) := Nat.le_ceil _
  have hn : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN
  have hpos : ∀ x, 0 < s x := fun x => by linarith [(hs x).1]
  have hlog : ∀ x, Real.log (s x) ≤ Real.log K :=
    fun x => Real.log_le_log (hpos x) (hs x).2
  have hf : ∀ m, m ≤ N → ∀ x, 1 ≤ fieldPower s N m x ∧ fieldPower s N m x ≤ K := by
    intro m hm x
    have hm' : (m : ℝ) ≤ N := by exact_mod_cast hm
    have hx := Real.log_nonneg (hs x).1
    refine ⟨Real.one_le_exp (div_nonneg (mul_nonneg (Nat.cast_nonneg m) hx) hn.le), ?_⟩
    refine le_trans (b := Real.exp (Real.log K)) (Real.exp_le_exp.mpr ?_)
      (Real.exp_log (by linarith : 0 < K)).le
    rw [div_le_iff₀ hn, mul_comm (Real.log K)]
    exact mul_le_mul hm' (hlog x) hx hn.le
  let p := fun x : Fin n => Real.exp (-(2 * Real.log (s x) / N))
  let r := Real.exp (-(2 * Real.log K / N))
  have hr : 0 < r := Real.exp_pos _
  have hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1 := by
    intro x
    refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr ?_⟩
    exact neg_nonpos.mpr (div_nonneg (mul_nonneg zero_le_two (Real.log_nonneg (hs x).1)) hn.le)
  have hpt : ∀ x, p x * fieldPower s N 1 x ^ 2 = 1 := by
    intro x
    unfold p fieldPower
    rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]
    congr 1
    push_cast
    ring
  have hpr : ∀ x, r ≤ p x := fun x => Real.exp_le_exp.mpr (neg_le_neg
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hlog x) zero_le_two) hn.le))
  have hq : ∀ x, 1 - p x ≤ 1 / (4 * (2 * K ^ 2)) := by
    intro x
    have he : -(2 * Real.log K / N) + 1 ≤ r := Real.add_one_le_exp _
    have hd : 2 * Real.log K / N ≤ 1 / (4 * (2 * K ^ 2)) := by
      rw [div_le_div_iff₀ hn (by positivity)]
      linarith
    linarith [hpr x]
  have key : ∀ m, m ≤ N → FieldComparison (fieldPower s N m) (146 * (2 / r ^ 2) ^ m) := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [fieldPower_zero, pow_zero, mul_one]
      exact fieldComparison_one
    | succ m ih =>
      intro hm
      have hstep := fieldComparison_mul (ih (Nat.le_of_succ_le hm)) (by positivity) hK
        (fun x => by rw [← fieldPower_succ]; exact hf (m + 1) hm x) hp hpt hr hpr hq
      rw [← fieldPower_succ] at hstep
      refine hstep.mono (le_of_eq ?_)
      rw [pow_succ]
      ring
  have hfin := key N le_rfl
  rw [fieldPower_self hpos hn] at hfin
  have hrN : r ^ N = (K ^ 2)⁻¹ := by
    unfold r
    rw [← Real.exp_nat_mul, mul_neg, ← mul_div_assoc, mul_div_cancel_left₀ _ hn.ne',
      Real.exp_neg,
      two_mul, Real.exp_add, Real.exp_log (by linarith : 0 < K), sq]
  refine hfin.mono (le_of_eq ?_)
  rw [div_pow, ← pow_mul, mul_comm 2 N, pow_mul, hrN, inv_pow, div_inv_eq_mul]
  unfold N
  ring

theorem exchangeEnergyBounds : Statements.ExchangeEnergyBounds := by
  have normalized : ∀ K : ℝ, 1 ≤ K → ∀ (n : ℕ) (s : Fin n → ℝ),
      (∀ i, 1 ≤ s i ∧ s i ≤ K) →
    ∀ ψ : (Fin n → Fin 2) → ℂ,
      (∀ u w : Matrix (Fin n) (Fin n) ℝ, IsWeight u → IsWeight w →
        (laplacian w - laplacian u).PosSemidef →
          ∑ i, ∑ j, (if i < j then u i j * biasedEnergy s ψ i j else 0) ≤
            146 * 2 ^ ⌈16 * K ^ 2 * Real.log K⌉₊ * K ^ 4 *
              ∑ i, ∑ j, (if i < j then w i j * biasedEnergy s ψ i j else 0)) ∧
      (∀ (v : ℕ → Fin n) (h m : ℕ), h ≤ 2 ^ m →
        biasedEnergy s ψ (v 0) (v h) ≤
          (2 * K ^ 2) ^ m * ∑ i ∈ Finset.range h, biasedEnergy s ψ (v i) (v (i + 1))) := by
    intro K hK n s hs ψ
    refine ⟨?_, fun v _ _ hh => biasedEnergy_le_sum_of_length_le_pow hs ψ v hh⟩
    intro u w hu hw huw
    have h := fieldComparison_exp hK s hs u w hu hw
      (dirichletEnergy_le_of_posSemidef hu.1 hw.1 huw) ψ
    have hu2 : ∑ i, ∑ j, u i j * biasedEnergy s ψ i j =
        2 * ∑ i, ∑ j, (if i < j then u i j * biasedEnergy s ψ i j else 0) :=
      sum_sum_eq_two_mul_sum_lt _
        (fun i j => show u i j * biasedEnergy s ψ i j = u j i * biasedEnergy s ψ j i by
          rw [hu.1.apply i j, biasedEnergy_comm])
        (fun i => show u i i * biasedEnergy s ψ i i = 0 by rw [hu.2.1 i, zero_mul])
    have hw2 : ∑ i, ∑ j, w i j * biasedEnergy s ψ i j =
        2 * ∑ i, ∑ j, (if i < j then w i j * biasedEnergy s ψ i j else 0) :=
      sum_sum_eq_two_mul_sum_lt _
        (fun i j => show w i j * biasedEnergy s ψ i j = w j i * biasedEnergy s ψ j i by
          rw [hw.1.apply i j, biasedEnergy_comm])
        (fun i => show w i i * biasedEnergy s ψ i i = 0 by rw [hw.2.1 i, zero_mul])
    unfold weightedPairSum at h
    rw [hu2, hw2] at h
    linarith
  intro K hK a ha n s hs ψ
  let t := fun i => s i / a
  have ht : ∀ i, 1 ≤ t i ∧ t i ≤ K := fun i =>
    ⟨(one_le_div ha).2 (hs i).1, (div_le_iff₀ ha).2 (by rw [mul_comm]; exact (hs i).2)⟩
  have h := normalized K hK n t ht (fun c => (a : ℂ) * ψ c)
  have he : biasedEnergy t (fun c => (a : ℂ) * ψ c) = biasedEnergy s ψ := by
    funext i j
    have eq : ∀ i c, (t i : ℂ) * ((a : ℂ) * ψ c) = (s i : ℂ) * ψ c := by
      intro i c
      rw [← mul_assoc, ← Complex.ofReal_mul, show t i * a = s i from div_mul_cancel₀ _ ha.ne']
    simp only [biasedEnergy, eq]
  rw [he] at h
  exact h

end B0173
