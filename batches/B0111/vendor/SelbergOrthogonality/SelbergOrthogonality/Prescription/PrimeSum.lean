module

public import SelbergDefinitions.Statement.Basic
public import Mathlib.NumberTheory.Chebyshev

@[expose] public section

noncomputable section

open Finset Filter Real

namespace Selberg.Prescription

theorem mem_primesTo_aux {x : ℝ} {p : ℕ} :
    p ∈ primesTo x ↔ p.Prime ∧ (p : ℝ) ≤ x := by
  rw [primesTo, mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨_, h⟩, hp⟩
    exact ⟨hp, (Nat.le_floor_iff' hp.ne_zero).mp h⟩
  · rintro ⟨hp, h⟩
    exact ⟨⟨hp.one_lt.le, Nat.le_floor h⟩, hp⟩

theorem mem_window_aux {x y : ℝ} {p : ℕ} :
    p ∈ primesTo y \ primesTo x ↔ p.Prime ∧ x < p ∧ (p : ℝ) ≤ y := by
  rw [Finset.mem_sdiff, mem_primesTo_aux, mem_primesTo_aux]
  exact ⟨fun h => ⟨h.1.1, lt_of_not_ge (fun h' => h.2 ⟨h.1.1, h'⟩), h.1.2⟩,
    fun h => ⟨⟨h.1, h.2.2⟩, fun h' => h.2.1.not_ge h'.2⟩⟩

theorem sum_window_aux (f : ℕ → ℝ) {x y : ℝ} (h : x ≤ y) :
    ∑ p ∈ primesTo y \ primesTo x, f p = ∑ p ∈ primesTo y, f p - ∑ p ∈ primesTo x, f p := by
  have hsub : primesTo x ⊆ primesTo y := by
    intro p hp
    obtain ⟨hp, hpx⟩ := mem_primesTo_aux.mp hp
    exact mem_primesTo_aux.mpr ⟨hp, hpx.trans h⟩
  exact eq_sub_of_add_eq (sum_sdiff hsub)

theorem summable_prime_inv_mul_log :
    Summable (fun p : ℕ => if p.Prime then 1 / ((p : ℝ) * log p) else 0) := by
  let g (p : ℕ) : ℝ := 1 / ((p : ℝ) * log p)
  let H (x : ℝ) : ℝ := ∑ p ∈ primesTo x, g p
  have hnonneg (p : ℕ) : 0 ≤ g p := one_div_nonneg.mpr
    (mul_nonneg (Nat.cast_nonneg p) (log_natCast_nonneg p))
  let D := 2 * log 4 / (log 2)^2
  have hband (j : ℕ) (hj : 0 < j) :
      H ((2:ℝ) ^ (j+1)) - H ((2:ℝ) ^ j) ≤ D / (j:ℝ)^2 := by
    let x : ℝ := (2:ℝ)^j
    have hx : 1 < x := one_lt_pow₀ one_lt_two hj.ne'
    have hxlog : 0 < log x := log_pos hx
    have hxe : (2:ℝ) ^ (j+1) = 2*x := by rw [pow_succ]; exact mul_comm _ _
    change H ((2:ℝ) ^ (j+1)) - H x ≤ _
    rw [hxe]
    simp only [H]
    rw [← sum_window_aux g (by linarith)]
    calc
      ∑ p ∈ (primesTo (2*x) \ primesTo x), g p ≤
          ∑ p ∈ (primesTo (2*x) \ primesTo x), log p * (1 / (x * (log x)^2)) := by
        apply sum_le_sum
        intro p hp
        have hp' := (mem_window_aux.mp hp).2.1
        have hplog : 0 < log (p : ℝ) := log_pos (hx.trans hp')
        have hden : x * (log x)^2 ≤ (p:ℝ) * (log p)^2 := by
          gcongr
        calc
          g p = log p * (1 / ((p:ℝ) * (log p)^2)) := by
            dsimp [g]
            field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (one_div_le_one_div_of_le (by positivity) hden) hplog.le
      _ ≤ Chebyshev.theta (2*x) * (1 / (x * (log x)^2)) := by
        rw [← sum_mul, Chebyshev.theta_eq_sum_Icc]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply sum_le_sum_of_subset_of_nonneg
        · intro p hp
          obtain ⟨hpr, _, hpx⟩ := mem_window_aux.mp hp
          exact mem_filter.mpr ⟨mem_Icc.mpr ⟨p.zero_le, Nat.le_floor hpx⟩, hpr⟩
        · exact fun p _ _ => log_natCast_nonneg p
      _ ≤ (log 4 * (2*x)) * (1 / (x * (log x)^2)) := by
        apply mul_le_mul_of_nonneg_right (Chebyshev.theta_le_log4_mul_x (by positivity))
          (by positivity)
      _ = D / (j:ℝ)^2 := by
        rw [show log x = (j:ℝ) * log 2 by exact log_pow _ _]
        dsimp [D]
        have hj' : 0 < (j:ℝ) := Nat.cast_pos.mpr hj
        field_simp
  have hjterm (j : ℕ) : 0 ≤ D / ((j+1 : ℕ):ℝ)^2 := by positivity
  have hs : Summable (fun j : ℕ => D / ((j+1 : ℕ):ℝ)^2) := by
    have h := ((summable_nat_pow_inv.mpr (by decide : 1 < (2 : ℕ))).mul_left D)
    have h' := (summable_nat_add_iff 1).mpr h
    simpa only [div_eq_mul_inv] using h'
  let C := ∑' j : ℕ, D / ((j+1 : ℕ):ℝ)^2
  have hC (j : ℕ) : H ((2:ℝ)^(j+1)) ≤ H 2 + C := by
    have h := sum_le_sum (s := range j) (fun i _ => hband (i+1) (Nat.succ_pos _))
    have ht := sum_range_sub (fun i : ℕ => H ((2:ℝ) ^ (i+1))) j
    rw [ht, zero_add, pow_one] at h
    exact sub_le_iff_le_add'.mp (h.trans (hs.sum_le_tsum _ (fun i _ => hjterm i)))
  apply summable_of_sum_range_le (c := H 2 + C)
  · intro n
    split <;> first | exact hnonneg n | exact le_rfl
  · intro n
    have hsub : (range n).filter Nat.Prime ⊆ primesTo ((2:ℝ)^(n+1)) := by
      intro p hp
      obtain ⟨hp', hpr⟩ := mem_filter.mp hp
      apply mem_primesTo_aux.mpr
      have hn : p ≤ 2^(n+1) := (mem_range.mp hp').le.trans
        ((Nat.le_succ n).trans (n+1).lt_two_pow_self.le)
      exact ⟨hpr, by exact_mod_cast hn⟩
    rw [← sum_filter]
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hnonneg p)).trans (hC n)

theorem summable_primes_inv_mul_log :
    Summable (fun p : Nat.Primes => 1 / ((p : ℝ) * Real.log p)) := by
  have h := summable_prime_inv_mul_log.comp_injective (Subtype.val_injective (p := Nat.Prime))
  refine h.congr fun p => ?_
  simp only [Function.comp_apply, p.prop, ite_true]

end Selberg.Prescription
