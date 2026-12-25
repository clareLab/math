module

public import B0111.Places
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Complex.Basic

@[expose] public section

noncomputable section

namespace B0111

open Finset

variable {ι : Type*} [DecidableEq ι]

theorem sum_placesUpTo_sum_range {deg : ι → ℕ} {places : ℕ → Finset ι}
    (hmem : ∀ v d, v ∈ places d ↔ deg v = d) (hpos : ∀ v, 0 < deg v) (f : ι → ℕ → ℂ)
    (u : ℂ) (N : ℕ) :
    ∑ v ∈ placesUpTo places N, ∑ k ∈ range (N / deg v + 1), f v k * (u ^ deg v) ^ k / k =
      ∑ n ∈ range (N + 1),
        (∑ d ∈ n.divisors, ∑ v ∈ places d, (d : ℂ) * f v (n / d)) * u ^ n / n := by
  rw [sum_placesUpTo hmem]
  have hL : ∀ d ∈ range (N + 1),
      ∑ v ∈ places d, ∑ k ∈ range (N / deg v + 1), f v k * (u ^ deg v) ^ k / k =
        ∑ v ∈ places d, ∑ k ∈ range (N / d + 1), f v k * (u ^ d) ^ k / k :=
    fun d _ => sum_congr rfl fun v hv => by rw [(hmem v d).1 hv]
  have hR : ∑ n ∈ range (N + 1),
      (∑ d ∈ n.divisors, ∑ v ∈ places d, (d : ℂ) * f v (n / d)) * u ^ n / n =
        ∑ n ∈ range (N + 1), ∑ d ∈ n.divisors, ∑ v ∈ places d,
          (d : ℂ) * f v (n / d) * u ^ n / n := by
    simp_rw [sum_mul, sum_div]
  rw [sum_congr rfl hL, hR, sum_comm' (t' := range (N + 1))
    (s' := fun d => (range (N + 1)).filter fun n => d ∣ n ∧ n ≠ 0)]
  · refine sum_congr rfl fun d _ => ?_
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have : places 0 = ∅ :=
        eq_empty_of_forall_notMem fun v hv => (hpos v).ne' ((hmem v 0).1 hv)
      simp [this]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_range_succ']
    simp only [Nat.cast_zero, div_zero, add_zero]
    refine sum_nbij' (fun k => d * (k + 1)) (fun n => n / d - 1) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simp only [mem_range] at hk
      simp only [mem_filter, mem_range]
      have h1 : (k + 1) * d ≤ N := (Nat.le_div_iff_mul_le hd).1 hk
      refine ⟨by nlinarith, Dvd.intro _ rfl, by positivity⟩
    · intro n hn
      simp only [mem_filter, mem_range] at hn
      simp only [mem_range]
      have h1 : n / d ≤ N / d := Nat.div_le_div_right (by omega)
      have h2 : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn.2.2) hn.2.1) hd
      omega
    · intro k _
      simp [Nat.mul_div_cancel_left _ hd]
    · intro n hn
      simp only [mem_filter, mem_range] at hn
      have h2 : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn.2.2) hn.2.1) hd
      rw [Nat.sub_add_cancel h2, Nat.mul_div_cancel' hn.2.1]
    · intro k _
      rw [Nat.mul_div_cancel_left _ hd, pow_mul]
      have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
      have hk : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      push_cast at hk ⊢
      field_simp
  · intro n d
    simp only [mem_range, Nat.mem_divisors, mem_filter]
    constructor
    · rintro ⟨hn, hdn, hn0⟩
      exact ⟨⟨hn, hdn, hn0⟩, lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdn) hn⟩
    · rintro ⟨⟨hn, hdn, hn0⟩, -⟩
      exact ⟨hn, hdn, hn0⟩

end B0111
