module

public import B0184.Extraction.Estimate
public import B0184.Cost.Equality

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Filter Topology Classical

theorem entropyModulus_small (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t, 0 ≤ t → t < δ → entropyModulus d t < ε := by
  have hc := (continuous_entropyModulus d).continuousAt (x := 0)
  rw [Metric.continuousAt_iff] at hc
  obtain ⟨δ, hδ, h⟩ := hc ε hε
  refine ⟨δ, hδ, fun t ht htd => ?_⟩
  have h1 := h (x := t) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg ht]; exact htd)
  rw [entropyModulus_zero, Real.dist_eq, sub_zero] at h1
  exact (le_abs_self _).trans_lt h1

theorem one_le_roundFactor (d : ℕ) {η : ℝ} (hη : 0 < η) (τ : ℝ) : 1 ≤ roundFactor d η τ := by
  unfold roundFactor
  have hL : 0 ≤ log (d : ℝ) := Real.log_natCast_nonneg _
  have h1 : 0 ≤ 3 * log (d : ℝ) / η := div_nonneg (mul_nonneg (by norm_num) hL) hη.le
  have h2 : 0 ≤ log (((1 + ⌈(d : ℝ) / τ⌉₊) ^ d : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have h3 : 0 ≤ (1 + (1 + 3 * log (d : ℝ) / η)) *
      log (((1 + ⌈(d : ℝ) / τ⌉₊) ^ d : ℕ) : ℝ) / η :=
    div_nonneg (mul_nonneg (by linarith) h2) hη.le
  linarith

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B}

theorem T_lt_of_rate_lt (hP : IsLaw P) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∀ n : ℕ, 0 < n → rate P n < c → T P < ε := by
  obtain ⟨τ, hτ, hfτ⟩ := entropyModulus_small (cellCount P) (ε := ε / 16) (by positivity)
  have hτ' : entropyModulus (cellCount P) (τ / 2) < ε / 16 :=
    hfτ _ (by positivity) (by linarith)
  obtain ⟨δ, hδ, hfδ⟩ := entropyModulus_small (cellCount P) (ε := ε / 24) (by positivity)
  have hK := one_le_roundFactor (cellCount P) (η := ε / 8) (by positivity) (τ / 2)
  have hK0 : 0 < roundFactor (cellCount P) (ε / 8) (τ / 2) := by linarith
  let s : ℕ := ⌈8 * log (cellCount P : ℝ) / ε⌉₊ + 1
  have hs : 0 < s := Nat.succ_pos _
  refine ⟨2 * δ ^ 2 / roundFactor (cellCount P) (ε / 8) (τ / 2) ^ s, by positivity,
    fun n hn hr => ?_⟩
  have := nonempty_extension (isLaw_power hP n)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [rate, div_lt_iff₀ hn0] at hr
  obtain ⟨r, hr'⟩ := exists_costT_lt (P := power P n) (sub_pos.mpr hr)
  have hc : r.costT < 2 * δ ^ 2 / roundFactor (cellCount P) (ε / 8) (τ / 2) ^ s * n := by
    linarith
  have hsq : √(roundFactor (cellCount P) (ε / 8) (τ / 2) ^ s * r.costT / (2 * n)) < δ := by
    rw [Real.sqrt_lt' hδ, div_lt_iff₀ (by positivity)]
    have hp : 0 < roundFactor (cellCount P) (ε / 8) (τ / 2) ^ s := by positivity
    have he : roundFactor (cellCount P) (ε / 8) (τ / 2) ^ s *
        (2 * δ ^ 2 / roundFactor (cellCount P) (ε / 8) (τ / 2) ^ s * n) = δ ^ 2 * (2 * n) := by
      field_simp
    nlinarith [mul_lt_mul_of_pos_left hc hp]
  have hmain := single_copy_estimate P hP n hn r (ε / 8) (τ / 2) (by positivity)
    (by positivity) s hs
  have h6 := hfδ _ (Real.sqrt_nonneg _) hsq
  have hsx : 8 * log (cellCount P : ℝ) / ε < s := by
    have := Nat.le_ceil (8 * log (cellCount P : ℝ) / ε)
    have e : (s : ℝ) = ⌈8 * log (cellCount P : ℝ) / ε⌉₊ + 1 := by
      simp only [s, Nat.cast_add, Nat.cast_one]
    linarith
  have hls : 2 * log (cellCount P : ℝ) / s < ε / 4 := by
    have hs0 : (0 : ℝ) < s := Nat.cast_pos.mpr hs
    rw [div_lt_iff₀ hε] at hsx
    rw [div_lt_iff₀ hs0]
    nlinarith
  linarith

theorem Tinf_eq_zero_iff (hP : IsLaw P) : Tinf P = 0 ↔ T P = 0 := by
  constructor
  · intro h
    refine le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (T_nonneg P)
    obtain ⟨c, hc, hT⟩ := T_lt_of_rate_lt hP hε
    have hl : Tinf P < c := by rw [h]; exact hc
    unfold Tinf at hl
    obtain ⟨m, hm⟩ := (ciInf_lt_iff (bddBelow_rate P)).mp hl
    rw [zero_add]
    exact hT (m + 1) (Nat.succ_pos m) hm
  · intro h
    exact le_antisymm ((Tinf_le_T P).trans h.le) (Tinf_nonneg P)

end B0184
