module

public import SelbergOrthogonality.OffLine.Signed
public import SelbergOrthogonality.Interpolation.SignShort

@[expose] public section

noncomputable section

open Finset Real

namespace Selberg.MainFinish

open Selberg.Interpolation

theorem dyadic_sum (g : ℕ → ℂ) (K : ℕ) :
    ∑ m ∈ range (2 ^ K), g m = g 0 + ∑ l ∈ range K, ∑ m ∈ Ico (2 ^ l) (2 * 2 ^ l), g m := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ K)), ih,
      Finset.sum_range_succ, add_assoc, pow_succ', mul_comm 2 (2 ^ K)]

theorem window_eq_zero {ψ : ℝ → ℝ} (hsupp : Function.support ψ ⊆ Set.Ioo (1 : ℝ) 2) {d β Z x : ℝ}
    (hx : x / Z ∉ Set.Ioo (1 : ℝ) 2) : signedWindow d β ψ Z x = 0 := by
  have : ψ (x / Z) = 0 := by
    by_contra h
    exact hx (hsupp h)
  simp [signedWindow, this]

theorem block_eq (A : ℕ → ℂ) (ψ : ℝ → ℝ) {d : ℕ} {β Z y : ℝ} (hy : 0 < y)
    (l m : ℕ) :
    A m * signedWindow d β ψ Z (m * y) =
      phaseUnit β * phaseCoeff A ψ d ((2 : ℝ) ^ l) ((2 : ℝ) ^ l * y / Z)
        (d * ((2 : ℝ) ^ l * y) ^ (2 / (d : ℝ))) (-1) m := by
  have hM : (0 : ℝ) < 2 ^ l := by positivity
  have hpow : ((2 : ℝ) ^ l * y) ^ (2 / (d : ℝ)) * ((m : ℝ) / 2 ^ l) ^ (2 / (d : ℝ)) =
      ((m : ℝ) * y) ^ (2 / (d : ℝ)) := by
    rw [← mul_rpow (by positivity) (by positivity)]
    congr 1
    field_simp
  have harg : (2 : ℝ) ^ l * y / Z * m / 2 ^ l = m * y / Z := by
    field_simp
  unfold signedWindow phaseCoeff phaseUnit
  rw [harg]
  have hexp : Complex.exp (((-(π * d * ((m : ℝ) * y) ^ (2 / (d : ℝ)) - β)) : ℝ) * Complex.I) =
      Complex.exp ((β : ℂ) * Complex.I) * Complex.exp (Complex.I *
        ((-1 * π * (d * ((2 : ℝ) ^ l * y) ^ (2 / (d : ℝ))) * ((m : ℝ) / 2 ^ l) ^ (2 / (d : ℝ)) :
          ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    have h2 : -1 * π * (d * ((2 : ℝ) ^ l * y) ^ (2 / (d : ℝ))) * ((m : ℝ) / 2 ^ l) ^ (2 / (d : ℝ)) =
        -(π * d * ((m : ℝ) * y) ^ (2 / (d : ℝ))) := by
      rw [← hpow]
      ring
    rw [h2]
    push_cast
    ring
  rw [hexp]
  ring

theorem S_osc_bound {A : ℕ → ℂ} {ψ : ℝ → ℝ} (hsupp : Function.support ψ ⊆ Set.Ioo (1 : ℝ) 2)
    {d : ℕ} {C s β Z y : ℝ} (hC : 0 ≤ C) (hs : 0 ≤ s) (hZ : 0 < Z) (hy : 0 < y)
    (hphase : ∀ l : ℕ, Z < 2 * (2 : ℝ) ^ l * y → (2 : ℝ) ^ l * y < 2 * Z →
      ‖∑ n ∈ Ico (2 ^ l) (2 * 2 ^ l), phaseCoeff A ψ d ((2 : ℝ) ^ l) ((2 : ℝ) ^ l * y / Z)
        (d * ((2 : ℝ) ^ l * y) ^ (2 / (d : ℝ))) (-1) n‖ ≤ C * ((2 : ℝ) ^ l) ^ s) :
    ‖∑' m : ℕ, A m * signedWindow d β ψ Z (m * y)‖ ≤ 2 * C * (2 * Z / y) ^ s := by
  set g : ℕ → ℂ := fun m => A m * signedWindow d β ψ Z (m * y) with hg
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (2 * Z / y) (by norm_num : (1 : ℝ) < 2)
  have hKy : 2 * Z ≤ (2 : ℝ) ^ K * y := by
    rw [div_lt_iff₀ hy] at hK
    exact hK.le
  have hzero : ∀ m ∉ range (2 ^ K), g m = 0 := by
    intro m hm
    rw [Finset.mem_range, not_lt] at hm
    have hm' : (2 : ℝ) ^ K ≤ m := by exact_mod_cast hm
    simp only [hg]
    rw [window_eq_zero hsupp, mul_zero]
    intro h
    have := h.2
    rw [div_lt_iff₀ hZ] at this
    nlinarith
  have hg0 : g 0 = 0 := by
    simp only [hg]
    rw [window_eq_zero hsupp, mul_zero]
    simp
  set cond : ℕ → Prop := fun l => Z < 2 * (2 : ℝ) ^ l * y ∧ (2 : ℝ) ^ l * y < 2 * Z with hcond
  set B := C * (2 * Z / y) ^ s
  have hblock : ∀ l, ‖∑ m ∈ Ico (2 ^ l) (2 * 2 ^ l), g m‖ ≤ if cond l then B else 0 := by
    intro l
    split_ifs with hc
    · have heq : ∑ m ∈ Ico (2 ^ l) (2 * 2 ^ l), g m = phaseUnit β *
          ∑ n ∈ Ico (2 ^ l) (2 * 2 ^ l), phaseCoeff A ψ d ((2 : ℝ) ^ l) ((2 : ℝ) ^ l * y / Z)
            (d * ((2 : ℝ) ^ l * y) ^ (2 / (d : ℝ))) (-1) n := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => block_eq A ψ hy l m
      rw [heq, norm_mul, phaseUnit_norm, one_mul]
      refine (hphase l hc.1 hc.2).trans (mul_le_mul_of_nonneg_left ?_ hC)
      refine rpow_le_rpow (by positivity) ?_ hs
      rw [le_div_iff₀ hy]
      exact hc.2.le
    · rw [norm_le_zero_iff]
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [Finset.mem_Ico] at hm
      have h1 : (2 : ℝ) ^ l ≤ m := by exact_mod_cast hm.1
      have h2 : (m : ℝ) < 2 * 2 ^ l := by exact_mod_cast hm.2
      simp only [hg]
      rw [window_eq_zero hsupp, mul_zero]
      intro hmem
      apply hc
      obtain ⟨hm1, hm2⟩ := hmem
      rw [lt_div_iff₀ hZ, one_mul] at hm1
      rw [div_lt_iff₀ hZ] at hm2
      constructor <;> nlinarith
  have hcard : ((range K).filter cond).card ≤ 2 := by
    rcases Finset.eq_empty_or_nonempty ((range K).filter cond) with h | h
    · rw [h]
      simp
    · set l₀ := ((range K).filter cond).min' h
      have hl₀ : cond l₀ := (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
      have hsub : (range K).filter cond ⊆ Icc l₀ (l₀ + 1) := by
        intro l hl
        rw [Finset.mem_Icc]
        refine ⟨Finset.min'_le _ _ hl, ?_⟩
        have hcl := (Finset.mem_filter.mp hl).2
        have hlt : (2 : ℝ) ^ l < 2 ^ (l₀ + 2) := by
          rw [pow_add]
          have := hcl.2
          have := hl₀.1
          nlinarith
        have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlt
        omega
      refine (Finset.card_le_card hsub).trans ?_
      rw [Nat.card_Icc]
      omega
  rw [tsum_eq_sum hzero, dyadic_sum, hg0, zero_add]
  have hB : 0 ≤ B := by positivity
  calc ‖∑ l ∈ range K, ∑ m ∈ Ico (2 ^ l) (2 * 2 ^ l), g m‖
      ≤ ∑ l ∈ range K, ‖∑ m ∈ Ico (2 ^ l) (2 * 2 ^ l), g m‖ := norm_sum_le _ _
    _ ≤ ∑ l ∈ range K, if cond l then B else 0 := Finset.sum_le_sum fun l _ => hblock l
    _ = ((range K).filter cond).card * B := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * B := by
        refine mul_le_mul_of_nonneg_right ?_ hB
        exact_mod_cast hcard
    _ = 2 * C * (2 * Z / y) ^ s := by ring

end Selberg.MainFinish
