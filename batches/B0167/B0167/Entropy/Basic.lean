module

public import B0167.Statements.Main
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

namespace B0167

open Finset Real

noncomputable section

variable {Ω : Type} [Fintype Ω]

theorem sub_le_mul_log_div {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b = 0 → a = 0) :
    a - b ≤ a * log (a / b) := by
  rcases ha.eq_or_lt with h0 | hpos
  · rw [← h0]
    simp [hb]
  · have hbpos : 0 < b := lt_of_le_of_ne hb fun h => hpos.ne' (hab h.symm)
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hpos hbpos)
    rw [inv_div] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hpos.le
    rwa [mul_sub, mul_one, mul_div_cancel₀ _ hpos.ne'] at h2

theorem relEntropy_nonneg {ν μ : Ω → ℝ} (hν : IsLaw ν) (hμ : IsLaw μ)
    (hac : ∀ ω, μ ω = 0 → ν ω = 0) : 0 ≤ relEntropy ν μ := by
  have h := Finset.sum_le_sum fun ω (_ : ω ∈ univ) =>
    sub_le_mul_log_div (hν.1 ω) (hμ.1 ω) (hac ω)
  rw [Finset.sum_sub_distrib, hν.2, hμ.2, sub_self] at h
  exact h

theorem sum_mul_log_le_relEntropy_add {ν μ h : Ω → ℝ} (hν : IsLaw ν) (hμ : IsLaw μ)
    (hh : ∀ ω, 0 ≤ h ω) (hpos : ∀ ω, 0 < ν ω → 0 < h ω ∧ 0 < μ ω) :
    ∑ ω, ν ω * log (h ω) ≤ relEntropy ν μ + log (∑ ω, μ ω * h ω) := by
  obtain ⟨ω₀, hω₀⟩ : ∃ ω, 0 < ν ω := by
    by_contra hne
    simp only [not_exists, not_lt] at hne
    have : ∑ ω, ν ω = 0 :=
      Finset.sum_eq_zero fun ω _ => le_antisymm (hne ω) (hν.1 ω)
    rw [hν.2] at this
    exact one_ne_zero this
  set Z := ∑ ω, μ ω * h ω with hZ
  have hZpos : 0 < Z := by
    have hle : μ ω₀ * h ω₀ ≤ Z :=
      Finset.single_le_sum (f := fun ω => μ ω * h ω)
        (fun ω _ => mul_nonneg (hμ.1 ω) (hh ω)) (mem_univ ω₀)
    have := mul_pos (hpos ω₀ hω₀).2 (hpos ω₀ hω₀).1
    linarith
  set μ' : Ω → ℝ := fun ω => μ ω * h ω / Z with hμ'
  have hμ'law : IsLaw μ' := by
    refine ⟨fun ω => div_nonneg (mul_nonneg (hμ.1 ω) (hh ω)) hZpos.le, ?_⟩
    simp only [hμ']
    rw [← Finset.sum_div, ← hZ, div_self hZpos.ne']
  have hac : ∀ ω, μ' ω = 0 → ν ω = 0 := by
    intro ω h0
    by_contra hne
    have hp := lt_of_le_of_ne (hν.1 ω) (Ne.symm hne)
    have : 0 < μ' ω := div_pos (mul_pos (hpos ω hp).2 (hpos ω hp).1) hZpos
    rw [h0] at this
    exact lt_irrefl 0 this
  have hG := relEntropy_nonneg hν hμ'law hac
  have hterm : ∀ ω, ν ω * log (ν ω / μ' ω) =
      ν ω * log (ν ω / μ ω) - ν ω * log (h ω) + ν ω * log Z := by
    intro ω
    rcases (hν.1 ω).eq_or_lt with h0 | hp
    · rw [← h0]
      ring
    · obtain ⟨hhp, hμp⟩ := hpos ω hp
      simp only [hμ']
      rw [div_div_eq_mul_div, Real.log_div (mul_ne_zero hp.ne' hZpos.ne')
        (mul_ne_zero hμp.ne' hhp.ne'), Real.log_mul hp.ne' hZpos.ne',
        Real.log_mul hμp.ne' hhp.ne', Real.log_div hp.ne' hμp.ne']
      ring
  unfold relEntropy at hG ⊢
  rw [Finset.sum_congr rfl fun ω _ => hterm ω, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hν.2, one_mul] at hG
  linarith

end

end B0167
