module

public import B0202.ThresholdIntegral
public import B0202.Statements.Main

@[expose] public section

namespace B0202

noncomputable section

open B0191 Statements
open scoped InnerProductSpace ComplexOrder

variable {d : ℕ} {ι : Type} [Fintype ι]

theorem matrixVector_zero : matrixVector (0 : ComplexMatrix d) = 0 := by
  rw [← matrixVectorMap_apply, map_zero]

theorem commutatorEnergy_zero {κ : Type*} [Fintype κ] (u : κ → ComplexMatrix d) :
    Spectral.commutatorEnergy u 0 = 0 := by
  simp [Spectral.commutatorEnergy, Spectral.hilbertSchmidtSq]

theorem eq_zero_of_matrixVector_sq {X : ComplexMatrix d} (h : ‖matrixVector X‖ ^ 2 = 0) :
    X = 0 := by
  apply matrixVector_injective
  rw [matrixVector_zero]
  exact norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h)

theorem trace_sub_abs_le {f p : ComplexMatrix d} (hf : star f = f) (hf' : f * f = f)
    (hp : star p = p) (hp' : p * p = p) :
    |‖matrixVector f‖ ^ 2 - ‖matrixVector p‖ ^ 2| ≤ ‖matrixVector (f - p)‖ ^ 2 := by
  have h₃ := projection_sq_sub_le hp hp' hf hf'
  rw [matrixVector_sub, norm_sub_rev, ← matrixVector_sub] at h₃
  exact abs_le.mpr ⟨by linarith only [h₃], projection_sq_sub_le hf hf' hp hp'⟩

theorem hasImprovement_of_orthogonal_bound [Nonempty ι] (u : ι → UnitaryMatrix d) (hd : 0 < d)
    {κ α ε η : ℝ} (hκ : 0 < κ) (hα : 0 < α) (hη : 0 < η) {m : ℕ}
    (hm : 1 / (2 * α ^ 2 * (η / (8 + 4 * η)) ^ 3) < 2 * m + 1)
    (h : ∀ (ι' : Type) [Fintype ι'] (p : ι' → ComplexMatrix d), IsOrthogonalFamily p →
      ∑ i, (κ * (⟪matrixVector (p i), matrixVector (p i) -
        matrixVector ((matrixLazyAverage u ^ m) (p i))⟫_ℂ).re -
          Spectral.commutatorEnergy (fun j => (u j).val) (p i)) ≤ α * η / 8 * ε) :
    HasImprovement u κ α ε (2 + η) := by
  set b := η / (8 + 4 * η) with hbdef
  set β := α * η / 8 with hβdef
  let E := fun x : ComplexMatrix d => Spectral.commutatorEnergy (fun j => (u j).val) x
  let F := fun X : ComplexMatrix d => κ * (⟪matrixVector X, matrixVector X -
    matrixVector ((matrixLazyAverage u ^ m) X)⟫_ℂ).re - E X
  have hβ : 0 < β := by positivity
  have hb : 0 < b := by positivity
  have hb' : 2 * b < 1 := by
    rw [hbdef, ← sub_pos]
    field_simp
    linarith
  have hF0 : F 0 = 0 := by
    simp only [F, E, map_zero, matrixVector_zero, sub_zero, inner_zero_left, Complex.zero_re,
      mul_zero, commutatorEnergy_zero]
  obtain ⟨r, hr, hr', hrb, hh⟩ := exists_joint_projection_bound F (fun _ => (0 : ℝ)) hβ one_pos
    hF0 rfl (c := 0) (fun ι' _ p hp => ⟨h ι' p hp, by simp⟩)
  refine ⟨r, hr, hr', ?_, ?_⟩
  · calc _ ≤ _ := hrb
      _ = ε := by rw [zero_div, add_zero, mul_div_cancel_left₀ ε hβ.ne']
  intro p hp hp' hrp
  have hE0 : 0 ≤ E p := commutatorEnergy_nonneg _ p
  obtain ⟨hF, -⟩ := hh p hp hp' hrp
  by_cases hg : E p ≤ α * ‖matrixVector p‖ ^ 2
  · refine ⟨p, hp, hp', ?_, ?_, hg⟩
    · simp
    · rw [sub_self, matrixVector_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
      exact mul_nonneg (by positivity) hE0
  push Not at hg
  set τ := ‖matrixVector p‖ ^ 2 with hτdef
  have hτ : 0 < τ := by
    rcases (sq_nonneg ‖matrixVector p‖).lt_or_eq with h₀ | h₀
    · exact h₀
    · have hp0 := eq_zero_of_matrixVector_sq h₀.symm
      have : E p = 0 := by simp only [E, hp0, commutatorEnergy_zero]
      have hτ0 : τ = 0 := by rw [hτdef]; exact h₀.symm
      rw [hτ0, mul_zero, this] at hg
      exact absurd hg (lt_irrefl 0)
  set z := (matrixLazyAverage u ^ m) p with hzdef
  obtain ⟨hz, hz', htr⟩ := matrixLazyAverage_pow_projection u hd m hp hp'
  rw [← hzdef] at hz hz' htr
  have hEz := commutatorEnergy_pow_le u m p
  rw [← hzdef] at hEz
  have hτp : τ = p.trace.re / d := matrixVector_projection_sq hp hp'
  have hτz : z.trace.re / d = τ := by rw [htr, hτp]
  have hinner : (⟪matrixVector p, matrixVector p - matrixVector z⟫_ℂ).re =
      τ - (z * p).trace.re / d := by
    rw [inner_sub_right, Complex.sub_re, re_inner_self, matrixVector_inner, hp,
      Complex.div_natCast_re, Matrix.trace_mul_comm]
  set A := 2 * (E p + β * τ) / κ with hAdef
  have hA : 0 < A := by positivity
  have hD : τ + (z.trace.re - 2 * (z * p).trace.re) / d ≤ A := by
    have hF' : κ * (τ - (z * p).trace.re / d) - E p ≤ β * τ := by
      rw [← hinner]
      exact hF
    rw [hAdef, le_div_iff₀ hκ]
    have e : (z.trace.re - 2 * (z * p).trace.re) / d =
        z.trace.re / d - 2 * ((z * p).trace.re / d) := by ring
    rw [e, hτz]
    nlinarith
  have hEs : Real.sqrt (z.trace.re / d / (2 * b) * E z) < α * b * τ := by
    rw [Real.sqrt_lt' (by positivity), hτz]
    have hm' : 1 < 2 * α ^ 2 * b ^ 3 * (2 * m + 1) := by
      have h0 : 0 < 2 * α ^ 2 * b ^ 3 := by positivity
      rw [div_lt_iff₀ h0] at hm
      linarith
    have hEz' : E z ≤ τ / (2 * m + 1) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    calc τ / (2 * b) * E z ≤ τ / (2 * b) * (τ / (2 * m + 1)) :=
          mul_le_mul_of_nonneg_left hEz' (by positivity)
      _ = τ ^ 2 / (2 * b * (2 * m + 1)) := by field_simp
      _ < (α * b * τ) ^ 2 := by
          rw [div_lt_iff₀ (by positivity)]
          have hτ2 : 0 < τ ^ 2 := by positivity
          nlinarith [mul_lt_mul_of_pos_left hm' hτ2]
  obtain ⟨f, hf, hf', hdist, henergy⟩ := exists_spectralProjection_le
    (u := fun j => (u j).val) (fun j => (u j).property) hz hz' hb hb' hA hα hτ hD hEs
  refine ⟨f, hf, hf', trace_sub_abs_le hf hf' hp hp', ?_, henergy⟩
  have h1b : 1 - 2 * b = (4 + η) / (4 + 2 * η) := by
    rw [hbdef]
    field_simp
    ring
  have hβτ : β * τ ≤ η / 8 * E p := by
    rw [hβdef]
    nlinarith
  calc κ * ‖matrixVector (f - p)‖ ^ 2 ≤ κ * (A / (1 - 2 * b)) :=
        mul_le_mul_of_nonneg_left hdist hκ.le
    _ = 2 * (E p + β * τ) / (1 - 2 * b) := by
        rw [hAdef]
        field_simp
    _ ≤ (2 + η) * E p := by
        rw [div_le_iff₀ (by linarith), h1b]
        rw [mul_div_assoc']
        rw [le_div_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_right hβτ (by positivity : (0 : ℝ) ≤ 4 + 2 * η),
          mul_nonneg hE0 (by positivity : (0 : ℝ) ≤ η + η ^ 2 / 2)]

end

end B0202
