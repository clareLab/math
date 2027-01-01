module

public import B0207.Kernel.Lipschitz
public import B0207.Block.TwoSided

@[expose] public section

namespace B0207

noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace

def lTwoNorm (φ : ℝ × ℝ × ℝ → ℝ) : ℝ :=
  Real.sqrt (∫ w, φ w * φ w)

theorem norm_toLTwo_scaledTranslate {r : ℝ} (hr : 0 < r) (x : ℝ × ℝ × ℝ)
    {φ : ℝ × ℝ × ℝ → ℝ} (hφ : IsTestFunction φ) :
    ‖toLTwo (scaledTranslate r x φ)‖ = lTwoNorm φ := by
  rw [lTwoNorm, ← norm_toLTwo_scaledTranslate_sq hr x (memLp_scaledTranslate hr.ne' x hφ),
    Real.sqrt_sq (norm_nonneg _)]

theorem inner_toLTwo_scaledTranslate_self {r : ℝ} (hr : 0 < r) (x : ℝ × ℝ × ℝ)
    {φ χ : ℝ × ℝ × ℝ → ℝ} (hφ : IsTestFunction φ) (hχ : IsTestFunction χ) :
    ⟪toLTwo (scaledTranslate r x φ), toLTwo (scaledTranslate r x χ)⟫ = ∫ w, φ w * χ w := by
  rw [inner_toLTwo (memLp_scaledTranslate hr.ne' x hφ) (memLp_scaledTranslate hr.ne' x hχ),
    integral_scaledTranslate_mul hr]

theorem inner_toLTwo_scaledTranslate_eq_zero {r : ℝ} (hr : 0 < r) {φ χ : ℝ × ℝ × ℝ → ℝ}
    (hφ : IsTestFunction φ) (hχ : IsTestFunction χ) {x y : ℝ × ℝ × ℝ}
    (h : r / 5 < heisenbergDist x y) :
    ⟪toLTwo (scaledTranslate r x φ), toLTwo (scaledTranslate r y χ)⟫ = 0 := by
  rw [inner_toLTwo (memLp_scaledTranslate hr.ne' x hφ) (memLp_scaledTranslate hr.ne' y hχ)]
  have hz : ∀ z, scaledTranslate r x φ z * scaledTranslate r y χ z = 0 := by
    intro z
    by_cases hxz : 10 * (1 / 100) * r < heisenbergDist x z
    · rw [scaledTranslate_eq_zero hr (fun w hw => hφ.eq_zero_of_homogeneousNorm hw) hxz,
        zero_mul]
    · have hyz : 10 * (1 / 100) * r < heisenbergDist y z := by
        have ht := heisenbergDist_triangle x z y
        rw [heisenbergDist_comm z y] at ht
        push Not at hxz
        linarith
      rw [scaledTranslate_eq_zero hr (fun w hw => hχ.eq_zero_of_homogeneousNorm hw) hyz,
        mul_zero]
  simp [hz]

theorem abs_inner_toLTwo_scaledTranslate_sub_le {r : ℝ} (hr : 0 < r) {φ χ : ℝ × ℝ × ℝ → ℝ}
    (hφ : IsTestFunction φ) (hχ : IsTestFunction χ) (x y : ℝ × ℝ × ℝ) :
    |⟪toLTwo (scaledTranslate r x φ), toLTwo (scaledTranslate r y χ)⟫ - ∫ w, φ w * χ w| ≤
      lTwoNorm φ * horizontalEnergy χ * (heisenbergDist x y / r) := by
  rw [← inner_toLTwo_scaledTranslate_self hr x hφ hχ, ← inner_sub_right]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [norm_toLTwo_scaledTranslate hr x hφ, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  have := norm_toLTwo_scaledTranslate_sub_le hr hχ x y
  calc _ ≤ horizontalEnergy χ / r * heisenbergDist x y := this
    _ = horizontalEnergy χ * (heisenbergDist x y / r) := by ring

def cutoffTerm (d : ℝ) (e : ℕ) : ℝ :=
  if d / 2 ^ e ≤ 1 / 5 then d / 2 ^ e else 0

theorem sum_cutoffTerm_le {d : ℝ} (hd : 0 ≤ d) (n : ℕ) :
    ∑ e ∈ Finset.range n, cutoffTerm d e ≤ 2 / 5 := by
  set h : ℕ → ℝ := fun e => 2 * min (d / 2 ^ e) (1 / 5)
  have hstep : ∀ e, cutoffTerm d e ≤ h e - h (e + 1) := by
    intro e
    have h2 : d / 2 ^ (e + 1) = d / 2 ^ e / 2 := by rw [pow_succ, div_div]
    have hpos : 0 ≤ d / 2 ^ e := by positivity
    simp only [cutoffTerm, h]
    split_ifs with hc
    · rw [min_eq_left hc, min_eq_left (by rw [h2]; linarith), h2]
      linarith
    · push Not at hc
      rw [min_eq_right hc.le]
      have := min_le_right (d / 2 ^ (e + 1)) (1 / 5)
      linarith
  have htel : ∀ n, ∑ e ∈ Finset.range n, cutoffTerm d e ≤ h 0 - h n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith [hstep n]
  have h0 : h 0 ≤ 2 / 5 := by
    have := min_le_right (d / 2 ^ 0) (1 / 5)
    simp only [h]
    linarith
  have hn : 0 ≤ h n := by
    simp only [h]
    have : 0 ≤ min (d / 2 ^ n) (1 / 5) := le_min (by positivity) (by norm_num)
    linarith
  linarith [htel n]

def gramMatrix (i l : Fin 2) : ℝ :=
  ∫ w, horizontalDerivative i mollifier w * horizontalDerivative l mollifier w

def scalarKernel (K : ℕ) (x y : ℝ × ℝ × ℝ) : ℝ :=
  ∑ e : Fin (K + 1), ⟪toLTwo (scaledTranslate (2 ^ (e : ℕ)) x mollifier),
    toLTwo (scaledTranslate (2 ^ (e : ℕ)) y mollifier)⟫

def kernelConstant (i l : Fin 2) : ℝ :=
  lTwoNorm (horizontalDerivative i mollifier) *
      horizontalEnergy (horizontalDerivative l mollifier) +
    |gramMatrix i l| * (lTwoNorm mollifier * horizontalEnergy mollifier)

theorem kernelConstant_nonneg (i l : Fin 2) : 0 ≤ kernelConstant i l := by
  unfold kernelConstant lTwoNorm
  have := horizontalEnergy_nonneg (horizontalDerivative l mollifier)
  have := horizontalEnergy_nonneg mollifier
  positivity

theorem abs_vectorKernel_sub_le (K : ℕ) (x y : ℝ × ℝ × ℝ) (i l : Fin 2) :
    |⟪blockVector K x i, blockVector K y l⟫ - scalarKernel K x y * gramMatrix i l| ≤
      2 / 5 * kernelConstant i l := by
  have hψ := isTestFunction_mollifier
  have hi := hψ.horizontalDerivative i
  have hl := hψ.horizontalDerivative l
  have hint : ∫ w, mollifier w * mollifier w = 1 := by
    simpa only [sq] using integral_mollifier_sq
  have hterm : ∀ e : ℕ, |⟪toLTwo (scaledTranslate (2 ^ e) x (horizontalDerivative i mollifier)),
      toLTwo (scaledTranslate (2 ^ e) y (horizontalDerivative l mollifier))⟫ -
      ⟪toLTwo (scaledTranslate (2 ^ e) x mollifier),
        toLTwo (scaledTranslate (2 ^ e) y mollifier)⟫ * gramMatrix i l| ≤
      kernelConstant i l * cutoffTerm (heisenbergDist x y) e := by
    intro e
    have hr : (0 : ℝ) < 2 ^ e := by positivity
    simp only [cutoffTerm]
    split_ifs with hc
    · have h1 := abs_inner_toLTwo_scaledTranslate_sub_le hr hi hl x y
      have h2 := abs_inner_toLTwo_scaledTranslate_sub_le hr hψ hψ x y
      rw [hint] at h2
      have hsplit : ⟪toLTwo (scaledTranslate (2 ^ e) x (horizontalDerivative i mollifier)),
          toLTwo (scaledTranslate (2 ^ e) y (horizontalDerivative l mollifier))⟫ -
          ⟪toLTwo (scaledTranslate (2 ^ e) x mollifier),
            toLTwo (scaledTranslate (2 ^ e) y mollifier)⟫ * gramMatrix i l =
          (⟪toLTwo (scaledTranslate (2 ^ e) x (horizontalDerivative i mollifier)),
            toLTwo (scaledTranslate (2 ^ e) y (horizontalDerivative l mollifier))⟫ -
            gramMatrix i l) -
          gramMatrix i l * (⟪toLTwo (scaledTranslate (2 ^ e) x mollifier),
            toLTwo (scaledTranslate (2 ^ e) y mollifier)⟫ - 1) := by ring
      rw [hsplit]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      have hd : 0 ≤ heisenbergDist x y / 2 ^ e := by
        have := heisenbergDist_nonneg x y
        positivity
      calc _ ≤ lTwoNorm (horizontalDerivative i mollifier) *
              horizontalEnergy (horizontalDerivative l mollifier) *
              (heisenbergDist x y / 2 ^ e) +
            |gramMatrix i l| * (lTwoNorm mollifier * horizontalEnergy mollifier *
              (heisenbergDist x y / 2 ^ e)) :=
            add_le_add h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
        _ = kernelConstant i l * (heisenbergDist x y / 2 ^ e) := by
            unfold kernelConstant
            ring
    · push Not at hc
      have hlt : (2 : ℝ) ^ e / 5 < heisenbergDist x y := by
        rw [lt_div_iff₀ hr] at hc
        linarith
      rw [inner_toLTwo_scaledTranslate_eq_zero hr hi hl hlt,
        inner_toLTwo_scaledTranslate_eq_zero hr hψ hψ hlt]
      simp
  have hsum : ⟪blockVector K x i, blockVector K y l⟫ - scalarKernel K x y * gramMatrix i l =
      ∑ e : Fin (K + 1), (⟪toLTwo (scaledTranslate (2 ^ (e : ℕ)) x
        (horizontalDerivative i mollifier)), toLTwo (scaledTranslate (2 ^ (e : ℕ)) y
          (horizontalDerivative l mollifier))⟫ -
        ⟪toLTwo (scaledTranslate (2 ^ (e : ℕ)) x mollifier),
          toLTwo (scaledTranslate (2 ^ (e : ℕ)) y mollifier)⟫ * gramMatrix i l) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    rfl
  rw [hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun (e : Fin (K + 1)) _ => hterm (e : ℕ)).trans ?_
  rw [← Finset.mul_sum, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (kernelConstant_nonneg i l)
  rw [Fin.sum_univ_eq_sum_range (fun e => cutoffTerm (heisenbergDist x y) e)]
  exact sum_cutoffTerm_le (heisenbergDist_nonneg x y) _

end

end B0207
