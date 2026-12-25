module

public import B0059.ControlledPhase.Alignment
public import B0059.ControlledPhase.Moment
public import B0059.ControlledPhase.Spectral

@[expose] public section

namespace B0059

open Matrix Statements
open scoped ComplexOrder

noncomputable section

theorem le_of_four_bounds {P B x β cT : ℝ} (hcT : 0 < cT) (hB0 : 0 ≤ B) (hβ0 : 0 ≤ β)
    (hx1 : x ≤ 1) (h3 : P ≤ cT - 3 / 4 * B) (h6 : P ≤ x * B)
    (h7 : P ≤ (2 * x - 1) * β + (1 - x) * B) (h8 : 3844 * x * β ^ 2 ≤ 1600 * β * cT) :
    P ≤ 23 / 50 * cT := by
  by_cases hx : x < 1 / 2
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - x) hB0]
  · push Not at hx
    have h8' : 12 * x * β ≤ 5 * cT := by
      rcases hβ0.lt_or_eq with hβ | hβ
      · have : 3844 * x * β ≤ 1600 * cT := by nlinarith
        nlinarith
      · rw [← hβ]
        linarith
    have hq : 0 ≤ 216 * x ^ 2 - 328 * x + 125 := by nlinarith [sq_nonneg (x - 41 / 54)]
    have hB : B ≤ 4 / 3 * (cT - P) := by linarith
    have hA := mul_le_mul_of_nonneg_left h7 (by linarith : (0 : ℝ) ≤ 12 * x)
    have hC := mul_le_mul_of_nonneg_left h8' (by linarith : (0 : ℝ) ≤ 2 * x - 1)
    have hD := mul_le_mul_of_nonneg_left hB (mul_nonneg (by linarith : (0 : ℝ) ≤ 12 * x)
      (by linarith : (0 : ℝ) ≤ 1 - x))
    have h1 : 12 * x * P ≤ 5 * (2 * x - 1) * cT + 16 * x * (1 - x) * (cT - P) := by nlinarith
    by_contra hcon
    push Not at hcon
    have hK : 0 < 28 * x - 16 * x ^ 2 := by nlinarith
    have hE := mul_lt_mul_of_pos_right hcon hK
    have hF := mul_nonneg hcT.le hq
    nlinarith

theorem quad_form_gram {ιR : Type} (sR : Finset ιR) (κ : ιR → Fin 4 → ℂ) (v : Fin 4 → ℂ) :
    (∑ i, ∑ k, star (v i) * (∑ l ∈ sR, κ l i * star (κ l k)) * v k).re =
      ∑ l ∈ sR, ‖∑ i, star (v i) * κ l i‖ ^ 2 := by
  have h : ∑ i, ∑ k, star (v i) * (∑ l ∈ sR, κ l i * star (κ l k)) * v k =
      ((∑ l ∈ sR, ‖∑ i, star (v i) * κ l i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    calc ∑ i, ∑ k, star (v i) * (∑ l ∈ sR, κ l i * star (κ l k)) * v k
        = ∑ i, ∑ k, ∑ l ∈ sR, star (v i) * κ l i * (v k * star (κ l k)) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun l _ => by ring
      _ = ∑ l ∈ sR, ∑ i, ∑ k, star (v i) * κ l i * (v k * star (κ l k)) :=
          (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [← mul_star_self_eq, star_sum, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
          rw [star_mul', star_star]
  rw [h, Complex.ofReal_re]

theorem sum_sq_inner_le_of_phase_bound {ιR ιT : Type} (sR : Finset ιR) (sT : Finset ιT)
    (κ : ιR → Fin 4 → ℂ) (ξ : ιT → Fin 4 → ℂ) (cT : ℝ) (hcT : 0 < cT)
    (hR : ∀ j, ∑ l ∈ sR, ‖κ l j‖ ^ 2 ≤ 1 / 4)
    (hT : ∀ w : Target, ∑ m ∈ sT, ‖∑ j, star (ξ m j) * phase w j‖ ^ 2 ≤ cT) :
    ∑ l ∈ sR, ∑ m ∈ sT, ‖∑ j, star (ξ m j) * κ l j‖ ^ 2 ≤ 23 / 50 * cT := by
  set R : Matrix (Fin 4) (Fin 4) ℂ := fun i k => ∑ l ∈ sR, κ l i * star (κ l k)
  have hRpsd : R.PosSemidef := by
    have hX : R = (Matrix.of fun (l : sR) i => star (κ l.1 i))ᴴ *
        Matrix.of fun (l : sR) i => star (κ l.1 i) := by
      ext i k
      rw [Matrix.mul_apply]
      simp only [conjTranspose_apply, Matrix.of_apply, star_star]
      exact (Finset.sum_coe_sort sR fun l => κ l i * star (κ l k)).symm
    rw [hX]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  obtain ⟨α, c, hα, hquad, hpars, hunit⟩ := exists_spectral R hRpsd
  set P := ∑ l ∈ sR, ∑ m ∈ sT, ‖∑ j, star (ξ m j) * κ l j‖ ^ 2 with hP
  set B := ∑ m ∈ sT, ∑ j, ‖ξ m j‖ ^ 2 with hB
  set A := ∑ l ∈ sR, ∑ j, ‖κ l j‖ ^ 2 with hA
  set β : Fin 4 → ℝ := fun ρ => ∑ m ∈ sT, ‖∑ j, star (c ρ j) * ξ m j‖ ^ 2 with hβ
  have hQ : ∀ v : Fin 4 → ℂ, (∑ i, ∑ k, star (v i) * R i k * v k).re =
      ∑ l ∈ sR, ‖∑ i, star (v i) * κ l i‖ ^ 2 :=
    fun v => quad_form_gram sR κ v
  have hPβ : P = ∑ ρ, α ρ * β ρ := by
    have h1 : ∀ m ∈ sT, ∑ l ∈ sR, ‖∑ j, star (ξ m j) * κ l j‖ ^ 2 =
        ∑ ρ, α ρ * ‖∑ j, star (c ρ j) * ξ m j‖ ^ 2 := fun m _ => by rw [← hquad, hQ]
    calc P = ∑ m ∈ sT, ∑ l ∈ sR, ‖∑ j, star (ξ m j) * κ l j‖ ^ 2 := by
          rw [hP]
          exact Finset.sum_comm
      _ = ∑ m ∈ sT, ∑ ρ, α ρ * ‖∑ j, star (c ρ j) * ξ m j‖ ^ 2 := Finset.sum_congr rfl h1
      _ = ∑ ρ, α ρ * β ρ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ρ _ => ?_
          simp only [hβ, Finset.mul_sum]
  have hBβ : B = ∑ ρ, β ρ := by
    rw [hB]
    simp only [hβ]
    symm
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => hpars (ξ m)
  have hdiag : ∀ j, ∑ ρ, α ρ * ‖c ρ j‖ ^ 2 = ∑ l ∈ sR, ‖κ l j‖ ^ 2 := by
    intro j
    have h1 := hquad (Pi.single j 1)
    have h2 := hQ (Pi.single j 1)
    have e1 : ∀ ρ, ∑ i, star (c ρ i) * (Pi.single j (1 : ℂ) : Fin 4 → ℂ) i = star (c ρ j) := by
      intro ρ
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb
        simp [hb]
      · simp
    have e2 : ∀ l, ∑ i, star ((Pi.single j (1 : ℂ) : Fin 4 → ℂ) i) * κ l i = κ l j := by
      intro l
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb
        simp [hb]
      · simp
    simp only [e1, e2, norm_star] at h1 h2
    rw [← h1, h2]
  have hA1 : A ≤ 1 := by
    have h := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 4))) => hR j
    rw [hA, Finset.sum_comm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    linarith
  have hAα : A = ∑ ρ, α ρ := by
    rw [hA, Finset.sum_comm]
    simp only [← hdiag]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [← Finset.mul_sum, hunit, mul_one]
  have hβ0 : ∀ ρ, 0 ≤ β ρ := fun ρ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hBc : B ≤ cT := by
    have h := Finset.sum_le_sum fun w (_ : w ∈ (Finset.univ : Finset Target)) => hT w
    rw [Finset.sum_comm] at h
    simp only [sum_sq_phase, norm_star, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul] at h
    rw [hB]
    rw [← Finset.mul_sum] at h
    push_cast at h
    linarith
  have e1 : ∑ l ∈ sR, (∑ j, ‖κ l j‖ ^ 2) * ∑ m ∈ sT, ∑ j, ‖ξ m j‖ ^ 2 = A * B := by
    rw [hA, hB, Finset.sum_mul]
  have e3 : ∑ l ∈ sR, ∑ m ∈ sT, ∑ j, ‖κ l j‖ ^ 2 * ‖ξ m j‖ ^ 2 =
      ∑ j, (∑ l ∈ sR, ‖κ l j‖ ^ 2) * (∑ m ∈ sT, ‖ξ m j‖ ^ 2) := by
    simp only [Finset.sum_mul_sum]
    exact (Finset.sum_congr rfl fun l _ => Finset.sum_comm).trans Finset.sum_comm
  have hmom : A * B + P - ∑ j, (∑ l ∈ sR, ‖κ l j‖ ^ 2) * (∑ m ∈ sT, ‖ξ m j‖ ^ 2) ≤
      cT * A := by
    have hup : ∑ l ∈ sR, ∑ m ∈ sT, ∑ w : Target, ‖∑ j, star (κ l j) * phase w j‖ ^ 2 *
        ‖∑ j, star (ξ m j) * phase w j‖ ^ 2 ≤ 64 * (cT * A) := by
      calc ∑ l ∈ sR, ∑ m ∈ sT, ∑ w : Target, ‖∑ j, star (κ l j) * phase w j‖ ^ 2 *
            ‖∑ j, star (ξ m j) * phase w j‖ ^ 2
          = ∑ l ∈ sR, ∑ w : Target, ‖∑ j, star (κ l j) * phase w j‖ ^ 2 *
              ∑ m ∈ sT, ‖∑ j, star (ξ m j) * phase w j‖ ^ 2 := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun w _ => (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ l ∈ sR, ∑ w : Target, ‖∑ j, star (κ l j) * phase w j‖ ^ 2 * cT :=
            Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun w _ =>
              mul_le_mul_of_nonneg_left (hT w) (sq_nonneg _)
        _ = 64 * (cT * A) := by
            simp only [← Finset.sum_mul, sum_sq_phase, norm_star]
            rw [hA, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun l _ => by ring
    simp only [fourth_moment, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_sub_distrib] at hup
    rw [e1, e3, ← hP] at hup
    linarith
  have hD : ∑ j, (∑ l ∈ sR, ‖κ l j‖ ^ 2) * (∑ m ∈ sT, ‖ξ m j‖ ^ 2) ≤ B / 4 := by
    calc ∑ j, (∑ l ∈ sR, ‖κ l j‖ ^ 2) * (∑ m ∈ sT, ‖ξ m j‖ ^ 2)
        ≤ ∑ j, 1 / 4 * ∑ m ∈ sT, ‖ξ m j‖ ^ 2 :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hR j)
            (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = B / 4 := by
          rw [← Finset.mul_sum, hB, Finset.sum_comm]
          ring
  have h3 : P ≤ cT - 3 / 4 * B := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - A) (by linarith : (0 : ℝ) ≤ cT - B)]
  obtain ⟨σ, -, hσ⟩ := Finset.exists_max_image Finset.univ α Finset.univ_nonempty
  have h6 : P ≤ α σ * B := by
    rw [hPβ, hBβ, Finset.mul_sum]
    exact Finset.sum_le_sum fun ρ _ =>
      mul_le_mul_of_nonneg_right (hσ ρ (Finset.mem_univ ρ)) (hβ0 ρ)
  have hsplitα : A = α σ + ∑ ρ ∈ Finset.univ.erase σ, α ρ := by
    rw [hAα, Finset.add_sum_erase _ _ (Finset.mem_univ σ)]
  have hx1 : α σ ≤ 1 := by
    have : 0 ≤ ∑ ρ ∈ Finset.univ.erase σ, α ρ := Finset.sum_nonneg fun ρ _ => hα ρ
    linarith
  have h7 : P ≤ (2 * α σ - 1) * β σ + (1 - α σ) * B := by
    have hle : ∀ ρ ∈ Finset.univ.erase σ, α ρ ≤ 1 - α σ := by
      intro ρ hρ
      have : α ρ ≤ ∑ ρ ∈ Finset.univ.erase σ, α ρ :=
        Finset.single_le_sum (fun ρ _ => hα ρ) hρ
      linarith
    have hsplitP : P = α σ * β σ + ∑ ρ ∈ Finset.univ.erase σ, α ρ * β ρ := by
      rw [hPβ, ← Finset.add_sum_erase _ _ (Finset.mem_univ σ)]
    have hsplitB : B = β σ + ∑ ρ ∈ Finset.univ.erase σ, β ρ := by
      rw [hBβ, Finset.add_sum_erase _ _ (Finset.mem_univ σ)]
    have hrest : ∑ ρ ∈ Finset.univ.erase σ, α ρ * β ρ ≤
        (1 - α σ) * ∑ ρ ∈ Finset.univ.erase σ, β ρ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun ρ hρ => mul_le_mul_of_nonneg_right (hle ρ hρ) (hβ0 ρ)
    rw [hsplitP, hsplitB]
    nlinarith
  have h8 : 3844 * α σ * β σ ^ 2 ≤ 1600 * β σ * cT := by
    set y : ιT → ℂ := fun m => ∑ k, star (ξ m k) * c σ k with hy
    set v : Fin 4 → ℂ := fun i => ∑ m ∈ sT, ξ m i * y m with hv
    have hβy : β σ = ∑ m ∈ sT, ‖y m‖ ^ 2 := by
      rw [hβ]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← norm_star, hy]
      congr 2
      rw [star_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [star_mul', star_star, mul_comm]
    have hvz : ∀ z : Fin 4 → ℂ, ∑ i, star (v i) * z i =
        ∑ m ∈ sT, star (y m) * ∑ i, star (ξ m i) * z i := by
      intro z
      simp only [hv, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => by ring
    have ha : ∀ w : Target, ‖∑ i, star (v i) * phase w i‖ ^ 2 ≤ β σ * cT := by
      intro w
      rw [hvz, hβy]
      refine (norm_sum_mul_sq_le _ _ _).trans ?_
      simp only [norm_star]
      exact mul_le_mul_of_nonneg_left (hT w) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hb : ∑ i, star (v i) * c σ i = ((β σ : ℝ) : ℂ) := by
      rw [hvz, hβy, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun m _ => star_mul_self_eq _
    have hd : ∀ i, 4 * α σ * ‖c σ i‖ ^ 2 ≤ 1 := by
      intro i
      have h1 : α σ * ‖c σ i‖ ^ 2 ≤ ∑ ρ, α ρ * ‖c ρ i‖ ^ 2 :=
        Finset.single_le_sum (f := fun ρ => α ρ * ‖c ρ i‖ ^ 2)
          (fun ρ _ => mul_nonneg (hα ρ) (sq_nonneg _)) (Finset.mem_univ σ)
      rw [hdiag] at h1
      linarith [hR i]
    obtain ⟨i₀, -, hi₀⟩ :=
      Finset.exists_max_image Finset.univ (fun i => ‖c σ i‖) Finset.univ_nonempty
    have hc : β σ ≤ ‖c σ i₀‖ * ∑ i, ‖v i‖ := by
      have h1 : ‖((β σ : ℝ) : ℂ)‖ = β σ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hβ0 σ)]
      rw [← h1, ← hb, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_mul, norm_star, mul_comm]
      exact mul_le_mul_of_nonneg_right (hi₀ i (Finset.mem_univ i)) (norm_nonneg _)
    obtain ⟨w, hw⟩ := exists_target_phase_aligned v
    have hS0 : 0 ≤ ∑ i, ‖v i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hM0 : 0 ≤ ‖c σ i₀‖ := norm_nonneg _
    have hc2 : β σ ^ 2 ≤ ‖c σ i₀‖ ^ 2 * (∑ i, ‖v i‖) ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (hβ0 σ) hc 2
    have hw2 : (31 / 40 * ∑ i, ‖v i‖) ^ 2 ≤ ‖∑ i, star (v i) * phase w i‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hw 2
    nlinarith [ha w, hw2, mul_le_mul_of_nonneg_left hc2 (by linarith [hα σ] : (0 : ℝ) ≤ 4 * α σ),
      mul_le_mul_of_nonneg_right (hd i₀) (sq_nonneg (∑ i, ‖v i‖))]
  exact le_of_four_bounds hcT hB0 (hβ0 σ) hx1 h3 h6 h7 h8

end

end B0059
