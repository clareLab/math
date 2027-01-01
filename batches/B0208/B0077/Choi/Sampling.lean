module

public import B0077.Determinant.Moments
public import B0077.Spectral.Hellinger

@[expose] public section

namespace B0077

open Finset

variable {Ω : Type*} [Fintype Ω]

theorem expectation_sum_sq {w : Ω → ℝ} (hw : ∑ ω, w ω = 1) (b : Ω → ℝ)
    (hb : ∑ ω, w ω * b ω = 0) (M : ℕ) :
    expectation w (fun γ : Fin M → Ω => ∑ t, b (γ t)) = 0 ∧
      expectation w (fun γ : Fin M → Ω => (∑ t, b (γ t)) ^ 2) = M * ∑ ω, w ω * b ω ^ 2 := by
  induction M with
  | zero => constructor <;> simp [expectation]
  | succ M ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hs : ∀ (ω : Ω) (γ : Fin M → Ω),
        ∑ t, b ((Fin.cons ω γ : Fin (M + 1) → Ω) t) = b ω + ∑ t, b (γ t) := fun ω γ => by
      rw [Fin.sum_univ_succ]
      simp
    constructor
    · rw [expectation_succ]
      simp only [hs, expectation_add, ih1, expectation_const hw, add_zero]
      exact hb
    · rw [expectation_succ]
      have e : ∀ ω, expectation w (fun γ : Fin M → Ω =>
          (∑ t, b ((Fin.cons ω γ : Fin (M + 1) → Ω) t)) ^ 2) =
          b ω ^ 2 + M * ∑ ω', w ω' * b ω' ^ 2 := fun ω => by
        simp only [hs]
        have e2 : ∀ γ : Fin M → Ω, (b ω + ∑ t, b (γ t)) ^ 2 =
            b ω ^ 2 + (2 * b ω) * ∑ t, b (γ t) + (∑ t, b (γ t)) ^ 2 := fun γ => by ring
        simp only [e2, expectation_add, expectation_const_mul, expectation_const hw, ih1, ih2]
        ring
      simp only [e, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw]
      push_cast
      ring

theorem exists_le_expectation {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω) (hw : ∑ ω, w ω = 1) {M : ℕ}
    (F : (Fin M → Ω) → ℝ) : ∃ γ, F γ ≤ expectation w F := by
  by_contra h
  simp only [not_exists, not_le] at h
  have hp : ∑ γ : Fin M → Ω, ∏ a, w (γ a) = 1 := by
    have := expectation_const (m := M) hw 1
    simpa [expectation] using this
  obtain ⟨γ₀, -, hγ₀⟩ := Finset.exists_lt_of_sum_lt (s := univ)
    (f := fun _ : Fin M → Ω => (0 : ℝ)) (g := fun γ => ∏ a, w (γ a)) (by simp [hp])
  have hpos : 0 < ∑ γ : Fin M → Ω, (∏ a, w (γ a)) * (F γ - expectation w F) :=
    Finset.sum_pos' (fun γ _ => mul_nonneg (prod_nonneg fun a _ => hw0 _)
      (sub_nonneg.mpr (h γ).le)) ⟨γ₀, mem_univ _, mul_pos hγ₀ (sub_pos.mpr (h γ₀))⟩
  have hzero : ∑ γ : Fin M → Ω, (∏ a, w (γ a)) * (F γ - expectation w F) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp, one_mul]
    rw [expectation]
    ring
  linarith

theorem sum_mul_sub_sq_le {w : Ω → ℝ} (hw : ∑ ω, w ω = 1) (a : Ω → ℝ) :
    ∑ ω, w ω * (a ω - ∑ ω', w ω' * a ω') ^ 2 ≤ ∑ ω, w ω * a ω ^ 2 := by
  have e : ∑ ω, w ω * (a ω - ∑ ω', w ω' * a ω') ^ 2 =
      ∑ ω, w ω * a ω ^ 2 - (∑ ω', w ω' * a ω') ^ 2 := by
    have e2 : ∀ ω, w ω * (a ω - ∑ ω', w ω' * a ω') ^ 2 = w ω * a ω ^ 2 -
        2 * (∑ ω', w ω' * a ω') * (w ω * a ω) + (∑ ω', w ω' * a ω') ^ 2 * w ω := fun ω => by
      ring
    simp only [e2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hw]
    ring
  rw [e]
  linarith [sq_nonneg (∑ ω', w ω' * a ω')]

theorem exists_sample_frobeniusNorm_le {κ μ : Type*} [Fintype κ] [Fintype μ] {w : Ω → ℝ}
    (hw0 : ∀ ω, 0 ≤ w ω) (hw : ∑ ω, w ω = 1) (Z : Ω → Matrix κ μ ℂ) {L : ℝ}
    (hZ : ∀ ω, frobeniusNorm (Z ω) ^ 2 ≤ L) {M : ℕ} (hM : 0 < M) :
    ∃ γ : Fin M → Ω,
      frobeniusNorm ((M : ℂ)⁻¹ • ∑ t, Z (γ t) - ∑ ω, (w ω : ℂ) • Z ω) ^ 2 ≤ L / M := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  set Φ : Matrix κ μ ℂ := ∑ ω, (w ω : ℂ) • Z ω with hΦ
  have hΦre : ∀ y x, (Φ y x).re = ∑ ω, w ω * (Z ω y x).re := fun y x => by
    simp [hΦ, Matrix.sum_apply, Complex.re_sum]
  have hΦim : ∀ y x, (Φ y x).im = ∑ ω, w ω * (Z ω y x).im := fun y x => by
    simp [hΦ, Matrix.sum_apply, Complex.im_sum]
  let br : κ → μ → Ω → ℝ := fun y x ω => (Z ω y x).re - (Φ y x).re
  let bi : κ → μ → Ω → ℝ := fun y x ω => (Z ω y x).im - (Φ y x).im
  have hbr : ∀ y x, ∑ ω, w ω * br y x ω = 0 := fun y x => by
    simp only [br, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul, hΦre]
    ring
  have hbi : ∀ y x, ∑ ω, w ω * bi y x ω = 0 := fun y x => by
    simp only [bi, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul, hΦim]
    ring
  have hF : ∀ γ : Fin M → Ω,
      frobeniusNorm ((M : ℂ)⁻¹ • ∑ t, Z (γ t) - Φ) ^ 2 =
        ∑ y, ∑ x, ((∑ t, br y x (γ t)) ^ 2 + (∑ t, bi y x (γ t)) ^ 2) / (M : ℝ) ^ 2 := by
    intro γ
    rw [frobeniusNorm_sq]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    have hc : (M : ℂ)⁻¹ = (((M : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    have h1 : ∑ t, br y x (γ t) = (∑ t, Z (γ t) y x).re - M * (Φ y x).re := by
      simp [br, Finset.sum_sub_distrib, Complex.re_sum]
    have h2 : ∑ t, bi y x (γ t) = (∑ t, Z (γ t) y x).im - M * (Φ y x).im := by
      simp [bi, Finset.sum_sub_distrib, Complex.im_sum]
    rw [h1, h2, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, hc,
      Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    field_simp
  have hE : expectation w (fun γ : Fin M → Ω =>
      frobeniusNorm ((M : ℂ)⁻¹ • ∑ t, Z (γ t) - Φ) ^ 2) ≤ L / M := by
    simp only [hF]
    simp only [expectation_sum]
    have hterm : ∀ y x, expectation w (fun γ : Fin M → Ω =>
        ((∑ t, br y x (γ t)) ^ 2 + (∑ t, bi y x (γ t)) ^ 2) / (M : ℝ) ^ 2) =
        (∑ ω, w ω * br y x ω ^ 2 + ∑ ω, w ω * bi y x ω ^ 2) / M := fun y x => by
      have e : ∀ γ : Fin M → Ω, ((∑ t, br y x (γ t)) ^ 2 + (∑ t, bi y x (γ t)) ^ 2) /
          (M : ℝ) ^ 2 = (1 / (M : ℝ) ^ 2) * (∑ t, br y x (γ t)) ^ 2 +
            (1 / (M : ℝ) ^ 2) * (∑ t, bi y x (γ t)) ^ 2 := fun γ => by ring
      simp only [e, expectation_add, expectation_const_mul,
        (expectation_sum_sq hw (br y x) (hbr y x) M).2,
        (expectation_sum_sq hw (bi y x) (hbi y x) M).2]
      field_simp
    simp only [hterm]
    have hle : ∀ y x, ∑ ω, w ω * br y x ω ^ 2 + ∑ ω, w ω * bi y x ω ^ 2 ≤
        ∑ ω, w ω * ‖Z ω y x‖ ^ 2 := fun y x => by
      have h1 := sum_mul_sub_sq_le hw (fun ω => (Z ω y x).re)
      have h2 := sum_mul_sub_sq_le hw (fun ω => (Z ω y x).im)
      simp only [← hΦre, ← hΦim] at h1 h2
      have e : ∑ ω, w ω * ‖Z ω y x‖ ^ 2 =
          ∑ ω, w ω * (Z ω y x).re ^ 2 + ∑ ω, w ω * (Z ω y x).im ^ 2 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        ring
      rw [e]
      exact add_le_add h1 h2
    calc ∑ y, ∑ x, (∑ ω, w ω * br y x ω ^ 2 + ∑ ω, w ω * bi y x ω ^ 2) / M
        ≤ ∑ y, ∑ x, (∑ ω, w ω * ‖Z ω y x‖ ^ 2) / M :=
          sum_le_sum fun y _ => sum_le_sum fun x _ =>
            div_le_div_of_nonneg_right (hle y x) hM'.le
      _ = (∑ ω, w ω * frobeniusNorm (Z ω) ^ 2) / M := by
          simp only [frobeniusNorm_sq, Finset.mul_sum, ← Finset.sum_div]
          congr 1
          exact (Finset.sum_congr rfl fun y _ => Finset.sum_comm).trans Finset.sum_comm
      _ ≤ (∑ ω, w ω * L) / M :=
          div_le_div_of_nonneg_right (sum_le_sum fun ω _ =>
            mul_le_mul_of_nonneg_left (hZ ω) (hw0 ω)) hM'.le
      _ = L / M := by rw [← Finset.sum_mul, hw, one_mul]
  obtain ⟨γ, hγ⟩ := exists_le_expectation hw0 hw
    (fun γ : Fin M → Ω => frobeniusNorm ((M : ℂ)⁻¹ • ∑ t, Z (γ t) - Φ) ^ 2)
  exact ⟨γ, hγ.trans hE⟩

end B0077
