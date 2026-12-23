module

public import SelbergOrthogonality.Factorization.AuxRH

@[expose] public section

noncomputable section
open Filter Finset Real
open scoped Topology ComplexConjugate
namespace Selberg

def Archimedean.surgery (A B : Archimedean) (j0 : Fin A.r) (q : ℝ) (hq : 0 < q) {ι : Type}
    [Fintype ι] (w : ι → ℝ) (μ : ι → ℂ) (hw : ∀ i, 0 < w i) (hμ : ∀ i, 0 ≤ (μ i).re) (ω : ℂ)
    (hω : ‖ω‖ = 1) : Archimedean :=
  Archimedean.ofFamily (A.Q * q * B.Q) (mul_pos (mul_pos A.hQ hq) B.hQ)
    (ι := {j // j ≠ j0} ⊕ (ι ⊕ Fin B.r))
    (Sum.elim (fun j => A.weight j) (Sum.elim w B.weight))
    (Sum.elim (fun j => A.shift j) (Sum.elim μ B.shift))
    (by
      intro i
      rcases i with j | i | j
      · exact A.hw j
      · exact hw i
      · exact B.hw j)
    (by
      intro i
      rcases i with j | i | j
      · exact A.hs j
      · exact hμ i
      · exact B.hs j)
    ω hω

theorem Archimedean.surgery_degree (A B : Archimedean) (j0 : Fin A.r) (q : ℝ) (hq : 0 < q)
    {ι : Type} [Fintype ι] (w : ι → ℝ) (μ : ι → ℂ) (hw : ∀ i, 0 < w i)
    (hμ : ∀ i, 0 ≤ (μ i).re) (ω : ℂ) (hω : ‖ω‖ = 1) :
    (A.surgery B j0 q hq w μ hw hμ ω hω).degree =
      A.degree - 2 * A.weight j0 + 2 * ∑ i, w i + B.degree := by
  unfold surgery
  rw [Archimedean.ofFamily_degree, Fintype.sum_sum_type, Fintype.sum_sum_type]
  unfold Archimedean.degree
  rw [Fintype.sum_eq_add_sum_subtype_ne _ j0]
  simp only [Sum.elim_inl, Sum.elim_inr]
  ring

theorem Archimedean.surgery_factor (A B : Archimedean) (j0 : Fin A.r) (q : ℝ) (hq : 0 < q)
    {ι : Type} [Fintype ι] (w : ι → ℝ) (μ : ι → ℂ) (hw : ∀ i, 0 < w i)
    (hμ : ∀ i, 0 ≤ (μ i).re) (ω : ℂ) (hω : ‖ω‖ = 1) {K z s : ℂ} (hK : K ≠ 0)
    (hs : (s - z) * Complex.Gamma (A.weight j0 * s + A.shift j0) =
      K * (q : ℂ) ^ s * ∏ i, Complex.Gamma (w i * s + μ i)) :
    (A.surgery B j0 q hq w μ hw hμ ω hω).factor s = K⁻¹ * (s - z) * A.factor s * B.factor s := by
  unfold surgery
  rw [Archimedean.ofFamily_factor, Fintype.prod_sum_type, Fintype.prod_sum_type]
  unfold Archimedean.factor
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ j0]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (mul_pos A.hQ hq).le B.hQ.le,
    Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg A.hQ.le hq.le]
  set G0 := Complex.Gamma (A.weight j0 * s + A.shift j0)
  set P1 := ∏ j : {j // j ≠ j0}, Complex.Gamma (A.weight j * s + A.shift j)
  set P2 := ∏ i, Complex.Gamma (w i * s + μ i)
  set P3 := ∏ j, Complex.Gamma (B.weight j * s + B.shift j)
  have key : K⁻¹ * ((s - z) * G0) = (q : ℂ) ^ s * P2 := by rw [hs]; field_simp
  linear_combination (-((A.Q : ℂ) ^ s * (B.Q : ℂ) ^ s * P1 * P3)) * key

theorem gamma_shift_one {l : ℝ} (hl : 0 < l) {μ z s : ℂ} (hz : (l : ℂ) * z + μ = 0)
    (hs : (l : ℂ) * s + μ ≠ 0) :
    (s - z) * Complex.Gamma (l * s + μ) =
      (l : ℂ)⁻¹ * ((1 : ℝ) : ℂ) ^ s * ∏ _i : Unit, Complex.Gamma (l * s + (μ + 1)) := by
  have hl' : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl.ne'
  rw [Complex.ofReal_one, Complex.one_cpow, Finset.univ_unique, Finset.prod_singleton,
    show (l : ℂ) * s + (μ + 1) = (l * s + μ) + 1 by ring, Complex.Gamma_add_one _ hs]
  have : s - z = (l : ℂ)⁻¹ * (l * s + μ) := by field_simp; linear_combination -hz
  rw [this]
  ring

theorem two_cpow_mul (l : ℝ) (s : ℂ) :
    (((2 : ℝ) ^ l : ℝ) : ℂ) ^ s = (2 : ℂ) ^ ((l : ℂ) * s) := by
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  have hp : (0 : ℝ) < 2 ^ l := rpow_pos_of_pos two_pos l
  rw [Complex.cpow_def_of_ne_zero h2, Complex.cpow_def_of_ne_zero
    (Complex.ofReal_ne_zero.mpr hp.ne'), ← Complex.ofReal_log hp.le, Real.log_rpow two_pos,
    show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log two_pos.le]
  push_cast
  ring_nf

theorem gamma_duplicate {l : ℝ} (hl : 0 < l) {μ z s : ℂ} (hz : (l : ℂ) * z + μ = -1)
    (hs : 0 < ((l : ℂ) * s + μ).re) :
    (s - z) * Complex.Gamma (l * s + μ) =
      ((l : ℂ)⁻¹ * (2 : ℂ) ^ μ / (Real.sqrt π : ℂ)) * (((2 : ℝ) ^ l : ℝ) : ℂ) ^ s *
        ∏ i : Fin 2, Complex.Gamma (((fun _ => l / 2) i : ℝ) * s + ![μ / 2, (μ + 3) / 2] i) := by
  have hl' : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl.ne'
  set w := (l : ℂ) * s + μ with hw
  have hpi : (Real.sqrt π : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr pi_pos).ne'
  have hsz : s - z = (l : ℂ)⁻¹ * (w + 1) := by
    rw [hw]; field_simp; linear_combination -hz
  have hdup := Complex.Gamma_mul_Gamma_add_half (w / 2)
  have hh : w / 2 + 1 / 2 ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp at this
    linarith
  have h3 : Complex.Gamma (w / 2 + 3 / 2) = (w / 2 + 1 / 2) * Complex.Gamma (w / 2 + 1 / 2) := by
    rw [show w / 2 + 3 / 2 = (w / 2 + 1 / 2) + 1 by ring, Complex.Gamma_add_one _ hh]
  have h2w : (2 : ℂ) ^ (1 - w) * (2 : ℂ) ^ w = 2 := by
    rw [← Complex.cpow_add _ _ two_ne_zero, sub_add_cancel, Complex.cpow_one]
  have hpw : (2 : ℂ) ^ w = (2 : ℂ) ^ μ * (2 : ℂ) ^ ((l : ℂ) * s) := by
    rw [hw, Complex.cpow_add _ _ two_ne_zero]
    ring
  rw [Fin.prod_univ_two, two_cpow_mul]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have e1 : ((l / 2 : ℝ) : ℂ) * s + μ / 2 = w / 2 := by rw [hw]; push_cast; ring
  have e2 : ((l / 2 : ℝ) : ℂ) * s + (μ + 3) / 2 = w / 2 + 3 / 2 := by rw [hw]; push_cast; ring
  rw [e1, e2, h3, hsz]
  rw [show 2 * (w / 2) = w by ring] at hdup
  calc (l : ℂ)⁻¹ * (w + 1) * Complex.Gamma w
      = (l : ℂ)⁻¹ * (w / 2 + 1 / 2) * Complex.Gamma w * ((2 : ℂ) ^ (1 - w) * (2 : ℂ) ^ w) := by
        rw [h2w]; ring
    _ = (l : ℂ)⁻¹ * ((2 : ℂ) ^ μ * (2 : ℂ) ^ ((l : ℂ) * s)) * (w / 2 + 1 / 2) *
          Complex.Gamma w * (2 : ℂ) ^ (1 - w) := by rw [hpw]; ring
    _ = (l : ℂ)⁻¹ * (2 : ℂ) ^ μ / (Real.sqrt π : ℂ) * (2 : ℂ) ^ ((l : ℂ) * s) *
          ((w / 2 + 1 / 2) * (Complex.Gamma w * (2 : ℂ) ^ (1 - w) * (Real.sqrt π : ℂ))) := by
        field_simp
    _ = _ := by rw [← hdup]; ring

theorem Continuation.zero_of_pole {a : Coeff} {A : Archimedean} {m : ℕ} {g : ℂ → ℂ}
    (h : Continuation a A m g) (j : Fin A.r) {s : ℂ} (hs : s.re < 0) (k : ℕ)
    (hk : A.weight j * s + A.shift j = -k) : g s = 0 := by
  have he := h.left_equation hs
  have hr : A.reciprocal s = 0 := by
    unfold Archimedean.reciprocal
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hk, Complex.Gamma_neg_nat_eq_zero,
      inv_zero]), mul_zero]
  rw [hr, mul_zero, value] at he
  have hs1 : s - 1 ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  exact (div_eq_zero_iff.mp he).resolve_right (pow_ne_zero _ hs1)

theorem Polar.not_selbergClass {e : Coeff} {B : Archimedean} {z : ℂ} {h : ℂ → ℂ}
    (hE : Polar e B z h) (hz : h z ≠ 0) (hz1 : z.re < 1) : ¬ SelbergClass e := by
  rintro ⟨_, _, _, A, m, g, hc⟩
  have heq : (fun s => g s * (s - z)) = fun s => h s * (s - 1) ^ m := by
    apply entire_identity (hc.entire.mul (differentiable_id.sub_const _))
      (hE.entire.mul ((differentiable_id.sub_const _).pow _)) (z := 2)
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (2 : ℂ) ∈ {s : ℂ | 1 < s.re} by norm_num)] with s hs
    change 1 < s.re at hs
    have e1 := (hc.series s hs).LSeries_eq
    have e2 := (hE.series s hs).LSeries_eq
    have hs1 : s - 1 ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this; linarith
    have hsz : s - z ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this; linarith
    rw [e1] at e2
    field_simp at e2
    simp only [Pi.mul_apply, Pi.pow_apply, id]
    linear_combination e2
  have := congrFun heq z
  simp only [sub_self, mul_zero] at this
  have hz1' : z - 1 ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  exact mul_ne_zero hz (pow_ne_zero _ hz1') this.symm

theorem not_dvd_of_eval {P H c : Coeff} {A B C : Archimedean} {m n k : ℕ} {g h f : ℂ → ℂ}
    (hP : Continuation P A m g) (hH : Continuation H B n h) (hc : Continuation c C k f)
    {z : ℂ} (hz1 : z.re < 1) (hg : g z = 0) (hh : h z ≠ 0) : H ≠ P * c := by
  intro hHP
  have heq : (fun s => h s * (s - 1) ^ (m + k)) = fun s => g s * f s * (s - 1) ^ n := by
    apply entire_identity (hH.entire.mul ((differentiable_id.sub_const _).pow _))
      ((hP.entire.mul hc.entire).mul ((differentiable_id.sub_const _).pow _)) (z := 2)
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (2 : ℂ) ∈ {s : ℂ | 1 < s.re} by norm_num)] with s hs
    change 1 < s.re at hs
    have e1 := (hH.series s hs).LSeries_eq
    have e2 := (ArithmeticFunction.LSeriesHasSum_mul (hP.series s hs) (hc.series s hs)).LSeries_eq
    rw [← hHP] at e2
    have hs1 : s - 1 ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this; linarith
    rw [e1] at e2
    field_simp at e2
    simp only [Pi.mul_apply, Pi.pow_apply, id, pow_add]
    linear_combination e2
  have := congrFun heq z
  simp only [hg, zero_mul] at this
  have hz1' : z - 1 ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  exact mul_ne_zero hh (pow_ne_zero _ hz1') this

theorem lseries_mul_eq {a b : Coeff} (ha : Ramanujan a) (hb : Ramanujan b) :
    ∀ s : ℂ, 1 < s.re → LSeries (a * b : Coeff) s = LSeries a s * LSeries b s := by
  intro s hs
  exact (ArithmeticFunction.LSeriesHasSum_mul (ha.summable hs).LSeriesHasSum
    (hb.summable hs).LSeriesHasSum).LSeries_eq

theorem selbergClass_mul_of {a b : Coeff} (ha1 : a 1 = 1) (hb1 : b 1 = 1) (har : Ramanujan a)
    (hbr : Ramanujan b) (hae : GlobalEuler a) (hbe : GlobalEuler b) {A : Archimedean} {m : ℕ}
    {g : ℂ → ℂ} (hc : Continuation (a * b) A m g) : SelbergClass (a * b) :=
  ⟨by rw [ArithmeticFunction.mul_apply_one, ha1, hb1, one_mul], har.mul hbr,
    hae.mul hbe (lseries_mul_eq har hbr), A, m, g, hc⟩

theorem mul_left_cancel_of_one {P a b : Coeff} (hP : P 1 = 1) (h : P * a = P * b) : a = b := by
  have hu : IsUnit P := ArithmeticFunction.isUnit_iff_isUnit_apply_one.mpr (by rw [hP]; exact isUnit_one)
  exact hu.mul_left_cancel h

def unitArch : Archimedean :=
  ⟨1, one_pos, 0, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, 1, norm_one⟩

theorem unit_continuation : Continuation 1 unitArch 0 (fun _ => 1) := by
  refine ⟨differentiable_const _, FiniteOrder.const _, ?_, ?_⟩
  · intro s _
    simpa using unit_series s
  · intro s _ _
    have : IsEmpty (Fin unitArch.r) := by unfold unitArch; infer_instance
    simp only [Archimedean.factor]
    rw [Finset.prod_of_isEmpty, Finset.prod_of_isEmpty]
    simp [unitArch]

end Selberg
