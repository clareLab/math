module

public import SelbergDefinitions.Reflection.TBound
public import SelbergOrthogonality.Reflection.Symmetry

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set Topology Metric
open scoped ComplexConjugate

namespace Selberg.Reflection

namespace Data

variable {ι : Type*} [DecidableEq ι] (A : Data ι)

lemma rc_pos : 0 < A.rc := by unfold rc; linarith [A.P.θ_lt]

lemma rc_le : A.rc ≤ 1 / 16 := by unfold rc; linarith [A.P.θ_pos]

lemma lo_eq : A.lo = -A.P.θ - 2 * A.rc := by unfold lo rc; ring

lemma Zl_nonneg : 0 ≤ A.Zl :=
  tsum_nonneg fun p => Real.rpow_nonneg (prime_pos p).le _

lemma c1_nonneg : 0 ≤ A.c1 := by
  unfold c1
  have := A.CU_nonneg
  have := A.Zl_nonneg
  have := A.κ_nonneg
  positivity

lemma cη_nonneg : 0 ≤ A.cη := by
  unfold cη
  have := A.CH_nonneg
  have := A.Γ.η_nonneg
  have := Real.pi_pos
  positivity

lemma τ_le_four (p : Nat.Primes) : A.τ p ≤ 4 := by
  have hp := prime_pos p
  have hp1 : (1 : ℝ) ≤ p := by linarith [prime_two_le p]
  have h1 := Real.log_le_rpow_div hp.le (by norm_num : (0 : ℝ) < 1 / 4)
  unfold τ
  have h2 : (p : ℝ) ^ (A.P.θ - 1 / 2) ≤ (p : ℝ) ^ (-(1 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hp1 (by linarith [A.P.θ_lt])
  have h3 : (p : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (-(1 / 4 : ℝ)) = 1 := by
    rw [← Real.rpow_add hp]; simp
  have hl : 0 ≤ Real.log p := Real.log_nonneg hp1
  calc Real.log p * (p : ℝ) ^ (A.P.θ - 1 / 2) ≤ Real.log p * (p : ℝ) ^ (-(1 / 4 : ℝ)) := by gcongr
    _ ≤ (p : ℝ) ^ (1 / 4 : ℝ) / (1 / 4) * (p : ℝ) ^ (-(1 / 4 : ℝ)) := by gcongr
    _ = 4 := by rw [div_mul_eq_mul_div, h3]; norm_num

lemma inv_le_τ (p : Nat.Primes) : 1 / (p : ℝ) ≤ 2 * A.τ p := by
  have hp := prime_pos p
  have hp1 : (1 : ℝ) ≤ p := by linarith [prime_two_le p]
  have hl : 1 / 2 ≤ Real.log p := by
    have := Real.log_two_gt_d9
    have := Real.log_le_log (by norm_num) (prime_two_le p)
    linarith
  have h1 : (p : ℝ) ^ (A.P.θ - 1 / 2) * p ≥ 1 := by
    rw [mul_comm, ← Real.rpow_one_add' hp.le (by linarith [A.P.θ_pos])]
    exact Real.one_le_rpow hp1 (by linarith [A.P.θ_pos])
  rw [div_le_iff₀ hp]
  unfold τ
  have h0 : 0 ≤ (p : ℝ) ^ (A.P.θ - 1 / 2) := Real.rpow_nonneg hp.le _
  nlinarith

lemma u_le_τ (p : Nat.Primes) : |A.u p| ≤ 2 * A.κ * A.τ p := by
  have h := A.u_le p
  have := A.inv_le_τ p
  have := A.κ_nonneg
  calc |A.u p| ≤ A.κ / p := h
    _ = A.κ * (1 / p) := by ring
    _ ≤ A.κ * (2 * A.τ p) := by gcongr
    _ = _ := by ring

lemma u_le_half (p : Nat.Primes) : |A.u p| ≤ A.κ / 2 := by
  have h := A.u_le p
  have := A.κ_nonneg
  have hp := prime_two_le p
  calc |A.u p| ≤ A.κ / p := h
    _ ≤ A.κ / 2 := div_le_div_of_nonneg_left this two_pos hp

lemma tr_bound {Dp Dm : ι → ℝ → ℂ} (h : A.Γ.Ball Dp Dm) (p : Nat.Primes) :
    |A.tr Dp Dm p| ≤ 2 / Real.pi * A.Γ.η * A.τ p :=
  (Complex.abs_re_le_norm _).trans (A.norm_tC_le h p)

lemma tr_sub_bound {Dp Dm Dp' Dm' : ι → ℝ → ℂ} (h : A.Γ.Ball Dp Dm) (h' : A.Γ.Ball Dp' Dm')
    {ε : ℝ} (hp : ∀ j s, ‖Dp j s - Dp' j s‖ ≤ ε * A.Γ.ℓ j s)
    (hm : ∀ j s, ‖Dm j s - Dm' j s‖ ≤ ε * A.Γ.ℓ j s) (p : Nat.Primes) :
    |A.trace Dp Dm p - A.trace Dp' Dm' p| ≤ (4 / Real.pi * A.Γ.η * ε) * A.τ p := by
  unfold trace tr
  rw [add_sub_add_right_eq_sub, ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ((A.norm_tC_sub_le h h' hp hm p).trans (le_of_eq ?_))
  ring

lemma trace_admissible (hS : A.Small) {Dp Dm : ι → ℝ → ℂ} (h : A.Γ.Ball Dp Dm) :
    A.Admissible (A.trace Dp Dm) := by
  intro p
  have h1 := A.tr_bound h p
  have h2 := A.u_le_τ p
  have h3 := A.u_le_half p
  have h4 := A.τ_le_four p
  have h5 := A.τ_nonneg p
  have hη := hS.η_small3
  have hη0 := A.Γ.η_nonneg
  have hpi := Real.pi_pos
  have hts := A.P.ts_le
  have hk1 := hS.κ_small1
  have hk2 := hS.κ_small2
  have ht : |A.trace Dp Dm p| ≤ |A.tr Dp Dm p| + |A.u p| := abs_add_le _ _
  have e1 : 2 / Real.pi * A.Γ.η ≤ A.P.ts / 8 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hpi]; nlinarith
  have e2 : 2 / Real.pi * A.Γ.η * A.τ p ≤ A.P.ts / 8 * A.τ p :=
    mul_le_mul_of_nonneg_right e1 h5
  constructor
  · nlinarith
  · nlinarith

lemma T_bound (hS : A.Small) {Dp Dm : ι → ℝ → ℂ} (h : A.Γ.Ball Dp Dm) (i : ι) {z : ℂ}
    (hz : A.lo ≤ z.re) : ‖A.T Dp Dm i z‖ ≤ A.c1 + A.cη * (A.Lz i z.im + 1) := by
  unfold T
  have h1 := A.U_bound (A.trace_admissible hS h) i hz
  have h2 := A.Lin_bound i hz
  have h3 := A.Int_bound h i hz
  have e : 2 * A.CH * (A.Lz i z.im + 1) / Real.pi * A.Γ.η = A.cη * (A.Lz i z.im + 1) := by
    unfold cη; ring
  unfold c1
  calc ‖A.U (A.trace Dp Dm) i z + A.Lin i z + A.Int Dp Dm i z‖
      ≤ ‖A.U (A.trace Dp Dm) i z‖ + ‖A.Lin i z‖ + ‖A.Int Dp Dm i z‖ := norm_add₃_le
    _ ≤ _ := by linarith

lemma T_sub_bound (hS : A.Small) {Dp Dm Dp' Dm' : ι → ℝ → ℂ} (h : A.Γ.Ball Dp Dm)
    (h' : A.Γ.Ball Dp' Dm') {ε : ℝ} (hp : ∀ j s, ‖Dp j s - Dp' j s‖ ≤ ε * A.Γ.ℓ j s)
    (hm : ∀ j s, ‖Dm j s - Dm' j s‖ ≤ ε * A.Γ.ℓ j s) (i : ι) {z : ℂ} (hz : A.lo ≤ z.re) :
    ‖A.T Dp Dm i z - A.T Dp' Dm' i z‖ ≤ ε / 2 * A.Γ.ℓ i z.im := by
  have hε : 0 ≤ ε := by
    have := (norm_nonneg _).trans (hp i 0)
    exact nonneg_of_mul_nonneg_left this (A.Γ.ℓ_pos i 0)
  have h1 := A.U_sub_bound (A.trace_admissible hS h) (A.trace_admissible hS h')
    (A.tr_sub_bound h h' hp hm) i hz
  have h3 := A.Int_sub_bound h h' hp hm i hz
  have e : A.T Dp Dm i z - A.T Dp' Dm' i z =
      (A.U (A.trace Dp Dm) i z - A.U (A.trace Dp' Dm') i z) +
        (A.Int Dp Dm i z - A.Int Dp' Dm' i z) := by unfold T; ring
  rw [e]
  have hL := A.Lz_le i z.im
  have hL0 := A.Lz_nonneg i z.im
  have hℓ := A.Γ.ℓ_one i z.im
  have hη := A.Γ.η_nonneg
  have hpi := Real.pi_pos
  have hCU := A.CU_nonneg
  have hCH := A.CH_nonneg
  have hs := hS.η_small2
  have k1 : 4 / Real.pi * A.Γ.η * ε * A.CU ≤ ε * (4 / Real.pi * A.Γ.η * A.CU) * A.Γ.ℓ i z.im := by
    have : 0 ≤ ε * (4 / Real.pi * A.Γ.η * A.CU) := by positivity
    nlinarith
  have k2 : 4 * A.CH * ε * (A.Lz i z.im + 1) / Real.pi * A.Γ.η ≤
      ε * (4 / Real.pi * A.Γ.η * (2 * A.CH)) * A.Γ.ℓ i z.im := by
    have : 0 ≤ ε * (4 / Real.pi * A.Γ.η * A.CH) := by positivity
    have e2 : 4 * A.CH * ε * (A.Lz i z.im + 1) / Real.pi * A.Γ.η =
        ε * (4 / Real.pi * A.Γ.η * A.CH) * (A.Lz i z.im + 1) := by ring
    rw [e2]
    nlinarith
  have k3 : ε * (4 / Real.pi * A.Γ.η * A.CU) * A.Γ.ℓ i z.im +
      ε * (4 / Real.pi * A.Γ.η * (2 * A.CH)) * A.Γ.ℓ i z.im ≤ ε / 2 * A.Γ.ℓ i z.im := by
    have : ε * (4 / Real.pi * A.Γ.η * A.CU) + ε * (4 / Real.pi * A.Γ.η * (2 * A.CH)) ≤ ε / 2 := by
      nlinarith
    nlinarith
  calc _ ≤ ‖A.U (A.trace Dp Dm) i z - A.U (A.trace Dp' Dm') i z‖ +
        ‖A.Int Dp Dm i z - A.Int Dp' Dm' i z‖ := norm_add_le _ _
    _ ≤ _ := by linarith

lemma T_differentiableOn (hS : A.Small) {Dp Dm : ι → ℝ → ℂ} (h : A.Γ.Ball Dp Dm) (i : ι) :
    DifferentiableOn ℂ (A.T Dp Dm i) {z | A.lo < z.re} := by
  unfold T
  exact ((A.U_differentiableOn (A.trace_admissible hS h) i).add (A.Lin_differentiableOn i)).add
    (A.Int_differentiableOn h i)

lemma T_le (hS : A.Small) {Dp Dm : ι → ℝ → ℂ} (h : A.Γ.Ball Dp Dm) (i : ι) {z : ℂ}
    (hz : A.lo ≤ z.re) : ‖A.T Dp Dm i z‖ ≤ A.P.r * A.Γ.ℓ i z.im := by
  have h1 := A.T_bound hS h i hz
  have hℓ := hS.ℓ_big i z.im
  have hL := A.Lz_le i z.im
  have hℓ1 := A.Γ.ℓ_one i z.im
  have hr := A.P.r_pos
  have hrc := A.rc_pos
  have hrc1 := A.rc_le
  have hc1 := A.c1_nonneg
  have hcη := A.cη_nonneg
  have hs := hS.η_small1
  have e1 : A.c1 ≤ A.P.r * A.rc / 2 * A.Γ.ℓ i z.im := by
    rw [div_le_iff₀ (by positivity)] at hℓ
    nlinarith
  have e2 : A.cη * (A.Lz i z.im + 1) ≤ A.cη * (2 * A.Γ.ℓ i z.im) := by
    apply mul_le_mul_of_nonneg_left _ hcη; linarith
  have e3 : A.P.r * A.rc ≤ A.P.r := by nlinarith
  nlinarith

lemma T_deriv_le (hS : A.Small) {Dp Dm : ι → ℝ → ℂ} (h : A.Γ.Ball Dp Dm) (i : ι) {z : ℂ}
    (hz : -A.P.θ ≤ z.re) : ‖deriv (A.T Dp Dm i) z‖ ≤ A.P.r * A.Γ.ℓ i z.im := by
  have hrc := A.rc_pos
  have hrc1 := A.rc_le
  have hsub : closedBall z A.rc ⊆ {w : ℂ | A.lo < w.re} := by
    intro w hw
    rw [mem_closedBall, Complex.dist_eq] at hw
    have := Complex.abs_re_le_norm (w - z)
    rw [Complex.sub_re] at this
    have := neg_abs_le (w.re - z.re)
    show A.lo < w.re
    rw [A.lo_eq]
    linarith
  have hd := (A.T_differentiableOn hS h i).diffContOnCl_ball hsub
  have hC : ∀ w ∈ sphere z A.rc, ‖A.T Dp Dm i w‖ ≤ A.c1 + A.cη * (A.Lz i z.im + 2) := by
    intro w hw
    rw [mem_sphere, Complex.dist_eq] at hw
    refine (A.T_bound hS h i (le_of_lt (hsub (sphere_subset_closedBall
      (by rw [mem_sphere, Complex.dist_eq]; exact hw))))).trans ?_
    have h1 := A.Lz_le_add i w.im z.im
    have h2 : |w.im - z.im| ≤ ‖w - z‖ := by rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _
    have := A.cη_nonneg
    have : A.Lz i w.im + 1 ≤ A.Lz i z.im + 2 := by linarith
    gcongr
  refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hrc hd hC).trans ?_
  have hℓ := hS.ℓ_big i z.im
  have hL := A.Lz_le i z.im
  have hℓ1 := A.Γ.ℓ_one i z.im
  have hr := A.P.r_pos
  have hc1 := A.c1_nonneg
  have hcη := A.cη_nonneg
  have hs := hS.η_small1
  rw [div_le_iff₀ hrc]
  have e1 : A.c1 ≤ A.P.r * A.rc / 2 * A.Γ.ℓ i z.im := by
    rw [div_le_iff₀ (by positivity)] at hℓ
    nlinarith
  have e2 : A.cη * (A.Lz i z.im + 2) ≤ A.cη * (3 * A.Γ.ℓ i z.im) := by
    apply mul_le_mul_of_nonneg_left _ hcη; linarith
  nlinarith

end Data

end Selberg.Reflection
