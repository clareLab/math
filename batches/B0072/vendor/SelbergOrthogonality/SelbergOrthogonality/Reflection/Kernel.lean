-- Changed for B0072: ported to Lean v4.36.0 and Mathlib fc4f59e5.
module

public import SelbergOrthogonality.Reflection.Identity
public import Theorems.Riemann
public import Mathlib
public import SelbergOrthogonality.Reflection.ZetaLogDerivative
public import Mathlib.Analysis.Complex.Convex

@[expose] public section

noncomputable section

open Complex Filter Set Topology Metric LSeries ArithmeticFunction
open scoped ComplexConjugate LSeries.notation

namespace Selberg.Reflection

def ppT (m : ℕ) (u : ℂ) (x : Nat.Primes × ℕ) : ℂ :=
  (Real.log x.1 : ℂ) / ((x.1 ^ (x.2 + m) : ℕ) : ℂ) ^ u

def ppB (m : ℕ) (y : ℝ) (x : Nat.Primes × ℕ) : ℝ :=
  Real.log x.1 * (x.1 : ℝ) ^ (-(m * y)) * ((2 : ℝ) ^ (-y)) ^ x.2

lemma ppB_nonneg (m : ℕ) (y : ℝ) (x : Nat.Primes × ℕ) : 0 ≤ ppB m y x := by
  have hp1 : (1 : ℝ) ≤ x.1 := by exact_mod_cast x.1.prop.one_lt.le
  unfold ppB
  have := Real.log_nonneg hp1
  positivity

lemma ppT_norm (m : ℕ) {u : ℂ} {y : ℝ} (hy : 0 < y) (hyu : y ≤ u.re) (x : Nat.Primes × ℕ) :
    ‖ppT m u x‖ ≤ ppB m y x := by
  obtain ⟨p, k⟩ := x
  have hp1 : (1 : ℝ) < p := by exact_mod_cast p.prop.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hlog : 0 ≤ Real.log p := Real.log_nonneg hp1.le
  have hn : 0 < (p : ℕ) ^ (k + m) := pow_pos p.prop.pos _
  simp only [ppT, ppB]
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog,
    norm_natCast_cpow_of_pos hn, div_eq_mul_inv, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hlog
  have e : (((p : ℕ) ^ (k + m) : ℕ) : ℝ) ^ u.re = (p : ℝ) ^ (((k + m : ℕ) : ℝ) * u.re) := by
    rw [Real.rpow_natCast_mul hp0.le, Nat.cast_pow]
  rw [e, ← Real.rpow_neg hp0.le]
  have h2p : (2 : ℝ) ≤ p := by exact_mod_cast p.prop.two_le
  calc (p : ℝ) ^ (-(((k + m : ℕ) : ℝ) * u.re))
      ≤ (p : ℝ) ^ (-(m * y) + -(k * y)) := by
        refine Real.rpow_le_rpow_of_exponent_le hp1.le ?_
        push_cast
        nlinarith [k.cast_nonneg (α := ℝ), m.cast_nonneg (α := ℝ)]
    _ = (p : ℝ) ^ (-(m * y)) * ((p : ℝ) ^ (-y)) ^ k := by
        rw [Real.rpow_add hp0, ← Real.rpow_mul_natCast hp0.le]
        ring_nf
    _ ≤ (p : ℝ) ^ (-(m * y)) * ((2 : ℝ) ^ (-y)) ^ k := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ k) (by positivity)
        exact Real.rpow_le_rpow_of_nonpos (by norm_num) h2p (by linarith)

lemma ppB_summable (m : ℕ) {y : ℝ} (hy : 0 < y) (hmy : 1 < m * y) : Summable (ppB m y) :=
  (summable_log_rpow hmy).mul_of_nonneg
    (summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)))
    (fun p => mul_nonneg (Real.log_nonneg (by exact_mod_cast p.prop.one_lt.le))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (fun k => by positivity)

def ppA (a : ℕ → ℂ) (m : ℕ) (u : ℂ) (x : Nat.Primes × ℕ) : ℂ := a x.1 ^ (x.2 + m) * ppT m u x

lemma ppA_norm {a : ℕ → ℂ} (ha : ∀ p : Nat.Primes, ‖a p‖ ≤ 1) (m : ℕ) {u : ℂ} {y : ℝ}
    (hy : 0 < y) (hyu : y ≤ u.re) (x : Nat.Primes × ℕ) : ‖ppA a m u x‖ ≤ ppB m y x := by
  rw [ppA, norm_mul, norm_pow]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (ha x.1))).trans
    (ppT_norm m hy hyu x)

lemma ppA_summable {a : ℕ → ℂ} (ha : ∀ p : Nat.Primes, ‖a p‖ ≤ 1) (m : ℕ) {u : ℂ} {y : ℝ}
    (hy : 0 < y) (hmy : 1 < m * y) (hyu : y ≤ u.re) : Summable (ppA a m u) :=
  Summable.of_norm_bounded (ppB_summable m hy hmy) (ppA_norm ha m hy hyu)

def PpG (a : ℕ → ℂ) (u : ℂ) : ℂ := ∑' x, ppA a 2 u x

lemma PpG_norm {a : ℕ → ℂ} (ha : ∀ p : Nat.Primes, ‖a p‖ ≤ 1) {u : ℂ} {y : ℝ} (hy : 1 / 2 < y)
    (hyu : y ≤ u.re) : ‖PpG a u‖ ≤ ∑' x, ppB 2 y x :=
  tsum_of_norm_bounded (ppB_summable 2 (by linarith) (by push_cast; linarith)).hasSum
    (ppA_norm ha 2 (by linarith) hyu)

lemma PpG_diff {a : ℕ → ℂ} (ha : ∀ p : Nat.Primes, ‖a p‖ ≤ 1) :
    DifferentiableOn ℂ (PpG a) {u | 1 / 2 < u.re} := by
  intro w hw
  have hw' : 1 / 2 < w.re := hw
  set y := (w.re + 1 / 2) / 2 with hy
  have hU : IsOpen {u : ℂ | y < u.re} := isOpen_lt continuous_const continuous_re
  have hd : DifferentiableOn ℂ (fun u => ∑' x, ppA a 2 u x) {u : ℂ | y < u.re} := by
    refine differentiableOn_tsum_of_summable_norm
      (ppB_summable 2 (y := y) (by linarith) (by push_cast; linarith)) (fun x => ?_) hU
      (fun x u hu => ppA_norm ha 2 (by linarith) (le_of_lt hu) x)
    intro u _
    have hn : (((x.1 : ℕ) ^ (x.2 + 2) : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast (pow_pos x.1.prop.pos _).ne'
    refine DifferentiableAt.differentiableWithinAt ?_
    exact (differentiableAt_const _).mul ((differentiableAt_const _).div
      (differentiableAt_id.const_cpow (Or.inl hn)) (fun h => hn ((cpow_eq_zero_iff _ _).1 h).1))
  exact (hd.differentiableAt (hU.mem_nhds (by show y < w.re; linarith))).differentiableWithinAt

lemma split_gen {a : ℕ → ℂ} (hpow : ∀ (p : Nat.Primes) (k : ℕ), a ((p : ℕ) ^ (k + 1)) = a p ^ (k + 1))
    (ha : ∀ p : Nat.Primes, ‖a p‖ ≤ 1) {u : ℂ} (hu : 1 < u.re) :
    LSeries (fun n => a n * Λ n) u =
      (∑' p : Nat.Primes, a p * (Real.log p : ℂ) * (p : ℂ) ^ (-u)) + PpG a u := by
  have hs1 : Summable (ppA a 1 u) :=
    ppA_summable ha 1 (y := u.re) (by linarith) (by simpa using hu) le_rfl
  have hs2 : Summable (ppA a 2 u) :=
    ppA_summable ha 2 (y := u.re) (by linarith) (by push_cast; linarith) le_rfl
  have hinj : Function.Injective (fun x : Nat.Primes × ℕ => (x.1 : ℕ) ^ (x.2 + 1)) := by
    rintro ⟨p, k⟩ ⟨q, l⟩ h
    obtain ⟨h1, h2⟩ := Nat.Prime.pow_inj p.prop q.prop h
    simp only [Prod.mk.injEq]
    exact ⟨Subtype.ext h1, h2⟩
  have hsupp : Function.support (term (fun n => a n * Λ n) u) ⊆
      range (fun x : Nat.Primes × ℕ => (x.1 : ℕ) ^ (x.2 + 1)) := by
    intro n hn
    rw [Function.mem_support] at hn
    have hn0 : n ≠ 0 := by rintro rfl; exact hn (term_zero _ _)
    rw [term_of_ne_zero hn0] at hn
    have hΛ : Λ n ≠ 0 := by intro h; apply hn; simp [h]
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).1 (vonMangoldt_ne_zero_iff.1 hΛ)
    exact ⟨(⟨p, hp⟩, k - 1), by simp only; congr 1; omega⟩
  have e : ∀ x : Nat.Primes × ℕ, term (fun n => a n * Λ n) u ((x.1 : ℕ) ^ (x.2 + 1)) =
      ppA a 1 u x := by
    rintro ⟨p, k⟩
    rw [term_of_ne_zero (pow_ne_zero _ p.prop.ne_zero), ppA, ppT, hpow,
      vonMangoldt_apply_pow (Nat.succ_ne_zero k), vonMangoldt_apply_prime p.prop, mul_div_assoc]
  rw [LSeries, ← hinj.tsum_eq hsupp]
  simp only [e]
  rw [hs1.tsum_prod]
  have hk : ∀ p : Nat.Primes, ∑' k, ppA a 1 u (p, k) = ppA a 1 u (p, 0) + ∑' k, ppA a 2 u (p, k) :=
    fun p => by rw [(hs1.prod_factor p).tsum_eq_zero_add]; rfl
  have h0 : Summable (fun p : Nat.Primes => ppA a 1 u (p, 0)) :=
    hs1.comp_injective (i := fun p : Nat.Primes => (p, 0)) (fun a b h => (Prod.ext_iff.1 h).1)
  rw [tsum_congr hk, h0.tsum_add hs2.prod, PpG, hs2.tsum_prod]
  congr 1
  refine tsum_congr fun p => ?_
  simp [ppA, ppT, cpow_neg, div_eq_mul_inv, mul_assoc]

lemma one_norm : ∀ p : Nat.Primes, ‖(fun _ : ℕ => (1 : ℂ)) p‖ ≤ 1 := fun _ => by simp

lemma vonMangoldt_split {u : ℂ} (hu : 1 < u.re) :
    L ↗Λ u = (∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-u)) + PpG (fun _ => 1) u := by
  have h := split_gen (a := fun _ => 1) (fun _ _ => (one_pow _).symm) one_norm hu
  simp only [one_mul] at h
  exact h

lemma LS_le_two {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1) {w : ℂ} (hw : 2 ≤ w.re) :
    ‖LSeries (fun n => a n * Λ n) w‖ ≤ ∑' n, ‖term (fun n => (Λ n : ℂ)) 2 n‖ := by
  have hsum2 : Summable fun n => ‖term (fun n => (Λ n : ℂ)) 2 n‖ :=
    (LSeriesSummable_vonMangoldt (by norm_num : 1 < (2 : ℂ).re)).norm
  have hle : ∀ n, ‖term (fun n => a n * Λ n) w n‖ ≤ ‖term (fun n => (Λ n : ℂ)) 2 n‖ := by
    intro n
    refine le_trans ?_ (norm_term_le_of_re_le_re _ (by simpa using hw) n)
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [term_of_ne_zero hn, term_of_ne_zero hn, norm_div, norm_div, norm_mul]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (ha n)) (norm_nonneg _)
  have hsumw : Summable fun n => ‖term (fun n => a n * Λ n) w n‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hsum2
  rw [LSeries]
  exact (norm_tsum_le_tsum_norm hsumw).trans (Summable.tsum_le_tsum hle hsumw hsum2)

lemma conj_npow (p : Nat.Primes) (u : ℂ) : conj ((p : ℂ) ^ (-conj u)) = (p : ℂ) ^ (-u) := by
  have harg : ((p : ℕ) : ℂ).arg ≠ Real.pi := by rw [natCast_arg]; exact Real.pi_ne_zero.symm
  rw [← map_neg, cpow_conj _ _ harg, conj_natCast, conj_conj]

lemma H_bar_of {ι : Type*} [DecidableEq ι] (X : Chars ι) (H : ι → ι → ℂ → ℂ)
    (hsum : ∀ i j u, 1 < u.re → H i j u =
      (∑' p : Nat.Primes, X.val i p * conj (X.val j p) * (Real.log p : ℂ) * (p : ℂ) ^ (-u)) -
        if i = j then 1 / (u - 1) else 0)
    (hholo : ∀ i j, DifferentiableOn ℂ (H i j) {u | 1 / 2 < u.re}) (i j : ι) {u : ℂ}
    (hu : 1 / 2 < u.re) : H (X.bar i) (X.bar j) (conj u) = conj (H i j u) := by
  set U : Set ℂ := {u | 1 / 2 < u.re}
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_re
  have hF : DifferentiableOn ℂ (fun w => conj (H i j (conj w))) U := by
    intro w hw
    have hw' : conj w ∈ U := by simpa [U] using hw
    have h := (((hholo i j).differentiableAt (hUo.mem_nhds hw')).conj_conj)
    rw [conj_conj] at h
    exact h.differentiableWithinAt
  have hinj : X.bar i = X.bar j ↔ i = j :=
    ⟨fun h => by rw [← X.bar_bar i, h, X.bar_bar], fun h => by rw [h]⟩
  have heq : EqOn (fun w => conj (H i j (conj w))) (H (X.bar i) (X.bar j)) U := by
    refine (hF.analyticOnNhd hUo).eqOn_of_preconnected_of_eventuallyEq
      ((hholo _ _).analyticOnNhd hUo) (convex_halfSpace_re_gt (1 / 2)).isPreconnected (z₀ := 2)
      (by show (1 : ℝ) / 2 < (2 : ℂ).re; norm_num) ?_
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with w hw
    have hw' : 1 < (conj w).re := by simpa using hw
    show conj (H i j (conj w)) = H (X.bar i) (X.bar j) w
    rw [hsum _ _ _ hw', hsum _ _ _ hw, map_sub, conj_tsum]
    congr 1
    · refine tsum_congr fun p => ?_
      simp only [map_mul, conj_conj, conj_ofReal, X.val_bar, conj_npow]
    · by_cases h : i = j
      · simp [h]
      · simp [h, hinj]
  have h := heq (show conj u ∈ U by simpa [U] using hu)
  simp only [conj_conj] at h
  exact h.symm

lemma cl_nonneg {ρ A B : ℝ} (hρ : 0 < ρ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ (1 + 1 / ρ) * (A + (A * Real.log (1 + ρ) + B) / Real.log 2) := by
  have h1 : 0 ≤ 1 + 1 / ρ := by have := one_div_pos.2 hρ; linarith
  have h2 : 0 ≤ A * Real.log (1 + ρ) + B :=
    add_nonneg (mul_nonneg hA (Real.log_nonneg (by linarith))) hB
  exact mul_nonneg h1 (add_nonneg hA (div_nonneg h2 (Real.log_pos (by norm_num)).le))

lemma cauchy_log {F : ℂ → ℂ} {σ₁ ρ A B K : ℝ} (hρ : 0 < ρ) (hσ₁ : 1 / 2 < σ₁)
    (hF : DifferentiableOn ℂ F {u | 1 / 2 < u.re}) (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 1 ≤ K)
    (hH : ∀ w : ℂ, σ₁ ≤ w.re → ‖F w‖ ≤ A * Real.log (K * (2 + |w.im|)) + B) {u : ℂ}
    (hu : σ₁ + ρ ≤ u.re) :
    ‖F u‖ + ‖deriv F u‖ ≤
      (1 + 1 / ρ) * (A + (A * Real.log (1 + ρ) + B) / Real.log 2) *
        Real.log (K * (2 + |u.im|)) := by
  have hK0 : 0 < K := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set E := A * Real.log (1 + ρ) + B with hEdef
  have hE : 0 ≤ E := add_nonneg (mul_nonneg hA (Real.log_nonneg (by linarith))) hB
  set Bq := E / Real.log 2 with hBq
  set Lg := Real.log (K * (2 + |u.im|)) with hLg
  have hL : Real.log 2 ≤ Lg := Real.log_le_log (by norm_num)
    (by nlinarith [abs_nonneg u.im, mul_nonneg (sub_nonneg.2 hK) (abs_nonneg u.im)])
  have hEB : E ≤ Bq * Lg := by
    rw [hBq, div_mul_eq_mul_div, le_div_iff₀ hl2]
    exact mul_le_mul_of_nonneg_left hL hE
  have hsub : closedBall u ρ ⊆ {w : ℂ | 1 / 2 < w.re} := by
    intro w hw
    have h1 := Complex.abs_re_le_norm (w - u)
    rw [mem_closedBall, dist_eq_norm] at hw
    rw [sub_re] at h1
    show 1 / 2 < w.re
    have := (abs_le.1 (h1.trans hw)).1
    linarith
  have hsph : ∀ w ∈ sphere u ρ, ‖F w‖ ≤ A * Lg + E := by
    intro w hw
    rw [mem_sphere, dist_eq_norm] at hw
    have h1 := Complex.abs_re_le_norm (w - u)
    have h2 := Complex.abs_im_le_norm (w - u)
    rw [sub_re, hw] at h1
    rw [sub_im, hw] at h2
    have hre : σ₁ ≤ w.re := by have := (abs_le.1 h1).1; linarith
    have him : |w.im| ≤ |u.im| + ρ := by
      have := abs_sub_abs_le_abs_sub w.im u.im
      linarith
    have hlog : Real.log (K * (2 + |w.im|)) ≤ Lg + Real.log (1 + ρ) := by
      rw [hLg, ← Real.log_mul (mul_pos hK0 (by positivity)).ne' (by linarith : (0 : ℝ) < 1 + ρ).ne']
      refine Real.log_le_log (mul_pos hK0 (by positivity)) ?_
      have : 2 + |w.im| ≤ (2 + |u.im|) * (1 + ρ) := by nlinarith [abs_nonneg u.im]
      calc K * (2 + |w.im|) ≤ K * ((2 + |u.im|) * (1 + ρ)) :=
            mul_le_mul_of_nonneg_left this hK0.le
        _ = K * (2 + |u.im|) * (1 + ρ) := by ring
    have := hH w hre
    have := mul_le_mul_of_nonneg_left hlog hA
    linarith
  have hd := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ (hF.diffContOnCl_ball hsub) hsph
  have h0 := hH u (by linarith)
  have hBE : B ≤ E := by
    have := mul_nonneg hA (Real.log_nonneg (show (1 : ℝ) ≤ 1 + ρ by linarith))
    linarith
  have h3 : (A * Lg + E) / ρ ≤ (A * Lg + Bq * Lg) / ρ :=
    div_le_div_of_nonneg_right (by linarith) hρ.le
  have e : (1 + 1 / ρ) * (A + Bq) * Lg = (A * Lg + Bq * Lg) + (A * Lg + Bq * Lg) / ρ := by
    field_simp
  rw [e]
  linarith

lemma logderiv_zeta1 {s : ℂ} (hs : s ≠ 1) (hζ : riemannZeta₁ s ≠ 0) :
    deriv riemannZeta s / riemannZeta s =
      deriv riemannZeta₁ s / riemannZeta₁ s - (s - 1)⁻¹ := by
  have h0 : s - 1 ≠ 0 := sub_ne_zero.2 hs
  have h1 : HasDerivAt (fun w : ℂ ↦ (w - 1)⁻¹) (-((s - 1) ^ 2)⁻¹) s := by
    refine HasDerivAt.congr_deriv (((hasDerivAt_id s).sub_const 1).inv h0) ?_
    simp [neg_div]
  have h2 : HasDerivAt riemannZeta₁ (deriv riemannZeta₁ s) s :=
    differentiable_riemannZeta₁.differentiableAt.hasDerivAt
  have h3 : HasDerivAt riemannZeta
      (-((s - 1) ^ 2)⁻¹ * riemannZeta₁ s + (s - 1)⁻¹ * deriv riemannZeta₁ s) s := by
    refine (h1.mul h2).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hs] with w hw
    exact riemannZeta_eq_inv_sub_mul hw
  rw [h3.deriv, riemannZeta_eq_inv_sub_mul hs]
  field_simp
  ring

lemma zeta1_ne {u : ℂ} (hu : 1 / 2 < u.re) : riemannZeta₁ u ≠ 0 := by
  by_cases h1 : u = 1
  · subst h1; simp
  intro h
  apply Selberg.Reflection.riemannZeta_ne_zero_of_half_lt_re Theorems.riemannHypothesis hu h1
  rw [riemannZeta_eq_inv_sub_mul h1, h, mul_zero]

def Hz (u : ℂ) : ℂ := -(deriv riemannZeta₁ u / riemannZeta₁ u) - PpG (fun _ => 1) u

lemma Hz_eq {u : ℂ} (hu : 1 < u.re) :
    Hz u = (∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-u)) - 1 / (u - 1) := by
  have h1 : u ≠ 1 := by rintro rfl; simp at hu
  have h0 := zeta1_ne (u := u) (by linarith)
  have := LSeries_vonMangoldt_eq_deriv_riemannZeta_div hu
  rw [vonMangoldt_split hu, neg_div, logderiv_zeta1 h1 h0] at this
  rw [Hz]
  linear_combination (-1 : ℂ) * this

lemma Hz_diff : DifferentiableOn ℂ Hz {u | 1 / 2 < u.re} := by
  intro u hu
  have hA : AnalyticAt ℂ riemannZeta₁ u := differentiable_riemannZeta₁.analyticAt u
  have h1 : DifferentiableAt ℂ (fun u => -(deriv riemannZeta₁ u / riemannZeta₁ u)) u :=
    (hA.deriv.differentiableAt.div hA.differentiableAt (zeta1_ne hu)).neg
  exact h1.differentiableWithinAt.sub (PpG_diff one_norm u hu)

lemma zeta_logderiv_le_two {w : ℂ} (hw : 2 ≤ w.re) :
    ‖deriv riemannZeta w / riemannZeta w‖ ≤ ∑' n, ‖term (fun n => (Λ n : ℂ)) 2 n‖ := by
  have e := LSeries_vonMangoldt_eq_deriv_riemannZeta_div (by linarith : 1 < w.re)
  rw [neg_div] at e
  rw [← norm_neg, ← e]
  simpa using LS_le_two (a := fun _ => 1) (fun _ => by simp) hw

lemma zeta1_bound {σ₁ : ℝ} (hσ : 1 / 2 < σ₁) : ∃ A, 0 ≤ A ∧ ∀ w : ℂ, σ₁ ≤ w.re →
    ‖deriv riemannZeta₁ w / riemannZeta₁ w‖ ≤ A * Real.log (2 + |w.im|) := by
  obtain ⟨C, hC0, hC⟩ := Selberg.Reflection.exists_norm_deriv_riemannZeta_div_le_log Theorems.riemannHypothesis hσ
  set K : Set ℂ := Icc σ₁ 2 ×ℂ Icc (-3) 3
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hcont : ContinuousOn (fun w => deriv riemannZeta₁ w / riemannZeta₁ w) K := by
    intro w hw
    have hw' : 1 / 2 < w.re := by
      have := (mem_reProdIm.1 hw).1.1
      linarith
    have hA := differentiable_riemannZeta₁.analyticAt w
    exact (hA.deriv.continuousAt.div hA.continuousAt (zeta1_ne hw')).continuousWithinAt
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
  set c2 := ∑' n, ‖term (fun n => (Λ n : ℂ)) 2 n‖ with hc2def
  have hc2 : 0 ≤ c2 := tsum_nonneg fun _ => norm_nonneg _
  set K0 := c2 + 1 + |M| + 1 / 3 with hK0def
  have hK0 : 0 ≤ K0 := by positivity
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have key : ∀ w : ℂ, σ₁ ≤ w.re →
      ‖deriv riemannZeta₁ w / riemannZeta₁ w‖ ≤ K0 + C * Real.log (2 + |w.im|) := by
    intro w hw
    have hlogt : 0 ≤ Real.log (2 + |w.im|) := Real.log_nonneg (by linarith [abs_nonneg w.im])
    have hCl : 0 ≤ C * Real.log (2 + |w.im|) := mul_nonneg hC0.le hlogt
    have hw0 := zeta1_ne (u := w) (by linarith)
    by_cases h2 : 2 ≤ w.re
    · have h1 : w ≠ 1 := by rintro rfl; norm_num at h2
      have e := logderiv_zeta1 h1 hw0
      have hinv : ‖(w - 1)⁻¹‖ ≤ 1 := by
        rw [norm_inv]
        refine inv_le_one_of_one_le₀ ?_
        have := Complex.abs_re_le_norm (w - 1)
        rw [sub_re, one_re, abs_of_nonneg (by linarith)] at this
        linarith
      have : deriv riemannZeta₁ w / riemannZeta₁ w = deriv riemannZeta w / riemannZeta w + (w - 1)⁻¹ := by
        rw [e]; ring
      rw [this]
      refine (norm_add_le _ _).trans ?_
      have := zeta_logderiv_le_two h2
      rw [← hc2def] at this
      linarith [abs_nonneg M]
    by_cases h3 : 3 ≤ |w.im|
    · have h1 : w ≠ 1 := by rintro rfl; norm_num at h3
      have e := logderiv_zeta1 h1 hw0
      have hinv : ‖(w - 1)⁻¹‖ ≤ 1 / 3 := by
        rw [norm_inv]
        have := Complex.abs_im_le_norm (w - 1)
        rw [sub_im, one_im, sub_zero] at this
        rw [inv_le_comm₀ (by linarith) (by norm_num)]
        linarith
      have : deriv riemannZeta₁ w / riemannZeta₁ w = deriv riemannZeta w / riemannZeta w + (w - 1)⁻¹ := by
        rw [e]; ring
      rw [this]
      refine (norm_add_le _ _).trans ?_
      have h4 := hC w hw (by linarith) h3
      have h5 : Real.log |w.im| ≤ Real.log (2 + |w.im|) :=
        Real.log_le_log (by linarith) (by linarith)
      have h6 : C * Real.log |w.im| ≤ C * Real.log (2 + |w.im|) := mul_le_mul_of_nonneg_left h5 hC0.le
      linarith [abs_nonneg M]
    · push Not at h2 h3
      have hm : w ∈ K := mem_reProdIm.2 ⟨⟨hw, h2.le⟩, abs_le.1 h3.le⟩
      have := hM w hm
      linarith [le_abs_self M]
  refine ⟨K0 / Real.log 2 + C, by positivity, fun w hw => (key w hw).trans ?_⟩
  have hL : Real.log 2 ≤ Real.log (2 + |w.im|) := Real.log_le_log (by norm_num) (by linarith [abs_nonneg w.im])
  have : K0 ≤ K0 / Real.log 2 * Real.log (2 + |w.im|) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
    exact mul_le_mul_of_nonneg_left hL hK0
  nlinarith

lemma Hz_norm {σ₁ : ℝ} (hσ₁ : 1 / 2 < σ₁) : ∃ A, 0 ≤ A ∧ ∀ w : ℂ, σ₁ ≤ w.re →
    ‖Hz w‖ ≤ A * Real.log (2 + |w.im|) + ∑' x, ppB 2 σ₁ x := by
  obtain ⟨A, hA0, hA⟩ := zeta1_bound hσ₁
  refine ⟨A, hA0, fun w hw => ?_⟩
  rw [Hz]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg]
  exact add_le_add (hA w hw) (PpG_norm one_norm hσ₁ hw)

theorem kernel_zeta {X : Chars Unit} (hval : ∀ i n, X.val i n = 1) (hq : ∀ i, X.q i = 1)
    {σ₀ : ℝ} (hσ : 1 / 2 < σ₀) : ∃ CH, 0 ≤ CH ∧ Nonempty (Kernel X σ₀ CH) := by
  set ρ := (σ₀ - 1 / 2) / 2 with hρdef
  have hρ : 0 < ρ := by rw [hρdef]; linarith
  have hσ₁ : 1 / 2 < σ₀ - ρ := by rw [hρdef]; linarith
  obtain ⟨A, hA0, hA⟩ := Hz_norm hσ₁
  have hB : 0 ≤ ∑' x, ppB 2 (σ₀ - ρ) x := tsum_nonneg (ppB_nonneg 2 _)
  have hsum : ∀ (i j : Unit) (u : ℂ), 1 < u.re → Hz u =
      (∑' p : Nat.Primes, X.val i p * conj (X.val j p) * (Real.log p : ℂ) * (p : ℂ) ^ (-u)) -
        if i = j then 1 / (u - 1) else 0 := fun i j u hu => by
    rw [Hz_eq hu]
    simp [hval]
  refine ⟨_, cl_nonneg hρ hA0 hB, ⟨{
    H := fun _ _ => Hz
    sum_eq := hsum
    holo := fun _ _ => Hz_diff
    H_bar := fun i j u hu => H_bar_of X (fun _ _ => Hz) hsum (fun _ _ => Hz_diff) i j hu
    bound := fun i j u hu => cauchy_log hρ hσ₁ Hz_diff hA0 hB (by simp [hq])
      (fun w hw => by simpa [hq] using hA w hw) (by linarith) }⟩⟩

end Selberg.Reflection
