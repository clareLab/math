module

public import SelbergDefinitions.Reflection.Identity
public import SelbergOrthogonality.Reflection.Strip

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set Topology Metric
open scoped ComplexConjugate

namespace Selberg.Reflection

lemma summable_log_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun p : Nat.Primes => Real.log p * (p : ℝ) ^ (-σ)) := by
  set ε := (σ - 1) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hs : Summable (fun p : Nat.Primes => 1 / ε * (p : ℝ) ^ (ε - σ)) :=
    (Nat.Primes.summable_rpow.mpr (by rw [hε]; linarith)).mul_left _
  refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) hs
  · exact mul_nonneg (Real.log_nonneg (by linarith [Data.prime_two_le p]))
      (Real.rpow_nonneg (Data.prime_pos p).le _)
  · have hp := Data.prime_pos p
    have h1 := Real.log_le_rpow_div hp.le hε0
    calc Real.log p * (p : ℝ) ^ (-σ) ≤ (p : ℝ) ^ ε / ε * (p : ℝ) ^ (-σ) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hp.le _)
      _ = 1 / ε * (p : ℝ) ^ (ε - σ) := by
          rw [sub_eq_add_neg, Real.rpow_add hp]; ring

lemma prime_ne_zero (p : Nat.Primes) : ((p : ℕ) : ℂ) ≠ 0 := by exact_mod_cast p.2.ne_zero

lemma ofReal_log_div_sqrt (p : Nat.Primes) :
    ((Real.log p / Real.sqrt p : ℝ) : ℂ) = (Real.log p : ℂ) * (p : ℂ) ^ (-(1 / 2 : ℂ)) := by
  have hp := Data.prime_pos p
  rw [Complex.ofReal_div, Real.sqrt_eq_rpow, Complex.ofReal_cpow hp.le, Complex.cpow_neg,
    Complex.ofReal_natCast, div_eq_mul_inv]
  push_cast
  ring_nf

namespace Data

variable {ι : Type*} [DecidableEq ι] (A : Data ι)

def apk (i ν : ι) (u : ℂ) (p : Nat.Primes) : ℂ :=
  A.X.val i p * conj (A.X.val ν p) * (Real.log p : ℂ) * (p : ℂ) ^ (-u)

lemma apk_norm (i ν : ι) (u : ℂ) (p : Nat.Primes) :
    ‖A.apk i ν u p‖ ≤ Real.log p * (p : ℝ) ^ (-u.re) := by
  unfold apk
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, norm_prime_cpow, Complex.norm_real,
    Real.norm_of_nonneg (Real.log_nonneg (by linarith [prime_two_le p])), Complex.neg_re]
  have h1 := A.X.val_norm i p
  have h2 := A.X.val_norm ν p
  have h3 : 0 ≤ Real.log p * (p : ℝ) ^ (-u.re) :=
    mul_nonneg (Real.log_nonneg (by linarith [prime_two_le p]))
      (Real.rpow_nonneg (prime_pos p).le _)
  calc ‖A.X.val i p‖ * ‖A.X.val ν p‖ * Real.log p * (p : ℝ) ^ (-u.re)
      = ‖A.X.val i p‖ * ‖A.X.val ν p‖ * (Real.log p * (p : ℝ) ^ (-u.re)) := by ring
    _ ≤ 1 * 1 * (Real.log p * (p : ℝ) ^ (-u.re)) := by gcongr
    _ = _ := by ring

lemma apk_summable (i ν : ι) {u : ℂ} (hu : 1 < u.re) : Summable (A.apk i ν u) :=
  Summable.of_norm_bounded (summable_log_rpow hu) (A.apk_norm i ν u)

lemma apk_tsum (i ν : ι) {u : ℂ} (hu : 1 < u.re) :
    ∑' p, A.apk i ν u p = A.K.H i ν u + if i = ν then 1 / (u - 1) else 0 := by
  rw [A.K.sum_eq i ν u hu]
  unfold apk
  ring

lemma logLocal_succ (T : Nat.Primes → ℝ) (i : ι) (z : ℂ) (p : Nat.Primes) (k : ℕ) :
    A.logLocal T i (1 / 2 + z) p (k + 1) = A.Uterm T i z p k := by
  unfold logLocal Uterm
  push_cast
  ring_nf

lemma logLocal_zero {T : Nat.Primes → ℝ} (hT : A.Admissible T) (i : ι) (s : ℂ) (p : Nat.Primes) :
    A.logLocal T i s p 0 = (T p : ℂ) * (A.X.val i p * (p : ℂ) ^ (-s)) := by
  unfold logLocal
  rw [A.S.s_low p 1 (T p) le_rfl (by norm_num) (hT p).2]
  push_cast
  ring_nf

lemma first_norm {T : Nat.Primes → ℝ} (hT : A.Admissible T) (i : ι) (s : ℂ) (p : Nat.Primes) :
    ‖(T p : ℂ) * (A.X.val i p * (p : ℂ) ^ (-s))‖ ≤
      Real.log p * (p : ℝ) ^ (-(s.re + 1 / 2 - A.P.θ)) := by
  have hp := prime_pos p
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_prime_cpow, Complex.neg_re]
  have h1 := (hT p).1
  have h2 := A.X.val_norm i p
  have h3 : 0 ≤ (p : ℝ) ^ (-s.re) := Real.rpow_nonneg hp.le _
  have h4 := A.τ_nonneg p
  calc |T p| * (‖A.X.val i p‖ * (p : ℝ) ^ (-s.re)) ≤ A.τ p * (1 * (p : ℝ) ^ (-s.re)) := by
        gcongr
    _ = _ := by
        unfold τ
        rw [one_mul, mul_assoc, ← Real.rpow_add hp]
        ring_nf

lemma first_summable {T : Nat.Primes → ℝ} (hT : A.Admissible T) (i : ι) {s : ℂ}
    (hs : 1 / 2 + A.P.θ < s.re) :
    Summable (fun p : Nat.Primes => (T p : ℂ) * (A.X.val i p * (p : ℂ) ^ (-s))) :=
  Summable.of_norm_bounded (summable_log_rpow (by linarith)) (A.first_norm hT i s)

lemma logF_split {T : Nat.Primes → ℝ} (hT : A.Admissible T) (i : ι) {z : ℂ}
    (hz : A.P.θ < z.re) :
    A.LogF T i (1 / 2 + z) =
      ∑' p, (T p : ℂ) * (A.X.val i p * (p : ℂ) ^ (-(1 / 2 + z))) + A.U T i z := by
  have hlo : A.lo ≤ z.re := by
    have := A.rc_pos
    rw [A.lo_eq]; linarith [A.P.θ_pos]
  have h := summable_tsum_tsum_le A.w_summable A.v_summable (A.Uterm_bound hT i hlo)
  have hk : ∀ p, ∑' k, A.logLocal T i (1 / 2 + z) p k =
      (T p : ℂ) * (A.X.val i p * (p : ℂ) ^ (-(1 / 2 + z))) + ∑' k, A.Uterm T i z p k := by
    intro p
    have hs : Summable (A.logLocal T i (1 / 2 + z) p) := by
      rw [← summable_nat_add_iff 1]
      simp_rw [A.logLocal_succ]
      exact h.1 p
    rw [hs.tsum_eq_zero_add, A.logLocal_zero hT]
    simp_rw [A.logLocal_succ]
  unfold LogF U
  simp_rw [hk]
  rw [Summable.tsum_add (A.first_summable hT i (by simp; linarith)) h.2.1]

theorem logF_summable {T : Nat.Primes → ℝ} (hT : A.Admissible T) (i : ι) {s : ℂ}
    (hs : 1 / 2 + A.P.θ < s.re) :
    Summable (fun x : Nat.Primes × ℕ => ‖A.logLocal T i s x.1 x.2‖) := by
  set z := s - 1 / 2 with hzdef
  have hsz : s = 1 / 2 + z := by rw [hzdef]; ring
  have hz : A.P.θ < z.re := by rw [hzdef]; simp; linarith
  have hlo : A.lo ≤ z.re := by
    have := A.rc_pos
    rw [A.lo_eq]; linarith [A.P.θ_pos]
  rw [hsz]
  have hb : ∀ p k, ‖A.logLocal T i (1 / 2 + z) p (k + 1)‖ ≤ 4 * (1 + A.P.CL) * A.w p * A.v k := by
    intro p k; rw [A.logLocal_succ]; exact A.Uterm_bound hT i hlo p k
  have hin : ∀ p, Summable (fun k => ‖A.logLocal T i (1 / 2 + z) p k‖) := by
    intro p
    rw [← summable_nat_add_iff 1]
    exact Summable.of_nonneg_of_le (fun k => norm_nonneg _) (hb p) (A.v_summable.mul_left _)
  refine (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨hin, ?_⟩
  have hW := summable_log_rpow (σ := (1 / 2 + z).re + 1 / 2 - A.P.θ) (by simp; linarith)
  refine Summable.of_nonneg_of_le (fun p => tsum_nonneg fun k => norm_nonneg _) (fun p => ?_)
    (hW.add ((A.w_summable.mul_left (4 * (1 + A.P.CL))).mul_right A.Vsum))
  rw [(hin p).tsum_eq_zero_add, A.logLocal_zero hT]
  refine add_le_add (A.first_norm hT i _ p) ?_
  unfold Vsum
  rw [← tsum_mul_left]
  exact Summable.tsum_le_tsum (hb p) ((summable_nat_add_iff 1).mpr (hin p))
    (A.v_summable.mul_left _)

end Data

namespace Data.Fix

variable {ι : Type*} [DecidableEq ι] {A : Data ι} (F : A.Fix)

lemma f_theta (i : ι) (t : ℝ) : A.Γ.f F.D i (pt A.P.θ t) = A.Γ.fb F.Dp F.Dm i t := by
  unfold GammaData.f GammaData.fb
  rw [F.Rb_eq]

def g (i : ι) (z : ℂ) (p : Nat.Primes) (ν : ι) (t : ℝ) : ℂ :=
  ((Real.log p / Real.sqrt p : ℝ) : ℂ) * A.tCint F.Dp F.Dm p ν t *
    (A.X.val i p * (p : ℂ) ^ (-(1 / 2 + z)))

lemma g_eq (i : ι) (z : ℂ) (p : Nat.Primes) (ν : ι) (t : ℝ) :
    F.g i z p ν t = (2 * Real.pi : ℂ)⁻¹ * (A.Γ.fb F.Dp F.Dm ν t * A.apk i ν (1 + z - pt A.P.θ t) p -
      A.Γ.fb F.Dp F.Dm (A.X.bar ν) t * A.apk i ν (1 + z + pt A.P.θ t) p) := by
  have hp := prime_ne_zero p
  have h1 : (p : ℂ) ^ (-(1 / 2 : ℂ)) * (p : ℂ) ^ (pt A.P.θ t) * (p : ℂ) ^ (-(1 / 2 + z)) =
      (p : ℂ) ^ (-(1 + z - pt A.P.θ t)) := by
    rw [← Complex.cpow_add _ _ hp, ← Complex.cpow_add _ _ hp]; congr 1; ring
  have h2 : (p : ℂ) ^ (-(1 / 2 : ℂ)) * (p : ℂ) ^ (-pt A.P.θ t) * (p : ℂ) ^ (-(1 / 2 + z)) =
      (p : ℂ) ^ (-(1 + z + pt A.P.θ t)) := by
    rw [← Complex.cpow_add _ _ hp, ← Complex.cpow_add _ _ hp]; congr 1; ring
  unfold g Data.tCint Data.apk
  rw [ofReal_log_div_sqrt, ← h1, ← h2]
  ring

lemma W_eq (p : Nat.Primes) (x : ℝ) :
    Real.log p / Real.sqrt p * (p : ℝ) ^ A.P.θ * (p : ℝ) ^ (-(1 / 2 + x)) =
      Real.log p * (p : ℝ) ^ (-(1 + x - A.P.θ)) := by
  have hp := prime_pos p
  rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hp.le, mul_assoc, mul_assoc,
    ← Real.rpow_add hp, ← Real.rpow_add hp]
  ring_nf

lemma g_norm (i : ι) (z : ℂ) (p : Nat.Primes) (ν : ι) (t : ℝ) :
    ‖F.g i z p ν t‖ ≤ 2 / Real.pi * (Real.log p * (p : ℝ) ^ (-(1 + z.re - A.P.θ))) *
      (A.Γ.E ν t * A.Γ.ℓ ν t ^ 2) := by
  have hp := prime_pos p
  have hl : 0 ≤ Real.log p / Real.sqrt p :=
    div_nonneg (Real.log_nonneg (by linarith [prime_two_le p])) (Real.sqrt_nonneg _)
  have h1 := A.tCint_norm_le F.ball p ν t
  have h2 := A.X.val_norm i p
  unfold g
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl, norm_prime_cpow]
  have hre : (-(1 / 2 + z)).re = -(1 / 2 + z.re) := by simp
  rw [hre]
  have hP : 0 ≤ (p : ℝ) ^ (-(1 / 2 + z.re)) := Real.rpow_nonneg hp.le _
  have hpi := Real.pi_pos
  calc Real.log p / Real.sqrt p * ‖A.tCint F.Dp F.Dm p ν t‖ * (‖A.X.val i p‖ * (p : ℝ) ^ (-(1 / 2 + z.re)))
      ≤ Real.log p / Real.sqrt p * (2 * (p : ℝ) ^ A.P.θ / Real.pi * (A.Γ.E ν t * A.Γ.ℓ ν t ^ 2)) *
          (1 * (p : ℝ) ^ (-(1 / 2 + z.re))) := by
        have hE := mul_nonneg (A.Γ.E_nonneg ν t) (sq_nonneg (A.Γ.ℓ ν t))
        have : 0 ≤ (p : ℝ) ^ A.P.θ := Real.rpow_nonneg hp.le _
        gcongr
    _ = 2 / Real.pi * (Real.log p / Real.sqrt p * (p : ℝ) ^ A.P.θ * (p : ℝ) ^ (-(1 / 2 + z.re))) *
          (A.Γ.E ν t * A.Γ.ℓ ν t ^ 2) := by ring
    _ = _ := by rw [W_eq]

lemma g_continuous (i : ι) (z : ℂ) (p : Nat.Primes) (ν : ι) : Continuous (F.g i z p ν) :=
  (continuous_const.mul (A.tCint_meas F.ball p ν)).mul continuous_const

lemma g_integrable (i : ι) (z : ℂ) (p : Nat.Primes) (ν : ι) : Integrable (F.g i z p ν) :=
  ((A.Γ.int ν).const_mul _).mono' (F.g_continuous i z p ν).aestronglyMeasurable
    (Eventually.of_forall (F.g_norm i z p ν))

lemma integral_norm_g_le (i : ι) (z : ℂ) (p : Nat.Primes) (ν : ι) :
    ∫ t, ‖F.g i z p ν t‖ ≤ 2 / Real.pi * (Real.log p * (p : ℝ) ^ (-(1 + z.re - A.P.θ))) *
      ∫ t, A.Γ.E ν t * A.Γ.ℓ ν t ^ 2 := by
  rw [← integral_const_mul]
  exact integral_mono (F.g_integrable i z p ν).norm ((A.Γ.int ν).const_mul _) (F.g_norm i z p ν)

lemma norm_inv_sub_le {z : ℂ} {c : ℝ} (hz : c < z.re) (t : ℝ) :
    ‖(z - pt c t)⁻¹‖ ≤ (z.re - c)⁻¹ := by
  have h : z.re - c ≤ ‖z - pt c t‖ := by
    have := Complex.re_le_norm (z - pt c t)
    simpa using this
  rw [norm_inv]
  exact inv_anti₀ (by linarith) h

lemma norm_inv_add_le {z : ℂ} {c : ℝ} (hc : 0 ≤ c) (hz : c < z.re) (t : ℝ) :
    ‖(z + pt c t)⁻¹‖ ≤ (z.re - c)⁻¹ := by
  have h : z.re - c ≤ ‖z + pt c t‖ := by
    have := Complex.re_le_norm (z + pt c t)
    simp only [Complex.add_re, pt_re] at this
    linarith
  rw [norm_inv]
  exact inv_anti₀ (by linarith) h

lemma Cint_theta_norm (i : ι) {z : ℂ} (hz : A.P.θ < z.re) (t : ℝ) :
    ‖A.Γ.Cint F.D A.P.θ i z t‖ ≤ (2 / (Real.pi * (z.re - A.P.θ))) * (A.Γ.E i t * A.Γ.ℓ i t ^ 2) := by
  have hθ := A.P.θ_pos
  have h1 := A.Γ.norm_fb_le F.ball i t
  have h2 := A.Γ.norm_fb_le F.ball (A.X.bar i) t
  rw [A.Γ.E_bar] at h2
  have k1 := norm_inv_sub_le hz t
  have k2 := norm_inv_add_le hθ.le hz t
  have hE := A.Γ.E_le_sq i t
  have hE0 := A.Γ.E_nonneg i t
  have hd : 0 < z.re - A.P.θ := by linarith
  have hpi := Real.pi_pos
  unfold GammaData.Cint
  rw [F.f_theta, F.f_theta, norm_mul, norm_two_pi_inv, div_eq_mul_inv, div_eq_mul_inv]
  have key : ‖A.Γ.fb F.Dp F.Dm i t * (z - pt A.P.θ t)⁻¹ -
      A.Γ.fb F.Dp F.Dm (A.X.bar i) t * (z + pt A.P.θ t)⁻¹‖ ≤ 4 * A.Γ.E i t * (z.re - A.P.θ)⁻¹ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have hi : 0 ≤ (z.re - A.P.θ)⁻¹ := inv_nonneg.mpr hd.le
    have e1 := mul_le_mul h1 k1 (norm_nonneg _) (by linarith)
    have e2 := mul_le_mul h2 k2 (norm_nonneg _) (by linarith)
    linarith
  calc (2 * Real.pi)⁻¹ * ‖_‖ ≤ (2 * Real.pi)⁻¹ * (4 * A.Γ.E i t * (z.re - A.P.θ)⁻¹) := by gcongr
    _ = (2 / (Real.pi * (z.re - A.P.θ))) * A.Γ.E i t := by field_simp; ring
    _ ≤ _ := by gcongr

lemma Cint_theta_continuous (i : ι) {z : ℂ} (hz : A.P.θ < z.re) :
    Continuous (A.Γ.Cint F.D A.P.θ i z) := by
  have hθ := A.P.θ_pos
  have e : A.Γ.Cint F.D A.P.θ i z = fun t => (2 * Real.pi : ℂ)⁻¹ *
      (A.Γ.fb F.Dp F.Dm i t / (z - pt A.P.θ t) -
        A.Γ.fb F.Dp F.Dm (A.X.bar i) t / (z + pt A.P.θ t)) := by
    funext t; unfold GammaData.Cint; rw [F.f_theta, F.f_theta]
  rw [e]
  have c1 : Continuous fun t : ℝ => z - pt A.P.θ t := by unfold pt; fun_prop
  have c2 : Continuous fun t : ℝ => z + pt A.P.θ t := by unfold pt; fun_prop
  refine continuous_const.mul ((Continuous.div (A.Γ.fb_continuous F.ball i) c1 ?_).sub
    (Continuous.div (A.Γ.fb_continuous F.ball (A.X.bar i)) c2 ?_))
  · intro t h
    have := congrArg Complex.re h
    simp at this; linarith
  · intro t h
    have := congrArg Complex.re h
    simp at this; linarith

lemma Cint_theta_integrable (i : ι) {z : ℂ} (hz : A.P.θ < z.re) :
    Integrable (A.Γ.Cint F.D A.P.θ i z) :=
  ((A.Γ.int i).const_mul _).mono' (F.Cint_theta_continuous i hz).aestronglyMeasurable
    (Eventually.of_forall (F.Cint_theta_norm i hz))

lemma tsum_g (i : ι) {z : ℂ} (hz : A.P.θ < z.re) (ν : ι) (t : ℝ) :
    ∑' p, F.g i z p ν t = A.Iint F.Dp F.Dm i z ν t +
      if i = ν then A.Γ.Cint F.D A.P.θ i z t else 0 := by
  have hθ := A.P.θ_pos
  have hu1 : 1 < (1 + z - pt A.P.θ t).re := by simp; linarith
  have hu2 : 1 < (1 + z + pt A.P.θ t).re := by simp; linarith
  simp_rw [F.g_eq]
  rw [tsum_mul_left, Summable.tsum_sub ((A.apk_summable i ν hu1).mul_left _)
    ((A.apk_summable i ν hu2).mul_left _), tsum_mul_left, tsum_mul_left, A.apk_tsum i ν hu1,
    A.apk_tsum i ν hu2]
  have e1 : 1 + z - pt A.P.θ t - 1 = z - pt A.P.θ t := by ring
  have e2 : 1 + z + pt A.P.θ t - 1 = z + pt A.P.θ t := by ring
  rw [e1, e2]
  unfold Data.Iint GammaData.Cint
  split_ifs with h
  · subst h
    rw [F.f_theta, F.f_theta]
    ring
  · ring

theorem sum_tr (i : ι) {z : ℂ} (hz : A.P.θ < z.re) :
    ∑' p, (A.tr F.Dp F.Dm p : ℂ) * (A.X.val i p * (p : ℂ) ^ (-(1 / 2 + z))) =
      A.Int F.Dp F.Dm i z + A.Γ.Cc F.D A.P.θ i z := by
  have hσ : 1 < 1 + z.re - A.P.θ := by linarith
  have hW := summable_log_rpow hσ
  have hW0 : ∀ p : Nat.Primes, 0 ≤ Real.log p * (p : ℝ) ^ (-(1 + z.re - A.P.θ)) := fun p =>
    mul_nonneg (Real.log_nonneg (by linarith [prime_two_le p])) (Real.rpow_nonneg (prime_pos p).le _)
  have he0 : ∀ ν, 0 ≤ ∫ t, A.Γ.E ν t * A.Γ.ℓ ν t ^ 2 := fun ν =>
    integral_nonneg fun t => mul_nonneg (A.Γ.E_nonneg ν t) (sq_nonneg _)
  have hpi := Real.pi_pos
  have hA : ∀ p, (A.tr F.Dp F.Dm p : ℂ) * (A.X.val i p * (p : ℂ) ^ (-(1 / 2 + z))) =
      ∑' ν, ∫ t, F.g i z p ν t := by
    intro p
    rw [A.tr_eq F.ball p]
    unfold Data.tC g
    rw [← tsum_mul_left, ← tsum_mul_right]
    congr 1
    funext ν
    rw [← integral_const_mul, ← integral_mul_const]
  simp_rw [hA]
  have hU : Summable (Function.uncurry fun p ν => ∫ t, F.g i z p ν t) := by
    refine Summable.of_norm_bounded
      (((hW.mul_of_nonneg A.Γ.summ (fun p => hW0 p) he0)).mul_left (2 / Real.pi)) ?_
    rintro ⟨p, ν⟩
    refine (norm_integral_le_integral_norm _).trans ((F.integral_norm_g_le i z p ν).trans ?_)
    simp only
    rw [mul_assoc]
  rw [← hU.tsum_comm]
  have hC : ∀ ν, ∑' p, ∫ t, F.g i z p ν t = ∫ t, ∑' p, F.g i z p ν t := by
    intro ν
    refine integral_tsum_of_summable_integral_norm (F.g_integrable i z · ν) ?_
    exact Summable.of_nonneg_of_le (fun p => integral_nonneg fun t => norm_nonneg _)
      (fun p => F.integral_norm_g_le i z p ν) ((hW.mul_left _).mul_right _)
  simp_rw [hC, F.tsum_g i hz]
  have hlo : A.lo ≤ z.re := by
    have := A.rc_pos
    rw [A.lo_eq]; linarith [A.P.θ_pos]
  have hI : ∀ ν, Integrable (A.Iint F.Dp F.Dm i z ν) := fun ν =>
    ((A.Γ.int ν).const_mul _).mono' (A.Iint_continuous F.ball i hlo ν).aestronglyMeasurable
      (Eventually.of_forall (A.Iint_norm_le F.ball i hlo ν))
  have hJ : ∀ ν, Integrable (fun t => if i = ν then A.Γ.Cint F.D A.P.θ i z t else 0) := by
    intro ν
    split_ifs
    · exact F.Cint_theta_integrable i hz
    · exact integrable_zero _ _ _
  simp_rw [integral_add (hI _) (hJ _)]
  have hs1 : Summable (fun ν => ∫ t, A.Iint F.Dp F.Dm i z ν t) :=
    (A.Γ.sum_bound (fun ν => (A.Iint_continuous F.ball i hlo ν).aestronglyMeasurable)
      (A.Iint_norm_le F.ball i hlo)).2.2.1.of_norm
  have hs2 : ∀ ν, ν ≠ i → ∫ t, (if i = ν then A.Γ.Cint F.D A.P.θ i z t else 0) = 0 := by
    intro ν hν
    have : i ≠ ν := Ne.symm hν
    simp [this]
  have hs2' : Summable (fun ν => ∫ t, (if i = ν then A.Γ.Cint F.D A.P.θ i z t else 0)) :=
    summable_of_ne_finset_zero (s := {i}) (fun ν hν => hs2 ν (by simpa using hν))
  rw [Summable.tsum_add hs1 hs2', tsum_eq_single i hs2]
  simp only [↓reduceIte]
  rfl

theorem logF_eq (hS : A.Small) (i : ι) {z : ℂ} (hz : A.P.θ < z.re) :
    A.LogF (A.trace F.Dp F.Dm) i (1 / 2 + z) = F.D i z + A.Γ.Cc F.D A.P.θ i z := by
  have hT := A.trace_admissible hS F.ball
  rw [A.logF_split hT i hz]
  have hs1 : Summable (fun p : Nat.Primes =>
      (A.tr F.Dp F.Dm p : ℂ) * (A.X.val i p * (p : ℂ) ^ (-(1 / 2 + z)))) := by
    refine Summable.of_norm_bounded (summable_log_rpow (σ := (1 / 2 + z).re + 1 / 2 - A.P.θ)
      (by simp; linarith)) (fun p => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_prime_cpow, Complex.neg_re]
    have h1 := A.tr_bound F.ball p
    have hη := A.Γ.η_nonneg
    have hpi := Real.pi_pos
    have he : 2 / Real.pi * A.Γ.η ≤ 1 := by
      have := hS.η_small3
      have := A.P.ts_le
      rw [div_mul_eq_mul_div, div_le_one hpi]; nlinarith [Real.pi_gt_three]
    have h1' : |A.tr F.Dp F.Dm p| ≤ A.τ p := by
      have := A.τ_nonneg p
      nlinarith
    have h2 := A.X.val_norm i p
    have h3 : 0 ≤ (p : ℝ) ^ (-(1 / 2 + z).re) := Real.rpow_nonneg (prime_pos p).le _
    have h4 := A.τ_nonneg p
    calc |A.tr F.Dp F.Dm p| * (‖A.X.val i p‖ * (p : ℝ) ^ (-(1 / 2 + z).re))
        ≤ A.τ p * (1 * (p : ℝ) ^ (-(1 / 2 + z).re)) := by gcongr
      _ = _ := by
          unfold Data.τ
          rw [one_mul, mul_assoc, ← Real.rpow_add (prime_pos p)]
          ring_nf
  have hs2 : Summable (fun p : Nat.Primes =>
      (A.u p : ℂ) * A.X.val i p * (p : ℂ) ^ (-(1 / 2 + z))) := by
    have hlo : A.lo ≤ z.re := by
      have := A.rc_pos
      rw [A.lo_eq]; linarith [A.P.θ_pos]
    exact Summable.of_norm_bounded (A.Zl_summable.mul_left _) (A.Linterm_bound i hlo)
  have e : ∀ p : Nat.Primes, (A.trace F.Dp F.Dm p : ℂ) * (A.X.val i p * (p : ℂ) ^ (-(1 / 2 + z))) =
      (A.tr F.Dp F.Dm p : ℂ) * (A.X.val i p * (p : ℂ) ^ (-(1 / 2 + z))) +
        (A.u p : ℂ) * A.X.val i p * (p : ℂ) ^ (-(1 / 2 + z)) := by
    intro p; unfold Data.trace; push_cast; ring
  simp_rw [e]
  rw [Summable.tsum_add hs1 hs2, F.sum_tr i hz]
  unfold D Data.T Data.Lin
  ring

end Data.Fix

end Selberg.Reflection
