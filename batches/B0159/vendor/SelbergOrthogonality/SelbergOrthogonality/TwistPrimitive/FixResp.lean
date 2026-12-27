module

public import SelbergOrthogonality.TwistPrimitive.FineLip
public import SelbergOrthogonality.Artin.MovingFix

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set
open scoped ComplexConjugate Topology

namespace Selberg.Reflection

namespace Data

variable {ι : Type*} [DecidableEq ι] (A : Data ι)

def dLin (u' : Nat.Primes → ℝ) (i : ι) (z : ℂ) : ℂ :=
  ∑' p : Nat.Primes, ((u' p - A.u p : ℝ) : ℂ) * A.X.val i p * (p : ℂ) ^ (-(1 / 2 + z))

variable {A}

lemma Lin_summable' {u' : Nat.Primes → ℝ} (hu' : ∀ p : Nat.Primes, |u' p| ≤ A.κ / (p : ℝ))
    (i : ι) {z : ℂ} (hz : A.lo ≤ z.re) :
    Summable fun p : Nat.Primes => (u' p : ℂ) * A.X.val i p * (p : ℂ) ^ (-(1 / 2 + z)) :=
  Summable.of_norm_bounded (A.Zl_summable.mul_left A.κ) ((A.withU u' hu').Linterm_bound i hz)

lemma withU_Lin_sub {u' : Nat.Primes → ℝ} (hu' : ∀ p : Nat.Primes, |u' p| ≤ A.κ / (p : ℝ))
    (i : ι) {z : ℂ} (hz : A.lo ≤ z.re) :
    (A.withU u' hu').Lin i z - A.Lin i z = A.dLin u' i z := by
  have h1 := Lin_summable' hu' i hz
  have h2 := Lin_summable' A.u_le i hz
  have e : (A.withU u' hu').Lin i z =
      ∑' p : Nat.Primes, (u' p : ℂ) * A.X.val i p * (p : ℂ) ^ (-(1 / 2 + z)) := rfl
  rw [e]
  unfold Lin dLin
  rw [← h1.tsum_sub h2]
  refine tsum_congr fun p => ?_
  push_cast
  ring

lemma dLin_norm_le {u' : Nat.Primes → ℝ} (hu' : ∀ p : Nat.Primes, |u' p| ≤ A.κ / (p : ℝ))
    (i : ι) {z : ℂ} (hz : A.lo ≤ z.re) : ‖A.dLin u' i z‖ ≤ 2 * (A.κ * A.Zl) := by
  rw [← withU_Lin_sub hu' i hz]
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖(A.withU u' hu').Lin i z‖ ≤ A.κ * A.Zl := (A.withU u' hu').Lin_bound i hz
  have h2 := A.Lin_bound i hz
  linarith

lemma withU_T (u' : Nat.Primes → ℝ) (hu' : ∀ p : Nat.Primes, |u' p| ≤ A.κ / (p : ℝ))
    (Dp Dm : ι → ℝ → ℂ) (i : ι) (z : ℂ) :
    (A.withU u' hu').T Dp Dm i z =
      A.U (fun p => A.tr Dp Dm p + u' p) i z + (A.withU u' hu').Lin i z + A.Int Dp Dm i z := rfl

lemma T_eq (Dp Dm : ι → ℝ → ℂ) (i : ι) (z : ℂ) :
    A.T Dp Dm i z = A.U (fun p => A.tr Dp Dm p + A.u p) i z + A.Lin i z + A.Int Dp Dm i z := rfl

section resp

variable (hS : A.Small) {u' : Nat.Primes → ℝ} (hu' : ∀ p : Nat.Primes, |u' p| ≤ A.κ / (p : ℝ))
  (F : A.Fix) (F' : (A.withU u' hu').Fix) {lu : ℝ} (hlu : ∀ p, |u' p - A.u p| ≤ lu * A.τ p)
  {hp hm : ι → ℝ → ℝ} {B : ℝ} (hpm : ∀ ν, Measurable (hp ν)) (hmm : ∀ ν, Measurable (hm ν))
  (hp0 : ∀ ν t, 0 ≤ hp ν t) (hm0 : ∀ ν t, 0 ≤ hm ν t)
  (hpB : ∀ ν t, hp ν t ≤ B) (hmB : ∀ ν t, hm ν t ≤ B)
  (hpd : ∀ j s, ‖A.dLin u' j (pt A.P.θ s)‖ ≤ hp j s)
  (hmd : ∀ j s, ‖A.dLin u' j (pt (-A.P.θ) s)‖ ≤ hm j s)

def K0 (hp hm : ι → ℝ → ℝ) (lu : ℝ) : ℝ :=
  (A.CU + 2 * A.CH) / Real.pi * A.Γ.Wt hp hm + A.CU * lu

include hS hlu hpm hmm hp0 hm0 hpB hmB hpd hmd in
lemma resp_step {ε : ℝ} (hε : 0 ≤ ε)
    (HP : ∀ j s, ‖F'.Dp j s - F.Dp j s - A.dLin u' j (pt A.P.θ s)‖ ≤ ε * A.Γ.ℓ j s)
    (HM : ∀ j s, ‖F'.Dm j s - F.Dm j s - A.dLin u' j (pt (-A.P.θ) s)‖ ≤ ε * A.Γ.ℓ j s)
    (i : ι) {z : ℂ} (hz : A.lo ≤ z.re) :
    ‖F'.D i z - F.D i z - A.dLin u' i z‖ ≤ (ε / 2 + K0 (A := A) hp hm lu) * A.Γ.ℓ i z.im := by
  have hS' := A.small_withU hS hu'
  have hB' : F'.ball = F'.ball := rfl
  have h1 : A.Γ.Ball F'.Dp F'.Dm := F'.ball
  have h2 : A.Γ.Ball F.Dp F.Dm := F.ball
  have hP : ∀ j s, ‖F'.Dp j s - F.Dp j s‖ ≤ ε * A.Γ.ℓ j s + hp j s := fun j s => by
    have e : F'.Dp j s - F.Dp j s = (F'.Dp j s - F.Dp j s - A.dLin u' j (pt A.P.θ s)) +
      A.dLin u' j (pt A.P.θ s) := by ring
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add (HP j s) (hpd j s))
  have hM : ∀ j s, ‖F'.Dm j s - F.Dm j s‖ ≤ ε * A.Γ.ℓ j s + hm j s := fun j s => by
    have e : F'.Dm j s - F.Dm j s = (F'.Dm j s - F.Dm j s - A.dLin u' j (pt (-A.P.θ) s)) +
      A.dLin u' j (pt (-A.P.θ) s) := by ring
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add (HM j s) (hmd j s))
  have hb0 : ∀ j t, 0 ≤ GammaData.Bw A.X hp hm j t := fun j t => add_nonneg (hm0 _ _) (hp0 _ _)
  have hwI := fun ν => (A.Γ.wfun_integrable hpm hmm hp0 hm0 hpB hmB ν).1
  have hwS := A.Γ.wfun_summable hpm hmm hp0 hm0 hpB hmB
  have hW0 := A.Γ.Wt_nonneg hp0 hm0
  set W := A.Γ.Wt hp hm with hWdef
  have hη := A.Γ.η_nonneg
  have hpi := Real.pi_pos
  have hlu0 : 0 ≤ lu := by
    have := (abs_nonneg _).trans (hlu ⟨2, Nat.prime_two⟩)
    exact nonneg_of_mul_nonneg_left this (A.τ_pos _)
  have htr : ∀ p, |A.tr F'.Dp F'.Dm p - A.tr F.Dp F.Dm p| ≤ (4 * ε * A.Γ.η + W) / Real.pi * A.τ p := by
    intro p
    have hp0' := prime_pos p
    have hl : 0 ≤ Real.log p / Real.sqrt p :=
      div_nonneg (Real.log_nonneg (by linarith [prime_two_le p])) (Real.sqrt_nonneg _)
    have hP0 : 0 ≤ (p : ℝ) ^ A.P.θ := Real.rpow_nonneg hp0'.le _
    have hs := A.Γ.sum_sub_fine (fun ν => (A.tCint_meas h1 p ν).aestronglyMeasurable)
      (fun ν => (A.tCint_meas h2 p ν).aestronglyMeasurable) (A.tCint_norm_le h1 p)
      (A.tCint_norm_le h2 p) hwI hwS (A.tCint_sub_fine h1 h2 hε hb0 hP hM p)
    unfold tr
    rw [← Complex.sub_re]
    refine (Complex.abs_re_le_norm _).trans ?_
    unfold tC
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl, τ_eq]
    calc Real.log p / Real.sqrt p * ‖_‖ ≤ Real.log p / Real.sqrt p *
          ((4 * (p : ℝ) ^ A.P.θ * ε / Real.pi) * A.Γ.η + (p : ℝ) ^ A.P.θ / Real.pi * W) := by
          gcongr
          exact hs
      _ = _ := by field_simp
  have hInt : ‖A.Int F'.Dp F'.Dm i z - A.Int F.Dp F.Dm i z‖ ≤
      (4 * A.CH * ε * (A.Lz i z.im + 1) / Real.pi) * A.Γ.η +
        (A.CH * (A.Lz i z.im + 1) / Real.pi) * W :=
    A.Γ.sum_sub_fine (fun ν => (A.Iint_continuous h1 i hz ν).aestronglyMeasurable)
      (fun ν => (A.Iint_continuous h2 i hz ν).aestronglyMeasurable) (A.Iint_norm_le h1 i hz)
      (A.Iint_norm_le h2 i hz) hwI hwS (A.Iint_sub_fine h1 h2 hε hb0 hP hM i hz)
  have hadm1 : A.Admissible (fun p => A.tr F'.Dp F'.Dm p + u' p) :=
    (A.withU u' hu').trace_admissible hS' F'.ball
  have hadm2 : A.Admissible (fun p => A.tr F.Dp F.Dm p + A.u p) := A.trace_admissible hS F.ball
  have hU : ‖A.U (fun p => A.tr F'.Dp F'.Dm p + u' p) i z -
      A.U (fun p => A.tr F.Dp F.Dm p + A.u p) i z‖ ≤
        ((4 * ε * A.Γ.η + W) / Real.pi + lu) * A.CU := by
    refine A.U_sub_bound hadm1 hadm2 (fun p => ?_) i hz
    have e : A.tr F'.Dp F'.Dm p + u' p - (A.tr F.Dp F.Dm p + A.u p) =
      (A.tr F'.Dp F'.Dm p - A.tr F.Dp F.Dm p) + (u' p - A.u p) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have := htr p
    have := hlu p
    linarith
  have hD : F'.D i z - F.D i z - A.dLin u' i z =
      (A.U (fun p => A.tr F'.Dp F'.Dm p + u' p) i z - A.U (fun p => A.tr F.Dp F.Dm p + A.u p) i z) +
        (A.Int F'.Dp F'.Dm i z - A.Int F.Dp F.Dm i z) := by
    show (A.withU u' hu').T F'.Dp F'.Dm i z - A.T F.Dp F.Dm i z - _ = _
    rw [withU_T, T_eq, ← withU_Lin_sub hu' i hz]
    ring
  rw [hD]
  refine (norm_add_le _ _).trans ?_
  have hL := A.Lz_le i z.im
  have hL0 := A.Lz_nonneg i z.im
  have hℓ := A.Γ.ℓ_one i z.im
  have hCU := A.CU_nonneg
  have hCH := A.CH_nonneg
  have hsm := hS.η_small2
  have k1 : ε * (4 / Real.pi * A.Γ.η * (A.CU + 2 * A.CH)) ≤ ε / 2 :=
    by nlinarith
  have hK : K0 (A := A) hp hm lu = (A.CU + 2 * A.CH) / Real.pi * W + A.CU * lu := rfl
  rw [hK]
  have e1 : ((4 * ε * A.Γ.η + W) / Real.pi + lu) * A.CU +
      ((4 * A.CH * ε * (A.Lz i z.im + 1) / Real.pi) * A.Γ.η +
        (A.CH * (A.Lz i z.im + 1) / Real.pi) * W) =
      ε * (4 / Real.pi * A.Γ.η) * (A.CU + A.CH * (A.Lz i z.im + 1)) +
        W / Real.pi * (A.CU + A.CH * (A.Lz i z.im + 1)) + A.CU * lu := by
    field_simp; ring
  have e2 : A.CU + A.CH * (A.Lz i z.im + 1) ≤ (A.CU + 2 * A.CH) * A.Γ.ℓ i z.im := by nlinarith
  have hq : 0 ≤ ε * (4 / Real.pi * A.Γ.η) := by positivity
  have hq2 : 0 ≤ W / Real.pi := by positivity
  calc _ ≤ ((4 * ε * A.Γ.η + W) / Real.pi + lu) * A.CU +
        ((4 * A.CH * ε * (A.Lz i z.im + 1) / Real.pi) * A.Γ.η +
          (A.CH * (A.Lz i z.im + 1) / Real.pi) * W) := add_le_add hU hInt
    _ = _ := e1
    _ ≤ ε * (4 / Real.pi * A.Γ.η) * ((A.CU + 2 * A.CH) * A.Γ.ℓ i z.im) +
        W / Real.pi * ((A.CU + 2 * A.CH) * A.Γ.ℓ i z.im) + A.CU * lu * A.Γ.ℓ i z.im := by
        have := mul_le_mul_of_nonneg_left e2 hq
        have := mul_le_mul_of_nonneg_left e2 hq2
        have : A.CU * lu ≤ A.CU * lu * A.Γ.ℓ i z.im := by
          have : 0 ≤ A.CU * lu := mul_nonneg hCU hlu0
          nlinarith
        linarith
    _ ≤ (ε / 2 + ((A.CU + 2 * A.CH) / Real.pi * W + A.CU * lu)) * A.Γ.ℓ i z.im := by
        have : ε * (4 / Real.pi * A.Γ.η) * ((A.CU + 2 * A.CH) * A.Γ.ℓ i z.im) ≤
            ε / 2 * A.Γ.ℓ i z.im := by
          have e3 : ε * (4 / Real.pi * A.Γ.η) * ((A.CU + 2 * A.CH) * A.Γ.ℓ i z.im) =
              ε * (4 / Real.pi * A.Γ.η * (A.CU + 2 * A.CH)) * A.Γ.ℓ i z.im := by ring
          rw [e3]
          exact mul_le_mul_of_nonneg_right k1 (by linarith)
        have e4 : W / Real.pi * ((A.CU + 2 * A.CH) * A.Γ.ℓ i z.im) =
            (A.CU + 2 * A.CH) / Real.pi * W * A.Γ.ℓ i z.im := by ring
        nlinarith

include hS hlu hpm hmm hp0 hm0 hpB hmB hpd hmd in
theorem fix_resp (i : ι) {z : ℂ} (hz : A.lo ≤ z.re) :
    ‖F'.D i z - F.D i z - A.dLin u' i z‖ ≤ 2 * K0 (A := A) hp hm lu * A.Γ.ℓ i z.im := by
  have hS' := A.small_withU hS hu'
  have hB0 : 0 ≤ B := (hp0 i 0).trans (hpB i 0)
  have hr := A.P.r_pos
  have hK0 : 0 ≤ K0 (A := A) hp hm lu := by
    have hlu0 : 0 ≤ lu := by
      have := (abs_nonneg _).trans (hlu ⟨2, Nat.prime_two⟩)
      exact nonneg_of_mul_nonneg_left this (A.τ_pos _)
    have := A.Γ.Wt_nonneg hp0 hm0
    have := A.CU_nonneg
    have := A.CH_nonneg
    have := Real.pi_pos
    unfold K0
    positivity
  set e0 := 2 * A.P.r + B with he0
  have he00 : 0 ≤ e0 := by positivity
  have hθ := A.P.θ_pos
  have hlo : A.lo ≤ -A.P.θ := by rw [A.lo_eq]; linarith [A.rc_pos]
  have init : ∀ (b : ℝ), b = A.P.θ ∨ b = -A.P.θ → ∀ j s,
      ‖F'.D j (pt b s) - F.D j (pt b s) - A.dLin u' j (pt b s)‖ ≤ e0 * A.Γ.ℓ j s := by
    intro b hb j s
    have hzb : A.lo ≤ (pt b s).re := by
      rw [pt_re]; rcases hb with rfl | rfl <;> linarith
    have h1' := F'.D_le hS' j hzb
    have h2 := F.D_le hS j hzb
    rw [pt_im] at h1'
    have h1 : ‖F'.D j (pt b s)‖ ≤ A.P.r * A.Γ.ℓ j s := h1'
    have h3 : ‖A.dLin u' j (pt b s)‖ ≤ B := by
      rcases hb with rfl | rfl
      · exact (hpd j s).trans (hpB j s)
      · exact (hmd j s).trans (hmB j s)
    rw [pt_im] at h2
    have hℓ := A.Γ.ℓ_one j s
    calc _ ≤ ‖F'.D j (pt b s)‖ + ‖F.D j (pt b s)‖ + ‖A.dLin u' j (pt b s)‖ := by
          refine (norm_sub_le _ _).trans ?_
          exact add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ A.P.r * A.Γ.ℓ j s + A.P.r * A.Γ.ℓ j s + B := by gcongr
      _ ≤ e0 * A.Γ.ℓ j s := by
          rw [he0]
          nlinarith
  have hp' : ∀ j s, F'.Dp j s = F'.D j (pt A.P.θ s) := fun j s => (F'.eq_p j s).symm
  have hm' : ∀ j s, F'.Dm j s = F'.D j (pt (-A.P.θ) s) := fun j s => (F'.eq_m j s).symm
  have hp'' : ∀ j s, F.Dp j s = F.D j (pt A.P.θ s) := fun j s => (F.eq_p j s).symm
  have hm'' : ∀ j s, F.Dm j s = F.D j (pt (-A.P.θ) s) := fun j s => (F.eq_m j s).symm
  have iter : ∀ n : ℕ, ∀ (b : ℝ), b = A.P.θ ∨ b = -A.P.θ → ∀ j s,
      ‖F'.D j (pt b s) - F.D j (pt b s) - A.dLin u' j (pt b s)‖ ≤
        (2 * K0 (A := A) hp hm lu + e0 * (1 / 2) ^ n) * A.Γ.ℓ j s := by
    intro n
    induction n with
    | zero =>
      intro b hb j s
      refine (init b hb j s).trans ?_
      have hℓ := A.Γ.ℓ_one j s
      simp only [pow_zero, mul_one]
      nlinarith
    | succ n ih =>
      intro b hb j s
      have hε : 0 ≤ 2 * K0 (A := A) hp hm lu + e0 * (1 / 2) ^ n := by positivity
      have hzb : A.lo ≤ (pt b s).re := by
        rw [pt_re]; rcases hb with rfl | rfl <;> linarith
      have := resp_step hS hu' F F' hlu hpm hmm hp0 hm0 hpB hmB hpd hmd hε
        (fun j s => by rw [hp' j s, hp'' j s]; exact ih _ (Or.inl rfl) j s)
        (fun j s => by rw [hm' j s, hm'' j s]; exact ih _ (Or.inr rfl) j s) j hzb
      rw [pt_im] at this
      refine this.trans (le_of_eq ?_)
      ring
  have hfin : ∀ n : ℕ, ‖F'.D i z - F.D i z - A.dLin u' i z‖ ≤
      (2 * K0 (A := A) hp hm lu + e0 * (1 / 2) ^ (n + 1)) * A.Γ.ℓ i z.im := by
    intro n
    have hε : 0 ≤ 2 * K0 (A := A) hp hm lu + e0 * (1 / 2) ^ n := by positivity
    have := resp_step hS hu' F F' hlu hpm hmm hp0 hm0 hpB hmB hpd hmd hε
      (fun j s => by rw [hp' j s, hp'' j s]; exact iter n _ (Or.inl rfl) j s)
      (fun j s => by rw [hm' j s, hm'' j s]; exact iter n _ (Or.inr rfl) j s) i hz
    refine this.trans (le_of_eq ?_)
    ring
  have ht : Tendsto (fun n : ℕ => (2 * K0 (A := A) hp hm lu + e0 * (1 / 2) ^ (n + 1)) *
      A.Γ.ℓ i z.im) atTop (𝓝 ((2 * K0 (A := A) hp hm lu + e0 * 0) * A.Γ.ℓ i z.im)) := by
    refine Tendsto.mul_const _ (Tendsto.const_add _ (Tendsto.const_mul _ ?_))
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  rw [mul_zero, add_zero] at ht
  exact ge_of_tendsto' ht hfin

end resp

end Data

end Selberg.Reflection
