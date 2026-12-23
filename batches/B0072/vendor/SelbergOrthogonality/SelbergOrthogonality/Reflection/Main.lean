module

public import SelbergDefinitions.Reflection.Main
public import SelbergOrthogonality.Reflection.Identity
public import SelbergOrthogonality.Reflection.SolLambda

@[expose] public section

noncomputable section

open Complex
open scoped ComplexConjugate

namespace Selberg.Reflection

def aP (P : Params) : ℝ := 3 / 8 - P.θ / 2

def CUP (P : Params) : ℝ :=
  4 * (1 + P.CL) * (∑' p : Nat.Primes, (1 + Real.log p) ^ 3 * (p : ℝ) ^ (-(4 * aP P))) *
    ∑' k : ℕ, ((k : ℝ) + 3) ^ P.CL * ((2 : ℝ) ^ (-aP P)) ^ k

def ZlP (P : Params) : ℝ := ∑' p : Nat.Primes, (p : ℝ) ^ (-(1 + aP P))

def rcP (P : Params) : ℝ := (1 / 4 - P.θ) / 4

def lstar (P : Params) (κ : ℝ) : ℝ :=
  max (2 * (CUP P + κ * ZlP P) / (P.r * rcP P)) (8 * Real.log 2 / P.θ)

def etastar (P : Params) (CH : ℝ) : ℝ :=
  min (min (P.r * rcP P / 6 / (2 * (CH + 1) / Real.pi))
    (1 / 2 / (4 / Real.pi * (CUP P + 2 * CH + 1)))) (Real.pi * P.ts / 16)

lemma CUP_nonneg (P : Params) : 0 ≤ CUP P := by
  unfold CUP
  have := P.CL_ge
  refine mul_nonneg (mul_nonneg (by linarith) (tsum_nonneg fun p => ?_)) (tsum_nonneg fun k => ?_)
  · have : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Nat.Prime.one_lt p.2).le)
    positivity
  · positivity

lemma rcP_pos (P : Params) : 0 < rcP P := by unfold rcP; linarith [P.θ_lt]

lemma etastar_pos (P : Params) {CH : ℝ} (hCH : 0 ≤ CH) : 0 < etastar P CH := by
  have := rcP_pos P
  have := P.r_pos
  have := P.ts_pos
  have := CUP_nonneg P
  have := Real.pi_pos
  unfold etastar
  refine lt_min (lt_min ?_ ?_) ?_ <;> positivity

lemma small_of {ι : Type*} [DecidableEq ι] (A : Data ι) (hκ1 : A.κ ≤ A.P.ts) (hκ2 : A.κ ≤ 1 / 4)
    (hℓ : ∀ i t, lstar A.P A.κ ≤ A.Γ.ℓ i t) (hη : A.Γ.η ≤ etastar A.P A.CH) : A.Small := by
  have eCU : A.CU = CUP A.P := rfl
  have eZl : A.Zl = ZlP A.P := rfl
  have erc : A.rc = rcP A.P := rfl
  have hη0 := A.Γ.η_nonneg
  have hCH := A.CH_nonneg
  have hpi := Real.pi_pos
  have hrc := rcP_pos A.P
  have hr := A.P.r_pos
  have hCU := CUP_nonneg A.P
  have h1 : A.Γ.η ≤ A.P.r * rcP A.P / 6 / (2 * (A.CH + 1) / Real.pi) :=
    hη.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : A.Γ.η ≤ 1 / 2 / (4 / Real.pi * (CUP A.P + 2 * A.CH + 1)) :=
    hη.trans ((min_le_left _ _).trans (min_le_right _ _))
  have h3 : A.Γ.η ≤ Real.pi * A.P.ts / 16 := hη.trans (min_le_right _ _)
  refine ⟨fun i t => ?_, fun i t => ?_, ?_, ?_, h3, hκ1, hκ2⟩
  · have ec1 : A.c1 = CUP A.P + A.κ * ZlP A.P := rfl
    rw [ec1, erc]; exact (le_max_left _ _).trans (hℓ i t)
  · exact (le_max_right _ _).trans (hℓ i t)
  · rw [erc]
    unfold Data.cη
    rw [le_div_iff₀ (by positivity), mul_comm] at h1
    have : 2 * A.CH / Real.pi * A.Γ.η ≤ 2 * (A.CH + 1) / Real.pi * A.Γ.η := by
      gcongr; linarith
    linarith
  · rw [eCU]
    rw [le_div_iff₀ (by positivity), mul_comm] at h2
    have h4 : 0 ≤ 4 / Real.pi * A.Γ.η := by positivity
    have e : 4 / Real.pi * (CUP A.P + 2 * A.CH + 1) * A.Γ.η =
        4 / Real.pi * A.Γ.η * (CUP A.P + 2 * A.CH) + 4 / Real.pi * A.Γ.η := by ring
    linarith

namespace Data

variable {ι : Type*} [DecidableEq ι] (A : Data ι)

lemma Lfac_eq (T : Nat.Primes → ℝ) (i : ι) (s : ℂ) (p : Nat.Primes) :
    Lfac A.S p (T p) (A.X.val i p * (p : ℂ) ^ (-s)) = cexp (∑' k, A.logLocal T i s p k) := by
  unfold Lfac logLocal
  congr 1
  congr 1
  funext k
  have e : -(((k : ℂ) + 1) * s) = ((k + 1 : ℕ) : ℂ) * -s := by push_cast; ring
  rw [e, cpow_nat_mul, mul_pow]
  ring

lemma euler_hasProd {T : Nat.Primes → ℝ} (hT : A.Admissible T) (i : ι) {s : ℂ}
    (hs : 1 / 2 + A.P.θ < s.re) :
    HasProd (fun p => Lfac A.S p (T p) (A.X.val i p * (p : ℂ) ^ (-s))) (cexp (A.LogF T i s)) := by
  have h := (A.logF_summable hT i hs).of_norm
  have h2 : Summable (fun p => ∑' k, A.logLocal T i s p k) := h.prod
  have := h2.hasSum.cexp
  simp only [Function.comp_def] at this
  simp_rw [A.Lfac_eq]
  exact this

def Fix.toSol {A : Data ι} (F : A.Fix) (hS : A.Small) : Sol A.Γ where
  D := F.D
  lo := A.lo
  lo_lt_θ := by rw [A.lo_eq]; linarith [A.rc_pos]
  D_diff := F.D_diff hS
  D_le := F.D_le hS
  D'_le := F.D'_le hS
  D_conj := F.D_conj
  ℓ_big := hS.ℓ_big'

end Data

theorem Data.fix_props {ι : Type*} [DecidableEq ι] (A : Data ι) (hS : A.Small) (F : A.Fix) :
    (∀ p : Nat.Primes, |A.tr F.Dp F.Dm p| ≤
        2 / Real.pi * A.Γ.η * (Real.log p * (p : ℝ) ^ (A.P.θ - 1 / 2)) ∧
      2 / Real.pi * A.Γ.η * (Real.log p * (p : ℝ) ^ (A.P.θ - 1 / 2)) ≤ A.P.ts) ∧
    ∀ i,
      (∀ s : ℂ, 1 / 2 + A.P.θ < s.re →
        Summable (fun x : Nat.Primes × ℕ =>
          ‖(A.S.s x.1 (x.2 + 1) (A.tr F.Dp F.Dm x.1 + A.u x.1) : ℂ) *
            (A.X.val i x.1 * (x.1 : ℂ) ^ (-s)) ^ (x.2 + 1) / ((x.2 : ℂ) + 1)‖) ∧
        ∃ Fs : ℂ, HasProd (fun p => Lfac A.S p (A.tr F.Dp F.Dm p + A.u p)
          (A.X.val i p * (p : ℂ) ^ (-s))) Fs ∧ (F.toSol hS).Lam i s = A.Γ.G i s * Fs) ∧
      Differentiable ℂ ((F.toSol hS).Lam i) ∧
      (∀ s, (F.toSol hS).Lam i s = A.Γ.ω i * (F.toSol hS).Lam (A.X.bar i) (1 - s)) ∧
      (∀ s, (F.toSol hS).Lam (A.X.bar i) s = conj ((F.toSol hS).Lam i (conj s))) ∧
      (∀ s, (F.toSol hS).Lam i s = 0 → s.re = 1 / 2 ∧ deriv ((F.toSol hS).Lam i) s ≠ 0) ∧
      {s | (F.toSol hS).Lam i s = 0}.Infinite ∧
      (∀ z : ℂ, |z.re| ≤ A.P.θ / 2 → ‖(F.toSol hS).Lam i (1 / 2 + z)‖ ≤
        Real.exp (Cth A.P.θ + A.P.r * A.Γ.ℓ i z.im) *
          (‖A.Γ.G i (1 / 2 + z)‖ + ‖A.Γ.G i (1 / 2 - conj z)‖)) ∧
      (∀ z : ℂ, A.P.θ / 2 ≤ z.re → ‖(F.toSol hS).Lam i (1 / 2 + z)‖ ≤
        Real.exp (Cth A.P.θ + A.P.r * A.Γ.ℓ i z.im) * ‖A.Γ.G i (1 / 2 + z)‖) := by
  have hT := A.trace_admissible hS F.ball
  let G : Sol A.Γ := F.toSol hS
  refine ⟨fun p => ⟨A.tr_bound F.ball p, ?_⟩, fun i => ?_⟩
  · have h4 := A.τ_le_four p
    have h3 := hS.η_small3
    have hη0 := A.Γ.η_nonneg
    have hτ := A.τ_nonneg p
    have hpi := Real.pi_pos
    have hts := A.P.ts_pos
    show 2 / Real.pi * A.Γ.η * A.τ p ≤ A.P.ts
    calc 2 / Real.pi * A.Γ.η * A.τ p ≤ 2 / Real.pi * (Real.pi * A.P.ts / 16) * 4 := by
          gcongr
      _ = A.P.ts / 2 := by field_simp; ring
      _ ≤ A.P.ts := by linarith
  refine ⟨fun s hs => ⟨?_, ?_⟩, G.Lam_entire i, G.Lam_fe i, G.Lam_conj i,
    fun s h => ⟨G.Lam_zero_re i h, G.Lam_deriv_ne i h⟩, G.Lam_zeros_infinite i,
    fun z hz => G.Lam_bound_strip i hz, fun z hz => G.Lam_bound_right i hz⟩
  · have := A.logF_summable hT i hs
    refine this.congr fun x => ?_
    unfold Data.logLocal
    have e : -(((x.2 : ℂ) + 1) * s) = ((x.2 + 1 : ℕ) : ℂ) * -s := by push_cast; ring
    rw [e, cpow_nat_mul, mul_pow]
    congr 1
    show _ = (A.S.s x.1 (x.2 + 1) (A.trace F.Dp F.Dm x.1) : ℂ) * _ / _
    ring
  · have hz : A.P.θ < (s - 1 / 2).re := by simp; linarith
    have e : s = 1 / 2 + (s - 1 / 2) := by ring
    refine ⟨_, A.euler_hasProd hT i hs, ?_⟩
    rw [G.Lam_euler i hs]
    congr 2
    rw [e, F.logF_eq hS i hz]
    simp only [add_sub_cancel_left]
    rfl

theorem prop_rh (P : Params) (CH κ : ℝ) (hCH : 0 ≤ CH) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ P.ts)
    (hκ2 : κ ≤ 1 / 4) :
    0 < etastar P CH ∧
    ∀ {ι : Type*} [DecidableEq ι] (X : Chars ι) (Γ : GammaData P X) (S : Local P)
      (_K : Kernel X (3 / 4 - P.θ) CH) (u : Nat.Primes → ℝ),
      (∀ p : Nat.Primes, |u p| ≤ κ / (p : ℝ)) → (∀ i t, lstar P κ ≤ Γ.ℓ i t) →
      Γ.η ≤ etastar P CH →
      ∃ tp : Nat.Primes → ℝ,
        (∀ p : Nat.Primes, |tp p| ≤ 2 / Real.pi * Γ.η * (Real.log p * (p : ℝ) ^ (P.θ - 1 / 2)) ∧
          2 / Real.pi * Γ.η * (Real.log p * (p : ℝ) ^ (P.θ - 1 / 2)) ≤ P.ts) ∧
        ∃ Λ : ι → ℂ → ℂ, ∀ i,
          (∀ s : ℂ, 1 / 2 + P.θ < s.re →
            Summable (fun x : Nat.Primes × ℕ =>
              ‖(S.s x.1 (x.2 + 1) (tp x.1 + u x.1) : ℂ) * (X.val i x.1 * (x.1 : ℂ) ^ (-s)) ^ (x.2 + 1) /
                ((x.2 : ℂ) + 1)‖) ∧
            ∃ Fs : ℂ, HasProd (fun p => Lfac S p (tp p + u p) (X.val i p * (p : ℂ) ^ (-s))) Fs ∧
              Λ i s = Γ.G i s * Fs) ∧
          Differentiable ℂ (Λ i) ∧
          (∀ s, Λ i s = Γ.ω i * Λ (X.bar i) (1 - s)) ∧
          (∀ s, Λ (X.bar i) s = conj (Λ i (conj s))) ∧
          (∀ s, Λ i s = 0 → s.re = 1 / 2 ∧ deriv (Λ i) s ≠ 0) ∧
          {s | Λ i s = 0}.Infinite ∧
          (∀ z : ℂ, |z.re| ≤ P.θ / 2 → ‖Λ i (1 / 2 + z)‖ ≤
            Real.exp (Cth P.θ + P.r * Γ.ℓ i z.im) * (‖Γ.G i (1 / 2 + z)‖ + ‖Γ.G i (1 / 2 - conj z)‖)) ∧
          (∀ z : ℂ, P.θ / 2 ≤ z.re → ‖Λ i (1 / 2 + z)‖ ≤
            Real.exp (Cth P.θ + P.r * Γ.ℓ i z.im) * ‖Γ.G i (1 / 2 + z)‖) := by
  refine ⟨etastar_pos P hCH, ?_⟩
  intro ι _ X Γ S K u hu hℓ hη
  let A : Data ι := ⟨P, X, Γ, CH, hCH, K, S, u, κ, hκ0, hu⟩
  have hS : A.Small := small_of A hκ1 hκ2 hℓ hη
  obtain ⟨Dp, Dm, hb, hp, hm⟩ := A.fixed hS
  let F : A.Fix := ⟨Dp, Dm, hb, hp, hm⟩
  exact ⟨_, (A.fix_props hS F).1, _, (A.fix_props hS F).2⟩

end Selberg.Reflection
