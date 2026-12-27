module

public import B0159.Construction
public import SelbergOrthogonality.Artin.GammaGen
public import SelbergOrthogonality.Artin.MovingCont
public import SelbergOrthogonality.Artin.MovingPhase
public import SelbergOrthogonality.Reflection.Main
public import SelbergOrthogonality.Reflection.Kernel
public import SelbergOrthogonality.Factorization.AuxRH
public import SelbergOrthogonality.Factorization.AuxProduct

@[expose] public section

noncomputable section

namespace B0159

open Complex Filter Selberg Selberg.Reflection
open scoped ComplexConjugate

structure Setup (n : ℕ) (lam : ℝ) where
  two_le : 2 ≤ n
  lam_pos : 0 < lam
  P : Params
  ts_eq : P.ts = 1 / 2
  Γ : GammaData P chars0
  CH : ℝ
  CH_nonneg : 0 ≤ CH
  K : Kernel chars0 (3 / 4 - P.θ) CH
  L : ℕ
  one_le : 1 ≤ L
  G_eq : ∀ s, Γ.G () s = gammaQuotient n lam L s
  ω_eq : Γ.ω () = 1
  ℓ_eq : ∀ t, Γ.ℓ () t = Real.log (chars0.q () * (L + |t|))
  ℓ_ge : ∀ t, lstar P (1 / 4) ≤ Γ.ℓ () t
  η_le : Γ.η ≤ etastar P CH
  CE : ℝ
  E_le : ∀ t, Γ.E () t ≤ CE * (2 + |t|) ^ (-((2 * n * lam - 2 - 2 * P.r) * P.θ))

namespace Setup

variable {n : ℕ} {lam : ℝ} (S : Setup n lam)

def data : Data Unit where
  P := S.P
  X := chars0
  Γ := S.Γ
  CH := S.CH
  CH_nonneg := S.CH_nonneg
  K := S.K
  S := powLocal S.P
  u _ := 0
  κ := 1 / 4
  κ_nonneg := by norm_num
  u_le p := by rw [abs_zero]; positivity

theorem small : S.data.Small :=
  small_of S.data (by show (1 / 4 : ℝ) ≤ S.P.ts; rw [S.ts_eq]; norm_num)
    (by show (1 / 4 : ℝ) ≤ 1 / 4; norm_num)
    (fun _ t => S.ℓ_ge t) S.η_le

theorem quarter_le : (1 / 4 : ℝ) ≤ S.data.κ := le_rfl

def sol (y : Nat.Primes → ℝ) : Sol S.data.Γ :=
  S.data.solY S.small (by norm_num) S.quarter_le y

def Λ (y : Nat.Primes → ℝ) : ℂ → ℂ := (S.sol y).Lam ()

def fixAt (y : Nat.Primes → ℝ) : (S.data.atY (by norm_num) S.quarter_le y).Fix :=
  (S.data.atY (by norm_num) S.quarter_le y).fixF (S.data.small_withU S.small _)

theorem sol_eq (y : Nat.Primes → ℝ) :
    S.sol y = (S.fixAt y).toSol (S.data.small_withU S.small _) := rfl

def trace (y : Nat.Primes → ℝ) (p : Nat.Primes) : ℝ :=
  (S.data.atY (by norm_num) S.quarter_le y).tr (S.fixAt y).Dp (S.fixAt y).Dm p +
    Data.uY (1 / 4) y p

theorem L_pos : (0 : ℝ) < S.L := Nat.cast_pos.mpr (by have := S.one_le; omega)

theorem abs_trace_le (y : Nat.Primes → ℝ) (p : Nat.Primes) : |S.trace y p| ≤ 3 / 4 := by
  have h := ((S.data.atY (by norm_num) S.quarter_le y).fix_props
    (S.data.small_withU S.small _) (S.fixAt y)).1 p
  have h1 : |(S.data.atY (by norm_num) S.quarter_le y).tr (S.fixAt y).Dp (S.fixAt y).Dm p| ≤
      1 / 2 := by
    have : (S.data.atY (by norm_num) S.quarter_le y).P.ts = 1 / 2 := S.ts_eq
    linarith [h.1.trans h.2]
  have h2 := Data.uY_abs (ε := 1 / 4) (by norm_num) y p
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast p.prop.one_lt.le
  have h3 : (1 / 4 : ℝ) / p ≤ 1 / 4 := div_le_self (by norm_num) hp
  unfold trace
  calc _ ≤ |(S.data.atY (by norm_num) S.quarter_le y).tr (S.fixAt y).Dp (S.fixAt y).Dm p| +
        |Data.uY (1 / 4) y p| := abs_add_le _ _
    _ ≤ 3 / 4 := by linarith

def coeffTrace (y : Nat.Primes → ℝ) (m : ℕ) : ℝ :=
  if h : m.Prime then S.trace y ⟨m, h⟩ else 0

theorem coeffTrace_prime (y : Nat.Primes → ℝ) (p : Nat.Primes) :
    S.coeffTrace y p = S.trace y p := by
  simp only [coeffTrace, dite_eq_left p.prop]
  rfl

theorem Λ_series (y : Nat.Primes → ℝ) (s : ℂ) (hs : 1 < s.re) :
    S.Λ y s = gammaQuotient n lam S.L s *
      LSeries (Selberg.cmult fun p => (S.coeffTrace y p : ℂ)) s := by
  have hθ := S.P.θ_lt
  have hs' : 1 / 2 + S.P.θ < s.re := by linarith
  obtain ⟨hsum, Fs, hprod, hΛs⟩ := ((S.data.atY (by norm_num) S.quarter_le y).fix_props
    (S.data.small_withU S.small _) (S.fixAt y)).2 () |>.1 s hs'
  have hΛs' : S.Λ y s = S.Γ.G () s * Fs := hΛs
  rw [hΛs']
  rw [S.G_eq]
  congr 1
  have hb : ∀ p, p.Prime → ‖((S.coeffTrace y p : ℝ) : ℂ)‖ ≤ 1 := fun p hp => by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have := S.abs_trace_le y ⟨p, hp⟩
    simp only [coeffTrace, dite_eq_left hp]
    linarith
  set f : Nat.Primes × ℕ → ℂ := fun x =>
    ((S.trace y x.1 ^ (x.2 + 1) : ℝ) : ℂ) * (1 * (x.1 : ℂ) ^ (-s)) ^ (x.2 + 1) /
      ((x.2 : ℂ) + 1) with hf
  have hfs : Summable f := Summable.of_norm hsum
  have h1 : HasSum (fun p : Nat.Primes => ∑' k, f (p, k)) (∑' x, f x) :=
    hfs.hasSum.prod_fiberwise fun p => (hfs.prod_factor p).hasSum
  have h2 := h1.cexp
  have hF : Fs = Complex.exp (∑' x, f x) := hprod.unique h2
  rw [hF, Selberg.cmult_lseries_exp hb hs, hfs.tsum_prod]
  congr 1
  refine tsum_congr fun p => tsum_congr fun k => ?_
  rw [hf, coeffTrace_prime]
  have e : -(((k : ℂ) + 1) * s) = ((k + 1 : ℕ) : ℂ) * -s := by push_cast; ring
  rw [e, Complex.cpow_nat_mul]
  push_cast
  ring

theorem Λ_symm (y : Nat.Primes → ℝ) (s : ℂ) : S.Λ y (1 - s) = S.Λ y s := by
  have h := (S.sol y).Lam_fe () (1 - s)
  rw [sub_sub_cancel] at h
  change _ = S.Γ.ω () * _ at h
  rw [S.ω_eq, one_mul] at h
  exact h

theorem Λ_conj (y : Nat.Primes → ℝ) (s : ℂ) : S.Λ y (conj s) = conj (S.Λ y s) := by
  have h := (S.sol y).Lam_conj () (conj s)
  rw [conj_conj] at h
  exact h

theorem Λ_order (y : Nat.Primes → ℝ) : Selberg.FiniteOrder (S.Λ y) := by
  obtain ⟨M, hM, hGb⟩ := norm_gammaQuotient_le (n := n) S.L_pos S.lam_pos
  have hG' : S.data.Γ.G () = gammaQuotient n lam S.L := funext fun s => S.G_eq s
  have hlog : ∀ t : ℝ, Real.log (chars0.q () * (S.L + |t|)) ≤ Real.log (S.L * (2 + |t|)) :=
    fun t => by
      have hq : chars0.q () = 1 := rfl
      rw [hq, one_mul]
      have := S.L_pos
      exact Real.log_le_log (by positivity) (by nlinarith [abs_nonneg t, (by exact_mod_cast
        S.one_le : (1 : ℝ) ≤ S.L)])
  have hexp : ∀ t : ℝ, Real.exp (Cth S.P.θ + S.P.r * S.data.Γ.ℓ () t) ≤
      Real.exp (Cth S.P.θ + S.P.r * Real.log (S.L * (2 + |t|))) := fun t => by
    refine Real.exp_le_exp.mpr ?_
    suffices h : S.P.r * S.data.Γ.ℓ () t ≤ S.P.r * Real.log (S.L * (2 + |t|)) by linarith
    change S.P.r * S.Γ.ℓ () t ≤ _
    rw [S.ℓ_eq]
    exact mul_le_mul_of_nonneg_left (hlog t) S.P.r_pos.le
  refine Selberg.order_of_rh (Λ := S.Λ y) (G := S.data.Γ.G ()) (θ := S.P.θ) (r := S.P.r)
    (C := Cth S.P.θ) (Q := S.L) (M := M) S.P.θ_lt S.P.r_pos.le S.L_pos hM
    (fun w hw => by rw [hG']; exact hGb w hw) (S.Λ_symm y) (fun z hz => ?_) (fun z hz => ?_)
  · exact ((S.sol y).Lam_bound_strip () hz).trans
      (mul_le_mul_of_nonneg_right (hexp z.im) (by positivity))
  · exact ((S.sol y).Lam_bound_right () hz).trans
      (mul_le_mul_of_nonneg_right (hexp z.im) (by positivity))

theorem Λ_order_le_one (y : Nat.Primes → ℝ) (s : ℂ) : analyticOrderNatAt (S.Λ y) s ≤ 1 := by
  by_cases h : S.Λ y s = 0
  · rw [analyticOrderNatAt, show S.Λ y = (S.sol y).Lam () from rfl, (S.sol y).Lam_order_one () h]
    rfl
  · rw [analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (Or.inr h)]
    simp

def aux (y : Nat.Primes → ℝ) : AuxiliaryLFunction n lam where
  two_le := S.two_le
  lam_pos := S.lam_pos
  L := S.L
  one_le := S.one_le
  t := S.coeffTrace y
  Λ := S.Λ y
  bound p hp := by
    have := S.abs_trace_le y ⟨p, hp⟩
    simp only [coeffTrace, dite_eq_left hp]
    linarith
  entire := (S.sol y).Lam_entire ()
  order := S.Λ_order y
  series := S.Λ_series y
  symm := S.Λ_symm y
  real := S.Λ_conj y
  re_eq_half _ h := (S.sol y).Lam_zero_re () h
  order_le_one := S.Λ_order_le_one y

theorem aux_Λ (y : Nat.Primes → ℝ) : (S.aux y).Λ = (S.sol y).Lam () := rfl

end Setup

def params (θ r : ℝ) (hθ0 : 0 < θ) (hθ : θ < 1 / 4) (hr0 : 0 < r) : Params :=
  ⟨θ, r, 1 / 2, 1, hθ0, hθ, hr0, by norm_num, by norm_num, le_rfl⟩

theorem exists_setup {n : ℕ} {lam : ℝ} (hn : 2 ≤ n) (hlam : 0 < lam) {θ r : ℝ} (hθ0 : 0 < θ)
    (hθ : θ < 1 / 4) (hr0 : 0 < r) (hr : r < 1 / 2)
    (h1 : 1 < (2 * n * lam - 2 - 2 * r) * θ) :
    ∀ᶠ L : ℕ in atTop, ∃ S : Setup n lam, S.P.θ = θ ∧ S.P.r = r ∧ S.L = L := by
  set P := params θ r hθ0 hθ hr0 with hP
  obtain ⟨CH, hCH, ⟨K⟩⟩ := kernel_zeta (X := chars0) (fun _ _ => rfl) (fun _ => rfl)
    (σ₀ := 3 / 4 - P.θ) (by show (1 : ℝ) / 2 < 3 / 4 - θ; linarith)
  have hη := etastar_pos P hCH
  have hC := stripConstant_nonneg (n := n) hlam
  have hev := Selberg.Artin.gammaGen P (show r < 1 / 2 from hr) (D := 2 * n * lam - 2)
    (A := 0) h1 (lt_trans zero_lt_one h1) hC chars0 (fun _ => rfl)
    (fun _ _ => (hasSum_fintype _).summable) hη (lstar P (1 / 4))
  filter_upwards [hev, eventually_ge_atTop 1] with L hL hL1
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  obtain ⟨Γ, hG, hω, hℓ, -, hl, hηΓ, hE⟩ := hL (fun _ => 1) (fun _ => norm_one)
    (fun _ => (map_one _).symm) (fun _ => gammaQuotient n lam L)
    (fun _ _ hs => ⟨differentiableAt_gammaQuotient hL0 hlam hs,
      gammaQuotient_ne_zero hL0 hlam hs⟩)
    (fun _ => rfl) (fun _ s => conj_gammaQuotient hL0 s) (fun i s h1 h2 => by
      have hq : chars0.q i = 1 := rfl
      rw [hq, Real.log_one, mul_zero, zero_add]
      have := re_logDeriv_gammaQuotient_ge (n := n) hlam L hL1 h1 h2
      have e : (2 * (n : ℝ) * lam - 2) / 2 - 1 = n * lam - 2 := by ring
      rw [e]
      exact this)
  exact ⟨⟨hn, hlam, P, rfl, Γ, CH, hCH, K, L, hL1, hG (), hω (), hℓ (), hl (), hηΓ,
    Real.exp (2 * P.θ * stripConstant n lam), hE ()⟩, rfl, rfl, rfl⟩

end B0159
