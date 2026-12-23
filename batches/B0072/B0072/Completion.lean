module

public import B0072.GammaRatio
public import SelbergOrthogonality.Artin.GammaGen
public import SelbergOrthogonality.Reflection.Main
public import SelbergOrthogonality.Reflection.Kernel
public import SelbergOrthogonality.Factorization.AuxRH
public import SelbergOrthogonality.Factorization.AuxProduct

@[expose] public section

noncomputable section

namespace B0072

open Complex Filter
open scoped ComplexConjugate

def kernelParams : Selberg.Reflection.Params :=
  ⟨1 / 8, 1 / 8, 1, 1, by norm_num, by norm_num, by norm_num, one_pos, le_rfl, le_rfl⟩

structure AuxiliaryLFunction where
  L : ℕ
  one_le : 1 ≤ L
  t : ℕ → ℝ
  Λ : ℂ → ℂ
  bound : ∀ p, p.Prime → |t p| ≤ 1
  entire : Differentiable ℂ Λ
  order : Selberg.FiniteOrder Λ
  series : ∀ s : ℂ, 1 < s.re →
    Λ s = gammaRatio L s * LSeries (Selberg.cmult fun p => (t p : ℂ)) s
  symm : ∀ s, Λ (1 - s) = Λ s
  real : ∀ s, Λ (conj s) = conj (Λ s)

theorem nonempty_auxiliaryLFunction : Nonempty AuxiliaryLFunction := by
  set P := kernelParams
  obtain ⟨C, hC, hlow⟩ := re_logDeriv_gammaRatio_ge
  obtain ⟨CH, hCH, ⟨K⟩⟩ := Selberg.Reflection.kernel_zeta (X := Selberg.chars0)
    (fun _ _ => rfl) (fun _ => rfl) (σ₀ := 3 / 4 - P.θ)
    (by show (1 : ℝ) / 2 < 3 / 4 - 1 / 8; norm_num)
  obtain ⟨hη0, H⟩ := Selberg.Reflection.prop_rh P CH 0 hCH le_rfl P.ts_pos.le (by norm_num)
  have hev := Selberg.Artin.gammaGen P (by show (1 : ℝ) / 8 < 1 / 2; norm_num) (D := 32)
    (A := 0) (by show (1 : ℝ) < (32 - 2 * (1 / 8)) * (1 / 8); norm_num)
    (by show (0 : ℝ) < (32 - 2 * (1 / 8)) * (1 / 8); norm_num) hC Selberg.chars0
    (fun _ => rfl) (fun _ _ => (hasSum_fintype _).summable) hη0 (Selberg.Reflection.lstar P 0)
  obtain ⟨L, hL, hL1⟩ := (hev.and (eventually_ge_atTop 1)).exists
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  obtain ⟨Γ, hG, hω, hℓ, -, hl, hη, -⟩ := hL (fun _ => 1) (fun _ => norm_one)
    (fun _ => (map_one _).symm) (fun _ => gammaRatio L)
    (fun _ _ hs => ⟨differentiableAt_gammaRatio hL0 hs, gammaRatio_ne_zero hL0 hs⟩)
    (fun _ => rfl) (fun _ s => conj_gammaRatio hL0 s) (fun i s hs _ => by
      have hq : Selberg.chars0.q i = 1 := rfl
      rw [hq, Real.log_one, mul_zero, zero_add]
      have := hlow L hL1 s hs
      norm_num at this ⊢
      linarith)
  obtain ⟨tp, htp, Λ, hΛ⟩ := H Selberg.chars0 Γ (Selberg.powLocal P) K (fun _ => 0)
    (fun p => by simp) (fun _ t => hl () t) hη
  obtain ⟨hser, hent, hfe, hconj, -, -, hb1, hb2⟩ := hΛ ()
  set t : ℕ → ℝ := fun m => if h : m.Prime then tp ⟨m, h⟩ else 0 with ht
  have htp' : ∀ p : Nat.Primes, t p = tp p := fun p => by
    simp only [ht, dite_eq_left p.prop]
    rfl
  have hG' : Γ.G () = gammaRatio L := funext fun s => hG () s
  have hfe' : ∀ s, Λ () (1 - s) = Λ () s := fun s => by
    have := hfe (1 - s)
    rw [show Γ.ω () = 1 from hω (), one_mul, sub_sub_cancel] at this
    exact this
  have hlog : ∀ y : ℝ, Real.log (Selberg.chars0.q () * (L + |y|)) ≤
      Real.log (L * (2 + |y|)) := fun y => by
    have hq : Selberg.chars0.q () = 1 := rfl
    rw [hq, one_mul]
    exact Real.log_le_log (by positivity) (by nlinarith [abs_nonneg y])
  have hexp : ∀ y : ℝ, Real.exp (Selberg.Reflection.Cth P.θ + P.r * Γ.ℓ () y) ≤
      Real.exp (Selberg.Reflection.Cth P.θ + P.r * Real.log (L * (2 + |y|))) := fun y => by
    refine Real.exp_le_exp.mpr (add_le_add_right ?_ _)
    rw [hℓ]
    exact mul_le_mul_of_nonneg_left (hlog y) P.r_pos.le
  obtain ⟨M, hM, hGb⟩ := norm_gammaRatio_le hL0
  refine ⟨⟨L, hL1, t, Λ (), ?_, hent, ?_, ?_, hfe', ?_⟩⟩
  · intro p hp
    have := htp ⟨p, hp⟩
    simp only [ht, dite_eq_left hp]
    have hts : P.ts = 1 := rfl
    linarith [this.1.trans this.2]
  · refine Selberg.order_of_rh (Λ := Λ ()) (G := Γ.G ()) (θ := P.θ) (r := P.r)
      (C := Selberg.Reflection.Cth P.θ) (Q := L) (M := M) P.θ_lt P.r_pos.le hL0 hM
      (fun w hw => by rw [hG']; exact hGb w hw) hfe' (fun z hz => ?_) (fun z hz => ?_)
    · exact (hb1 z hz).trans (mul_le_mul_of_nonneg_right (hexp z.im) (by positivity))
    · exact (hb2 z hz).trans (mul_le_mul_of_nonneg_right (hexp z.im) (by positivity))
  · intro s hs
    have hs' : 1 / 2 + P.θ < s.re := by
      have : P.θ = 1 / 8 := rfl
      linarith
    obtain ⟨hsum, Fs, hprod, hΛs⟩ := hser s hs'
    rw [hΛs, hG']
    congr 1
    set f : Nat.Primes × ℕ → ℂ := fun x =>
      (((tp x.1 + 0) ^ (x.2 + 1) : ℝ) : ℂ) * (1 * (x.1 : ℂ) ^ (-s)) ^ (x.2 + 1) /
        ((x.2 : ℂ) + 1) with hf
    have hfs : Summable f := Summable.of_norm hsum
    have h1 : HasSum (fun p : Nat.Primes => ∑' k, f (p, k)) (∑' x, f x) :=
      hfs.hasSum.prod_fiberwise fun p => (hfs.prod_factor p).hasSum
    have h2 := h1.cexp
    have hF : Fs = Complex.exp (∑' x, f x) := hprod.unique h2
    rw [hF, Selberg.cmult_lseries_exp (fun p hp => by
      simp only [ht, dite_eq_left hp, Complex.norm_real, Real.norm_eq_abs]
      have := htp ⟨p, hp⟩
      have hts : P.ts = 1 := rfl
      linarith [this.1.trans this.2]) hs, hfs.tsum_prod]
    congr 1
    refine tsum_congr fun p => tsum_congr fun k => ?_
    rw [hf, htp']
    have e : -(((k : ℂ) + 1) * s) = ((k + 1 : ℕ) : ℂ) * -s := by push_cast; ring
    rw [e, Complex.cpow_nat_mul]
    push_cast
    ring
  · intro s
    have := hconj (conj s)
    rw [Complex.conj_conj] at this
    exact this

end B0072
