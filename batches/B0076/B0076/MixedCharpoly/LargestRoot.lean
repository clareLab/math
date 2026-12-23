module

public import B0076.MixedCharpoly.Barrier
public import B0076.Stable.Degree
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Topology.Order.Compact

@[expose] public section

namespace B0076

open Polynomial Set
open scoped ComplexConjugate

variable {σ : Type} [Fintype σ] [DecidableEq σ]

omit [Fintype σ] [DecidableEq σ] in
theorem specializeVars_isRoot_im {S : MvPolynomial σ ℂ[X]} (hSs : IsStable S)
    (hSr : IsRealMvPolynomial S) (z : σ → ℝ) :
    ∀ w, (specializeVars S fun k => (z k : ℂ)).IsRoot w → w.im = 0 := by
  intro w hw
  have hw' : evalAt S w (fun k => (z k : ℂ)) = 0 := by
    rw [← eval_specializeVars]
    exact hw
  rcases lt_trichotomy w.im 0 with h | h | h
  · have hc : evalAt S (conj w) (fun k => (z k : ℂ)) = 0 := by
      rw [← eval_specializeVars, (hSr.specializeVars z).eval_conj, hw.eq_zero, map_zero]
    exact absurd hc (hSs _ _ (by simpa using h) fun k => by simp)
  · exact h
  · exact absurd hw' (hSs w _ h fun k => by simp)

omit [Fintype σ] [DecidableEq σ] in
theorem specializeVars_roots_lt {S : MvPolynomial σ ℂ[X]} (hSs : IsStable S)
    (hSr : IsRealMvPolynomial S) (z : σ → ℝ) {x₁ : ℝ}
    (h : ∀ x' : ℝ, x₁ ≤ x' → evalAt S x' (fun k => (z k : ℂ)) ≠ 0) :
    ∀ w, (specializeVars S fun k => (z k : ℂ)).IsRoot w → w.re < x₁ := by
  intro w hw
  by_contra hle
  rw [not_lt] at hle
  have hwr : w = ((w.re : ℝ) : ℂ) :=
    Complex.ext rfl (by simp [specializeVars_isRoot_im hSs hSr z w hw])
  refine h w.re hle ?_
  rw [← eval_specializeVars, ← hwr]
  exact hw

omit [Fintype σ] [DecidableEq σ] in
theorem evalAt_re_pos {S : MvPolynomial σ ℂ[X]} {N : ℕ} (hSs : IsStable S)
    (hSr : IsRealMvPolynomial S) (hSm : IsMonicInX S N) (z : σ → ℝ) {x₁ : ℝ}
    (h : ∀ x' : ℝ, x₁ ≤ x' → evalAt S x' (fun k => (z k : ℂ)) ≠ 0) {x : ℝ} (hx : x₁ ≤ x) :
    0 < (evalAt S x (fun k => (z k : ℂ))).re := by
  obtain ⟨hmon, -⟩ := hSm.monic fun k => (z k : ℂ)
  obtain ⟨P, hP, he⟩ := eval_ofReal_eq_of_roots_lt hmon.ne_zero (hSr.specializeVars z)
    (specializeVars_isRoot_im hSs hSr z)
    (fun w hw => (specializeVars_roots_lt hSs hSr z h w hw).trans_le hx)
  rw [← eval_specializeVars, he, Complex.ofReal_re, hmon.leadingCoeff, Complex.one_re, one_mul]
  exact hP

theorem evalAt_pderiv_div_re_nonneg {S : MvPolynomial σ ℂ[X]} {N : ℕ} (hN : 0 < N)
    (hSs : IsStable S) (hSr : IsRealMvPolynomial S) (hSm : IsMonicInX S N) (z : σ → ℝ) (j : σ)
    {x₁ : ℝ} (h : ∀ x' : ℝ, x₁ ≤ x' → evalAt S x' (fun k => (z k : ℂ)) ≠ 0) {x : ℝ}
    (hx : x₁ ≤ x) :
    0 ≤ (evalAt (MvPolynomial.pderiv j S) x (fun k => (z k : ℂ)) /
      evalAt S x (fun k => (z k : ℂ))).re := by
  obtain ⟨hmon, hdeg⟩ := hSm.monic fun k => (z k : ℂ)
  have hratio : IsProperPosition (specializeVars (MvPolynomial.pderiv j S) fun k => (z k : ℂ))
      (specializeVars S fun k => (z k : ℂ)) := by
    intro w hw
    rw [eval_specializeVars, eval_specializeVars]
    exact hSs.im_pderiv_mul_conj_nonpos j hw fun k => by simp
  have hdeg' : (specializeVars (MvPolynomial.pderiv j S) fun k => (z k : ℂ)).natDegree <
      (specializeVars S fun k => (z k : ℂ)).natDegree := by
    rw [hdeg]
    by_contra hle
    rw [not_lt] at hle
    by_cases h0 : specializeVars (MvPolynomial.pderiv j S) (fun k => (z k : ℂ)) = 0
    · rw [h0, natDegree_zero] at hle
      omega
    · exact h0 (leadingCoeff_eq_zero.mp (hSm.coeff_pderiv j _ _ hle))
  have := hratio.ratio_nonneg hmon.ne_zero ((hSr.pderiv j).specializeVars z) (hSr.specializeVars z)
    (specializeVars_isRoot_im hSs hSr z) hdeg'
    (fun w hw => (specializeVars_roots_lt hSs hSr z h w hw).trans_le hx)
  rwa [eval_specializeVars, eval_specializeVars] at this

omit [Fintype σ] [DecidableEq σ] in
theorem evalAt_eq_sum {S : MvPolynomial σ ℂ[X]} {N : ℕ} (hSm : IsMonicInX S N) (x : ℂ)
    (z : σ → ℂ) :
    evalAt S x z = ∑ k ∈ Finset.range (N + 1), MvPolynomial.eval z (coeffInX k S) * x ^ k := by
  obtain ⟨-, hdeg⟩ := hSm.monic z
  rw [← eval_specializeVars, eval_eq_sum_range' (n := N + 1) (by omega)]
  exact Finset.sum_congr rfl fun k _ => by rw [coeff_specializeVars]

omit [Fintype σ] in
theorem exists_evalAt_re_pos_of_le {S : MvPolynomial σ ℂ[X]} {N : ℕ} (hN : 0 < N)
    (hSm : IsMonicInX S N) (y : σ → ℝ) (j : σ) (s₁ : ℝ) :
    ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x → ∀ s ∈ Icc 0 s₁,
      0 < (evalAt S x (fun k => ((y + s • Pi.single j 1 : σ → ℝ) k : ℂ))).re := by
  have hv : Continuous fun s : ℝ => fun k => (((y + s • Pi.single j 1 : σ → ℝ) k : ℝ) : ℂ) :=
    continuous_pi fun i => Complex.continuous_ofReal.comp ((continuous_apply i).comp
      (continuous_const.add (continuous_id.smul continuous_const)))
  have hc : Continuous fun s : ℝ => ∑ k ∈ Finset.range N,
      ‖MvPolynomial.eval (fun k => ((y + s • Pi.single j 1 : σ → ℝ) k : ℂ)) (coeffInX k S)‖ :=
    continuous_finsetSum _ fun k _ =>
      continuous_norm.comp ((MvPolynomial.continuous_eval (p := coeffInX k S)).comp hv)
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := s₁)).bddAbove_image hc.continuousOn
  refine ⟨max 1 (max K 0 + 1), fun x hx s hs => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hxK : max K 0 + 1 ≤ x := le_trans (le_max_right _ _) hx
  have hKs : ∑ k ∈ Finset.range N,
      ‖MvPolynomial.eval (fun k => ((y + s • Pi.single j 1 : σ → ℝ) k : ℂ)) (coeffInX k S)‖ ≤ K :=
    hK (mem_image_of_mem _ hs)
  rw [evalAt_eq_sum hSm, Finset.sum_range_succ, hSm N le_rfl]
  simp only [↓reduceIte, MvPolynomial.eval_C, one_mul]
  rw [Complex.add_re, ← Complex.ofReal_pow, Complex.ofReal_re]
  have hbound : -(max K 0 * x ^ (N - 1)) ≤ (∑ k ∈ Finset.range N,
      MvPolynomial.eval (fun k => ((y + s • Pi.single j 1 : σ → ℝ) k : ℂ)) (coeffInX k S) *
        (x : ℂ) ^ k).re := by
    rw [Complex.re_sum]
    have h1 : ∀ k ∈ Finset.range N, -(‖MvPolynomial.eval
        (fun k => ((y + s • Pi.single j 1 : σ → ℝ) k : ℂ)) (coeffInX k S)‖ * x ^ (N - 1)) ≤
        (MvPolynomial.eval (fun k => ((y + s • Pi.single j 1 : σ → ℝ) k : ℂ)) (coeffInX k S) *
          (x : ℂ) ^ k).re := by
      intro k hk
      rw [← Complex.ofReal_pow, Complex.re_mul_ofReal]
      have hxk : x ^ k ≤ x ^ (N - 1) := pow_le_pow_right₀ hx1
        (by have := Finset.mem_range.mp hk; omega)
      have hre := Complex.abs_re_le_norm (MvPolynomial.eval
        (fun k => ((y + s • Pi.single j 1 : σ → ℝ) k : ℂ)) (coeffInX k S))
      have hxk0 : 0 ≤ x ^ k := pow_nonneg (by linarith) k
      have h2 := mul_nonneg (by linarith [(abs_le.mp hre).1] :
        0 ≤ (MvPolynomial.eval (fun k => ((y + s • Pi.single j 1 : σ → ℝ) k : ℂ))
          (coeffInX k S)).re + ‖MvPolynomial.eval
            (fun k => ((y + s • Pi.single j 1 : σ → ℝ) k : ℂ)) (coeffInX k S)‖) hxk0
      have h3 := mul_nonneg (norm_nonneg (MvPolynomial.eval
        (fun k => ((y + s • Pi.single j 1 : σ → ℝ) k : ℂ)) (coeffInX k S))) (sub_nonneg.mpr hxk)
      nlinarith
    refine le_trans ?_ (Finset.sum_le_sum h1)
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
    have hpow : 0 ≤ x ^ (N - 1) := pow_nonneg (by linarith) _
    have h4 := mul_le_mul_of_nonneg_right (hKs.trans (le_max_left K 0)) hpow
    linarith
  have hxN : x ^ N = x * x ^ (N - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hpos : 0 < x ^ (N - 1) := pow_pos (by linarith) _
  have : 0 < x ^ N - max K 0 * x ^ (N - 1) := by
    rw [hxN]
    nlinarith
  linarith

theorem evalAt_ne_zero_of_nonneg_direction {S : MvPolynomial σ ℂ[X]} {N : ℕ} (hN : 0 < N)
    (hSs : IsStable S) (hSr : IsRealMvPolynomial S) (hSm : IsMonicInX S N) (y : σ → ℝ) (j : σ)
    {ρ : ℝ} (hρ : ∀ x : ℝ, ρ < x → evalAt S x (fun k => (y k : ℂ)) ≠ 0)
    {x₁ : ℝ} (hx₁ : ρ < x₁) {s₁ : ℝ} (hs₁ : 0 ≤ s₁) :
    evalAt S x₁ (fun k => ((y + s₁ • Pi.single j 1 : σ → ℝ) k : ℂ)) ≠ 0 := by
  intro h0
  obtain ⟨F, hFdef⟩ : ∃ F : ℝ × ℝ → ℝ, F = fun p =>
      (evalAt S p.1 (fun k => ((y + p.2 • Pi.single j 1 : σ → ℝ) k : ℂ))).re := ⟨_, rfl⟩
  have hFc : Continuous F := by
    have e : F = fun p : ℝ × ℝ => (∑ k ∈ Finset.range (N + 1),
        MvPolynomial.eval (fun i => ((y + p.2 • Pi.single j 1 : σ → ℝ) i : ℂ)) (coeffInX k S) *
          (p.1 : ℂ) ^ k).re := by
      rw [hFdef]
      funext p
      rw [evalAt_eq_sum hSm]
    rw [e]
    have hv : Continuous fun p : ℝ × ℝ =>
        fun i => (((y + p.2 • Pi.single j (1 : ℝ) : σ → ℝ) i : ℝ) : ℂ) :=
      continuous_pi fun i => by fun_prop
    exact Complex.continuous_re.comp (continuous_finsetSum _ fun k _ =>
      ((MvPolynomial.continuous_eval (p := coeffInX k S)).comp hv).mul
        ((Complex.continuous_ofReal.comp continuous_fst).pow k))
  have hpos0 : ∀ x : ℝ, ρ < x → 0 < F (x, 0) := by
    intro x hx
    have h := evalAt_re_pos hSs hSr hSm y (x₁ := x)
      (fun x' hx' => hρ x' (lt_of_lt_of_le hx hx')) le_rfl
    rw [hFdef]
    simpa using h
  have hs₁0 : 0 < s₁ := by
    rcases hs₁.eq_or_lt with h | h
    · exfalso
      refine hρ x₁ hx₁ ?_
      rw [← h] at h0
      simpa using h0
    · exact h
  obtain ⟨X₀, hX₀⟩ := exists_evalAt_re_pos_of_le hN hSm y j s₁
  have hZc : IsCompact ((Icc x₁ (max X₀ x₁) ×ˢ Icc 0 s₁) ∩ {p : ℝ × ℝ | F p ≤ 0}) :=
    (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le hFc continuous_const)
  have hZne : (x₁, s₁) ∈ (Icc x₁ (max X₀ x₁) ×ˢ Icc 0 s₁) ∩ {p : ℝ × ℝ | F p ≤ 0} :=
    ⟨⟨⟨le_rfl, le_max_right _ _⟩, ⟨hs₁, le_rfl⟩⟩, by
      show F (x₁, s₁) ≤ 0
      rw [hFdef]
      dsimp only
      rw [h0, Complex.zero_re]⟩
  obtain ⟨p, hpZ, hpmin⟩ := hZc.exists_isMinOn ⟨_, hZne⟩ continuous_snd.continuousOn
  obtain ⟨⟨⟨hpx1, -⟩, ⟨hps0, hps1⟩⟩, hpF⟩ := hpZ
  have hp2 : 0 < p.2 := by
    rcases hps0.eq_or_lt with h | h
    · exfalso
      have := hpos0 p.1 (lt_of_lt_of_le hx₁ hpx1)
      rw [show ((p.1, (0 : ℝ)) : ℝ × ℝ) = p from Prod.ext rfl h] at this
      exact absurd hpF (not_le.mpr this)
    · exact h
  have hbelow : ∀ s ∈ Ico 0 p.2, ∀ x : ℝ, x₁ ≤ x → 0 < F (x, s) := by
    intro s hs x hx
    by_cases hxX : X₀ ≤ x
    · rw [hFdef]
      exact hX₀ x hxX s ⟨hs.1, hs.2.le.trans hps1⟩
    · by_contra hle
      rw [not_lt] at hle
      have hmem : (x, s) ∈ (Icc x₁ (max X₀ x₁) ×ˢ Icc 0 s₁) ∩ {p : ℝ × ℝ | F p ≤ 0} :=
        ⟨⟨⟨hx, (not_le.mp hxX).le.trans (le_max_left _ _)⟩, ⟨hs.1, hs.2.le.trans hps1⟩⟩, hle⟩
      have := hpmin hmem
      change p.2 ≤ s at this
      linarith [hs.2]
  have hg : ∀ s : ℝ, F (p.1, s) =
      ((restrictLine S (p.1 : ℂ) (fun k => (y k : ℂ)) (Pi.single j 1)).eval (s : ℂ)).re := by
    intro s
    rw [hFdef]
    dsimp only
    rw [ofReal_add_smul_single, eval_restrictLine]
  have hderiv : ∀ s : ℝ, HasDerivAt (fun s => F (p.1, s))
      (evalAt (MvPolynomial.pderiv j S) p.1
        (fun k => ((y + s • Pi.single j 1 : σ → ℝ) k : ℂ))).re s := by
    intro s
    have h := ((restrictLine S (p.1 : ℂ) (fun k => (y k : ℂ))
      (Pi.single j 1)).hasDerivAt (s : ℂ)).real_of_complex
    rw [derivative_restrictLine_single, eval_restrictLine, ← ofReal_add_smul_single] at h
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => hg t)
  have hmono : MonotoneOn (fun s => F (p.1, s)) (Icc 0 p.2) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 p.2)
      (fun s _ => (hderiv s).continuousAt.continuousWithinAt)
      (fun s _ => (hderiv s).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [interior_Icc] at hs
    rw [(hderiv s).deriv]
    have hs' : s ∈ Ico 0 p.2 := ⟨hs.1.le, hs.2⟩
    have hFs : 0 < (evalAt S p.1 (fun k => ((y + s • Pi.single j 1 : σ → ℝ) k : ℂ))).re := by
      have := hbelow s hs' p.1 hpx1
      rw [hFdef] at this
      exact this
    have hne : ∀ x' : ℝ, x₁ ≤ x' →
        evalAt S x' (fun k => ((y + s • Pi.single j 1 : σ → ℝ) k : ℂ)) ≠ 0 := by
      intro x' hx' h'
      have := hbelow s hs' x' hx'
      rw [hFdef] at this
      simp only at this
      rw [h', Complex.zero_re] at this
      exact lt_irrefl _ this
    have hratio := evalAt_pderiv_div_re_nonneg hN hSs hSr hSm (y + s • Pi.single j 1) j hne hpx1
    rw [div_re_of_im_eq_zero ((hSr.pderiv j).evalAt_im _ _) (hSr.evalAt_im _ _)] at hratio
    have := mul_nonneg hFs.le hratio
    rwa [mul_div_cancel₀ _ hFs.ne'] at this
  have h1 := hmono ⟨le_rfl, hp2.le⟩ ⟨hp2.le, le_rfl⟩ hp2.le
  have h2 := hpos0 p.1 (lt_of_lt_of_le hx₁ hpx1)
  simp only at h1
  rw [show ((p.1, p.2) : ℝ × ℝ) = p from rfl] at h1
  have hpF' : F p ≤ 0 := hpF
  linarith

end B0076
