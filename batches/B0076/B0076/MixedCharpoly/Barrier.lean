module

public import B0076.Stable.RealRoots
public import B0076.Polynomial.PartialFraction

@[expose] public section

namespace B0076

open Polynomial
open scoped ComplexConjugate

variable {σ : Type} [Fintype σ] [DecidableEq σ]

def IsAboveRoots (P : MvPolynomial σ ℂ[X]) (y : σ → ℝ) : Prop :=
  ∀ w : σ → ℝ, (∀ k, 0 ≤ w k) → 0 < (evalAt P 0 (fun k => ((y + w) k : ℂ))).re

noncomputable def barrier (P : MvPolynomial σ ℂ[X]) (i : σ) (y : σ → ℝ) : ℝ :=
  (evalAt (MvPolynomial.pderiv i P) 0 (fun k => (y k : ℂ)) / evalAt P 0 (fun k => (y k : ℂ))).re

omit [Fintype σ] in
theorem ofReal_add_smul_single (y : σ → ℝ) (s : ℝ) (j : σ) :
    (fun k => (((y + s • Pi.single j (1 : ℝ) : σ → ℝ) k : ℝ) : ℂ)) =
      fun k => (y k : ℂ) + (s : ℂ) * (Pi.single j (1 : ℂ) : σ → ℂ) k := by
  rw [← ofReal_single]
  funext k
  simp

omit [Fintype σ] [DecidableEq σ] in
theorem IsRealMvPolynomial.evalAt_im {Q : MvPolynomial σ ℂ[X]} (hQ : IsRealMvPolynomial Q)
    (x : ℝ) (v : σ → ℝ) : (evalAt Q (x : ℂ) (fun k => (v k : ℂ))).im = 0 := by
  have h := hQ.conj_evalAt (x : ℂ) (fun k => (v k : ℂ))
  simp only [Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_im.mp h

theorem div_re_of_im_eq_zero {a b : ℂ} (ha : a.im = 0) (hb : b.im = 0) :
    (a / b).re = a.re / b.re := by
  rw [Complex.div_re, ha, hb, Complex.normSq_apply, hb]
  by_cases h : b.re = 0
  · simp [h]
  · field_simp
    ring

omit [Fintype σ] [DecidableEq σ] in
theorem IsAboveRoots.add {P : MvPolynomial σ ℂ[X]} {y : σ → ℝ} (hy : IsAboveRoots P y)
    {u : σ → ℝ} (hu : ∀ k, 0 ≤ u k) : IsAboveRoots P (y + u) := by
  intro w hw
  have := hy (u + w) fun k => add_nonneg (hu k) (hw k)
  simpa [add_assoc] using this

omit [Fintype σ] [DecidableEq σ] in
theorem IsAboveRoots.re_pos {P : MvPolynomial σ ℂ[X]} {y : σ → ℝ} (hy : IsAboveRoots P y) :
    0 < (evalAt P 0 (fun k => (y k : ℂ))).re := by
  simpa using hy 0 fun _ => le_rfl

theorem IsAboveRoots.barrier_le {P : MvPolynomial σ ℂ[X]} (hPs : IsStable P)
    (hPr : IsRealMvPolynomial P) {y : σ → ℝ} (hy : IsAboveRoots P y) (i j : σ) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    ((evalAt (MvPolynomial.pderiv j (MvPolynomial.pderiv i P)) 0
        (fun k => (y k : ℂ) + (δ : ℂ) * (Pi.single j (1 : ℂ) : σ → ℂ) k) *
      evalAt P 0 (fun k => (y k : ℂ) + (δ : ℂ) * (Pi.single j (1 : ℂ) : σ → ℂ) k) -
      evalAt (MvPolynomial.pderiv i P) 0
        (fun k => (y k : ℂ) + (δ : ℂ) * (Pi.single j (1 : ℂ) : σ → ℂ) k) *
      evalAt (MvPolynomial.pderiv j P) 0
        (fun k => (y k : ℂ) + (δ : ℂ) * (Pi.single j (1 : ℂ) : σ → ℂ) k)) /
      evalAt P 0 (fun k => (y k : ℂ) + (δ : ℂ) * (Pi.single j (1 : ℂ) : σ → ℂ) k) ^ 2).re ≤ 0 ∧
    δ * -((evalAt (MvPolynomial.pderiv j (MvPolynomial.pderiv i P)) 0
        (fun k => (y k : ℂ) + (δ : ℂ) * (Pi.single j (1 : ℂ) : σ → ℂ) k) *
      evalAt P 0 (fun k => (y k : ℂ) + (δ : ℂ) * (Pi.single j (1 : ℂ) : σ → ℂ) k) -
      evalAt (MvPolynomial.pderiv i P) 0
        (fun k => (y k : ℂ) + (δ : ℂ) * (Pi.single j (1 : ℂ) : σ → ℂ) k) *
      evalAt (MvPolynomial.pderiv j P) 0
        (fun k => (y k : ℂ) + (δ : ℂ) * (Pi.single j (1 : ℂ) : σ → ℂ) k)) /
      evalAt P 0 (fun k => (y k : ℂ) + (δ : ℂ) * (Pi.single j (1 : ℂ) : σ → ℂ) k) ^ 2).re ≤
      barrier P i y - barrier P i (y + δ • Pi.single j 1) := by
  have hb0 : (restrictLine P ((0 : ℝ) : ℂ) (fun k => (y k : ℂ)) (Pi.single j 1)).eval 0 ≠ 0 := by
    rw [eval_restrictLine]
    intro h
    have := hy.re_pos
    simp only [zero_mul, add_zero, Complex.ofReal_zero] at h
    rw [h, Complex.zero_re] at this
    exact lt_irrefl _ this
  have hb : restrictLine P ((0 : ℝ) : ℂ) (fun k => (y k : ℂ)) (Pi.single j 1) ≠ 0 :=
    fun h => hb0 (by rw [h, eval_zero])
  have hbr : IsRealPolynomial (restrictLine P ((0 : ℝ) : ℂ) (fun k => (y k : ℂ))
      (Pi.single j 1)) := by
    have := hPr.restrictLine 0 y (Pi.single j 1)
    rwa [ofReal_single] at this
  have har : IsRealPolynomial (restrictLine (MvPolynomial.pderiv i P) ((0 : ℝ) : ℂ)
      (fun k => (y k : ℂ)) (Pi.single j 1)) := by
    have := (hPr.pderiv i).restrictLine 0 y (Pi.single j 1)
    rwa [ofReal_single] at this
  have hroots := hPs.restrictLine_isRoot_im hPr j 0 y hb
  have h0 : ∀ w, (restrictLine P ((0 : ℝ) : ℂ) (fun k => (y k : ℂ)) (Pi.single j 1)).IsRoot w →
      w.re < 0 := by
    intro w hw
    by_contra hle
    rw [not_lt] at hle
    have hw' : w = ((w.re : ℝ) : ℂ) := Complex.ext rfl (by simp [hroots w hw])
    have hpos := hy (w.re • Pi.single j 1) fun k => by
      by_cases hk : k = j
      · subst hk
        simpa using hle
      · simp [hk]
    rw [ofReal_add_smul_single, ← hw', ← Complex.ofReal_zero, ← eval_restrictLine, hw.eq_zero,
      Complex.zero_re] at hpos
    exact lt_irrefl _ hpos
  have hratio := hPs.isProperPosition i j 0 y
  obtain ⟨h1, h2⟩ := hratio.ratio_sub_ratio hb har hbr hroots h0 hδ
  rw [derivative_restrictLine_single, derivative_restrictLine_single] at h1 h2
  simp only [eval_restrictLine, Complex.ofReal_zero, zero_mul, add_zero, sub_zero] at h1 h2
  refine ⟨h1, ?_⟩
  rw [barrier, barrier, ofReal_add_smul_single]
  exact h2

theorem IsAboveRoots.barrier_add_single_le {P : MvPolynomial σ ℂ[X]} (hPs : IsStable P)
    (hPr : IsRealMvPolynomial P) {y : σ → ℝ} (hy : IsAboveRoots P y) (i j : σ) {δ : ℝ}
    (hδ : 0 ≤ δ) : barrier P i (y + δ • Pi.single j 1) ≤ barrier P i y := by
  obtain ⟨h1, h2⟩ := hy.barrier_le hPs hPr i j hδ
  have := mul_nonneg hδ (neg_nonneg.mpr h1)
  linarith

theorem IsAboveRoots.barrier_antitone {P : MvPolynomial σ ℂ[X]} (hPs : IsStable P)
    (hPr : IsRealMvPolynomial P) {y : σ → ℝ} (hy : IsAboveRoots P y) (i : σ) {u : σ → ℝ}
    (hu : ∀ k, 0 ≤ u k) : barrier P i (y + u) ≤ barrier P i y := by
  have key : ∀ S : Finset σ,
      barrier P i (y + fun k => if k ∈ S then u k else 0) ≤ barrier P i y := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have e : (y + fun k => if k ∈ (∅ : Finset σ) then u k else 0) = y := by
        funext k
        simp
      rw [e]
    | @insert a S ha ih =>
      have hS : ∀ k, 0 ≤ (fun k => if k ∈ S then u k else 0) k := fun k => by
        dsimp only
        split_ifs
        exacts [hu k, le_rfl]
      have e : (y + fun k => if k ∈ insert a S then u k else 0) =
          (y + fun k => if k ∈ S then u k else 0) + u a • Pi.single a 1 := by
        funext k
        by_cases hk : k = a
        · subst hk
          simp [ha]
        · simp [hk]
      rw [e]
      exact ((hy.add hS).barrier_add_single_le hPs hPr i a (hu a)).trans ih
  have e : (fun k => if k ∈ (Finset.univ : Finset σ) then u k else 0) = u := by
    funext k
    simp
  simpa [e] using key Finset.univ

omit [Fintype σ] [DecidableEq σ] in
theorem IsRealMvPolynomial.evalAt_eq_ofReal {Q : MvPolynomial σ ℂ[X]}
    (hQ : IsRealMvPolynomial Q) (v : σ → ℝ) :
    evalAt Q 0 (fun k => (v k : ℂ)) = (((evalAt Q 0 (fun k => (v k : ℂ))).re : ℝ) : ℂ) :=
  Complex.ext rfl (by simpa using hQ.evalAt_im 0 v)

theorem barrier_step_ineq {q qi qj qij Φ δ : ℝ} (hq : 0 < q) (hδ : 0 < δ)
    (hD : (qij * q - qi * qj) / q ^ 2 ≤ 0)
    (hc : δ * -((qij * q - qi * qj) / q ^ 2) ≤ Φ - qi / q) (hj : 1 / δ ≤ 1 - qj / q) :
    (qi - qij) / (q - qj) ≤ Φ := by
  have hqj : 0 < q - qj := by
    have h1 : 0 < 1 - qj / q := lt_of_lt_of_le (by positivity) hj
    have h2 := mul_pos hq h1
    rwa [mul_sub, mul_one, mul_div_cancel₀ _ hq.ne'] at h2
  have hE0 : 0 ≤ -((qij * q - qi * qj) / q ^ 2) := by linarith
  have e1 : (qi - qij) / (q - qj) =
      qi / q + -((qij * q - qi * qj) / q ^ 2) * (q / (q - qj)) := by
    field_simp
    ring
  have e2 : q / (q - qj) ≤ δ := by
    rw [div_le_iff₀ hqj]
    have h3 := mul_le_mul_of_nonneg_right hj (le_of_lt (mul_pos hδ hq))
    have h4 : 1 / δ * (δ * q) = q := by field_simp
    have h5 : (1 - qj / q) * (δ * q) = δ * (q - qj) := by
      field_simp
    linarith
  rw [e1]
  have := mul_le_mul_of_nonneg_left e2 hE0
  linarith

theorem IsAboveRoots.sub_pderiv {P : MvPolynomial σ ℂ[X]} (hPs : IsStable P)
    (hPr : IsRealMvPolynomial P) {y : σ → ℝ} (hy : IsAboveRoots P y) (j : σ) {δ : ℝ}
    (hδ : 1 < δ) (hΦ : barrier P j y ≤ 1 - 1 / δ) :
    IsAboveRoots (P - MvPolynomial.pderiv j P) (y + δ • Pi.single j 1) ∧
      ∀ i, i ≠ j →
        barrier (P - MvPolynomial.pderiv j P) i (y + δ • Pi.single j 1) ≤ barrier P i y := by
  have hδ0 : 0 ≤ δ := by linarith
  have hej : ∀ k, 0 ≤ (δ • Pi.single j (1 : ℝ) : σ → ℝ) k := fun k => by
    by_cases hk : k = j
    · subst hk
      simpa using hδ0
    · simp [hk]
  have hbar : ∀ (Q : MvPolynomial σ ℂ[X]), IsRealMvPolynomial Q → ∀ (l : σ) (v : σ → ℝ),
      barrier Q l v = (evalAt (MvPolynomial.pderiv l Q) 0 (fun k => (v k : ℂ))).re /
        (evalAt Q 0 (fun k => (v k : ℂ))).re := fun Q hQ l v => by
    rw [barrier, div_re_of_im_eq_zero (by simpa using (hQ.pderiv l).evalAt_im 0 v)
      (by simpa using hQ.evalAt_im 0 v)]
  have hinv : 1 - 1 / δ < 1 := by
    have : 0 < 1 / δ := by positivity
    linarith
  constructor
  · intro w hw
    have hu : ∀ k, 0 ≤ (δ • Pi.single j (1 : ℝ) + w : σ → ℝ) k :=
      fun k => add_nonneg (hej k) (hw k)
    rw [add_assoc, evalAt_sub, Complex.sub_re]
    have hp := hy _ hu
    have hm := hy.barrier_antitone hPs hPr j hu
    rw [hbar P hPr] at hm
    have hlt : (evalAt (MvPolynomial.pderiv j P) 0
        (fun k => ((y + (δ • Pi.single j 1 + w) : σ → ℝ) k : ℂ))).re <
        (evalAt P 0 (fun k => ((y + (δ • Pi.single j 1 + w) : σ → ℝ) k : ℂ))).re := by
      have h1 := (div_le_iff₀ hp).mp (hm.trans (hΦ.trans hinv.le))
      have h2 : (evalAt (MvPolynomial.pderiv j P) 0
          (fun k => ((y + (δ • Pi.single j 1 + w) : σ → ℝ) k : ℂ))).re ≠
          (evalAt P 0 (fun k => ((y + (δ • Pi.single j 1 + w) : σ → ℝ) k : ℂ))).re := by
        intro h
        have h3 := hm.trans hΦ
        rw [h, div_self hp.ne'] at h3
        linarith
      rw [one_mul] at h1
      exact lt_of_le_of_ne h1 h2
    linarith
  · intro i hij
    obtain ⟨h1, h2⟩ := hy.barrier_le hPs hPr i j hδ0
    rw [← ofReal_add_smul_single] at h1 h2
    have hm := hy.barrier_add_single_le hPs hPr j j hδ0
    rw [hbar P hPr j] at hm
    rw [hbar P hPr i (y + δ • Pi.single j 1)] at h2
    rw [barrier, map_sub, MvPolynomial.pderiv_comm i j, evalAt_sub, evalAt_sub,
      hPr.evalAt_eq_ofReal, (hPr.pderiv i).evalAt_eq_ofReal, (hPr.pderiv j).evalAt_eq_ofReal,
      ((hPr.pderiv i).pderiv j).evalAt_eq_ofReal, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
      ← Complex.ofReal_div, Complex.ofReal_re]
    rw [hPr.evalAt_eq_ofReal, (hPr.pderiv i).evalAt_eq_ofReal,
      (hPr.pderiv j).evalAt_eq_ofReal, ((hPr.pderiv i).pderiv j).evalAt_eq_ofReal,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_pow,
      ← Complex.ofReal_div, Complex.ofReal_re] at h1 h2
    have hq := hy.re_pos
    have hq' : 0 < (evalAt P 0 (fun k => ((y + δ • Pi.single j 1 : σ → ℝ) k : ℂ))).re := by
      simpa using hy (δ • Pi.single j 1) hej
    refine barrier_step_ineq (δ := δ) hq' (by linarith) h1 h2 ?_
    have := hm.trans hΦ
    linarith

end B0076
