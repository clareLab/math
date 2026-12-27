module

public import B0156.Concentration.GoldenThompson

@[expose] public section

namespace B0156

open Matrix Finset NormedSpace
open scoped MatrixOrder ComplexOrder

noncomputable def sampleAverage {κ σ : Type*} [Add σ] (G : Finset κ) (p : κ → ℝ) (Y : κ → σ)
    (Φ : σ → ℝ) : ℕ → σ → ℝ
  | 0 => Φ
  | N + 1 => fun S => ∑ T ∈ G, p T * sampleAverage G p Y Φ N (S + Y T)

section Average

variable {κ σ : Type*} (G : Finset κ) (p : κ → ℝ) (Y : κ → σ)

lemma sampleAverage_zero [Add σ] (Φ : σ → ℝ) : sampleAverage G p Y Φ 0 = Φ := rfl

lemma sampleAverage_add_one [Add σ] (Φ : σ → ℝ) (N : ℕ) (S : σ) :
    sampleAverage G p Y Φ (N + 1) S = ∑ T ∈ G, p T * sampleAverage G p Y Φ N (S + Y T) := rfl

lemma sampleAverage_succ [AddSemigroup σ] (Φ : σ → ℝ) (N : ℕ) (S : σ) :
    sampleAverage G p Y Φ (N + 1) S =
      sampleAverage G p Y (fun S => ∑ T ∈ G, p T * Φ (S + Y T)) N S := by
  induction N generalizing S with
  | zero => rfl
  | succ N ih =>
    rw [sampleAverage_add_one, sampleAverage_add_one]
    exact sum_congr rfl fun T _ => by rw [ih]

lemma sampleAverage_mono [Add σ] (hp : ∀ T ∈ G, 0 ≤ p T) (P : σ → Prop)
    (hP : ∀ S, ∀ T ∈ G, P S → P (S + Y T)) {Φ Ψ : σ → ℝ} (h : ∀ S, P S → Φ S ≤ Ψ S)
    (N : ℕ) {S : σ} (hS : P S) : sampleAverage G p Y Φ N S ≤ sampleAverage G p Y Ψ N S := by
  induction N generalizing S with
  | zero => exact h S hS
  | succ N ih =>
    rw [sampleAverage_add_one, sampleAverage_add_one]
    exact sum_le_sum fun T hT => mul_le_mul_of_nonneg_left (ih (hP S T hT hS)) (hp T hT)

lemma sampleAverage_affine [Add σ] (hp1 : ∑ T ∈ G, p T = 1) (Φ Ψ : σ → ℝ) (a b c : ℝ)
    (N : ℕ) (S : σ) :
    sampleAverage G p Y (fun S => a * Φ S + b + c * Ψ S) N S =
      a * sampleAverage G p Y Φ N S + b + c * sampleAverage G p Y Ψ N S := by
  induction N generalizing S with
  | zero => rfl
  | succ N ih =>
    rw [sampleAverage_add_one, sampleAverage_add_one, sampleAverage_add_one]
    simp only [ih]
    have e : ∀ T, p T * (a * sampleAverage G p Y Φ N (S + Y T) + b +
        c * sampleAverage G p Y Ψ N (S + Y T)) =
        a * (p T * sampleAverage G p Y Φ N (S + Y T)) + b * p T +
          c * (p T * sampleAverage G p Y Ψ N (S + Y T)) := fun T => by ring
    simp only [e, sum_add_distrib, ← mul_sum, hp1, mul_one]

lemma sampleAverage_sum [Add σ] {β : Type*} (J : Finset β) (Φ : β → σ → ℝ) (N : ℕ) (S : σ) :
    sampleAverage G p Y (fun S => ∑ j ∈ J, Φ j S) N S =
      ∑ j ∈ J, sampleAverage G p Y (Φ j) N S := by
  induction N generalizing S with
  | zero => rfl
  | succ N ih =>
    simp only [sampleAverage_add_one, ih, mul_sum]
    exact sum_comm

lemma sampleAverage_const_mul [Add σ] (Φ : σ → ℝ) (c : ℝ) (N : ℕ) (S : σ) :
    sampleAverage G p Y (fun S => c * Φ S) N S = c * sampleAverage G p Y Φ N S := by
  induction N generalizing S with
  | zero => rfl
  | succ N ih =>
    simp only [sampleAverage_add_one, ih, mul_sum]
    exact sum_congr rfl fun T _ => by ring

lemma sampleAverage_additive [Add σ] (hp1 : ∑ T ∈ G, p T = 1) (ℓ : σ → ℝ)
    (hℓ : ∀ S T, ℓ (S + Y T) = ℓ S + ℓ (Y T)) (hmean : ∑ T ∈ G, p T * ℓ (Y T) = 0)
    (N : ℕ) (S : σ) : sampleAverage G p Y ℓ N S = ℓ S := by
  induction N generalizing S with
  | zero => rfl
  | succ N ih =>
    rw [sampleAverage_add_one]
    simp only [ih, hℓ, mul_add, sum_add_distrib, hmean, ← sum_mul, hp1, one_mul, add_zero]

lemma exists_sample_of_sampleAverage_lt [AddCommMonoid σ] (hp : ∀ T ∈ G, 0 ≤ p T)
    (hp1 : ∑ T ∈ G, p T = 1) (Φ : σ → ℝ) (N : ℕ) (S : σ)
    (h : sampleAverage G p Y Φ N S < 1) :
    ∃ s : Fin N → κ, (∀ k, s k ∈ G) ∧ Φ (S + ∑ k, Y (s k)) < 1 := by
  induction N generalizing S with
  | zero =>
    exact ⟨Fin.elim0, fun k => k.elim0, by simpa [sampleAverage_zero] using h⟩
  | succ N ih =>
    rw [sampleAverage_add_one] at h
    obtain ⟨T, hT, hlt⟩ : ∃ T ∈ G, sampleAverage G p Y Φ N (S + Y T) < 1 := by
      by_contra hc
      push Not at hc
      have : ∑ T ∈ G, p T * 1 ≤ ∑ T ∈ G, p T * sampleAverage G p Y Φ N (S + Y T) :=
        sum_le_sum fun T hT => mul_le_mul_of_nonneg_left (hc T hT) (hp T hT)
      simp only [mul_one, hp1] at this
      linarith
    obtain ⟨s, hs, hΦ⟩ := ih (S + Y T) hlt
    refine ⟨Fin.cons T s, fun k => ?_, ?_⟩
    · refine Fin.cases ?_ (fun k => ?_) k
      · simpa using hT
      · simpa using hs k
    · rw [Fin.sum_univ_succ]
      simpa [add_assoc] using hΦ

end Average

section Remainder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def traceExpRemainder (θ : ℝ) (S : Matrix ι ι ℂ) : ℝ :=
  (exp (θ • S)).trace.re - θ * S.trace.re - Fintype.card ι

lemma exp_le_one_add_add_sq {x : ℝ} (hx : x ≤ 1) : Real.exp x ≤ 1 + x + x ^ 2 := by
  by_cases h : |x| ≤ 1
  · have := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le h)).2
    linarith
  · have hx' : x < -1 := by
      rw [abs_le, not_and_or] at h
      rcases h with h | h
      · linarith
      · exact absurd hx h
    have h1 : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith [mul_pos (by linarith : (0 : ℝ) < -x) (by linarith : (0 : ℝ) < -x - 1)]

lemma one_add_smul_le_exp {S : Matrix ι ι ℂ} (hS : S.IsHermitian) (θ : ℝ) :
    1 + (θ : ℂ) • S ≤ exp (θ • S) := by
  have e := conj_diagonal_one_add_smul (unitary_mul_star hS) θ hS.eigenvalues
  rw [← (eq_conj_diagonal hS)] at e
  calc 1 + (θ : ℂ) • S = _ := e.symm
    _ ≤ (hS.eigenvectorUnitary : Matrix ι ι ℂ) *
        diagonal (fun i => (Real.exp (θ * hS.eigenvalues i) : ℂ)) *
        star (hS.eigenvectorUnitary : Matrix ι ι ℂ) :=
      conj_diagonal_le _ fun i => by linarith [Real.add_one_le_exp (θ * hS.eigenvalues i)]
    _ = exp (θ • S) := ((exp_smul_eq hS) θ).symm

lemma posSemidef_exp_sub_one_sub {S : Matrix ι ι ℂ} (hS : S.IsHermitian) (θ : ℝ) :
    (exp (θ • S) - 1 - (θ : ℂ) • S).PosSemidef := by
  have h := Matrix.le_iff.mp (one_add_smul_le_exp hS θ)
  rwa [← sub_sub] at h

lemma traceExpRemainder_eq (θ : ℝ) (S : Matrix ι ι ℂ) :
    traceExpRemainder θ S = (exp (θ • S) - 1 - (θ : ℂ) • S).trace.re := by
  rw [traceExpRemainder, trace_sub, trace_sub, trace_one, trace_smul, Complex.sub_re,
    Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul, Complex.natCast_re]
  ring

lemma traceExpRemainder_nonneg {S : Matrix ι ι ℂ} (hS : S.IsHermitian) (θ : ℝ) :
    0 ≤ traceExpRemainder θ S := by
  rw [traceExpRemainder_eq]
  exact (Complex.le_def.mp (posSemidef_exp_sub_one_sub hS θ).trace_nonneg).1

lemma traceExpRemainder_zero (θ : ℝ) : traceExpRemainder θ (0 : Matrix ι ι ℂ) = 0 := by
  simp [traceExpRemainder, exp_zero, trace_one]

omit [Fintype ι] [DecidableEq ι] in
lemma isHermitian_finset_sum {α : Type*} (s : Finset α) (f : α → Matrix ι ι ℂ)
    (h : ∀ a ∈ s, (f a).IsHermitian) : (∑ a ∈ s, f a).IsHermitian :=
  Finset.sum_induction f (fun A => A.IsHermitian) (fun _ _ ha hb => ha.add hb) isHermitian_zero h

lemma traceExpRemainder_eq_sum {S : Matrix ι ι ℂ} (hS : S.IsHermitian) (θ : ℝ) :
    traceExpRemainder θ S =
      ∑ i, (Real.exp (θ * hS.eigenvalues i) - θ * hS.eigenvalues i - 1) := by
  have h2 : S.trace = ∑ i, (hS.eigenvalues i : ℂ) := by
    conv_lhs => rw [(eq_conj_diagonal hS)]
    exact trace_conj_diagonal (star_mul_unitary hS) _
  rw [traceExpRemainder, (trace_exp_smul hS), h2, Complex.re_sum, Complex.re_sum]
  simp only [Complex.ofReal_re]
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, mul_one]

lemma exp_sub_sub_one_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.exp x - x - 1 ≤ Real.exp y - y - 1 := by
  have h1 := Real.add_one_le_exp (y - x)
  have h2 : Real.exp y = Real.exp x * Real.exp (y - x) := by
    rw [← Real.exp_add]
    ring_nf
  have h3 : 1 ≤ Real.exp x := Real.one_le_exp hx
  nlinarith [mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le,
    mul_nonneg (sub_nonneg.mpr h3) (sub_nonneg.mpr hxy)]

lemma exp_sub_sub_one_le_traceExpRemainder {S : Matrix ι ι ℂ} (hS : S.IsHermitian) {θ t : ℝ}
    (hθ : 0 < θ) (ht : 0 ≤ t) (h : ¬ S ≤ (t : ℂ) • 1) :
    Real.exp (θ * t) - θ * t - 1 ≤ traceExpRemainder θ S := by
  obtain ⟨i, hi⟩ : ∃ i, t < hS.eigenvalues i := by
    by_contra hc
    push Not at hc
    apply h
    calc S = (hS.eigenvectorUnitary : Matrix ι ι ℂ) *
          diagonal (fun i => (hS.eigenvalues i : ℂ)) *
          star (hS.eigenvectorUnitary : Matrix ι ι ℂ) := (eq_conj_diagonal hS)
      _ ≤ (hS.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal (fun _ => (t : ℂ)) *
          star (hS.eigenvectorUnitary : Matrix ι ι ℂ) := conj_diagonal_le _ (e := fun _ => t) hc
      _ = (t : ℂ) • 1 := (smul_one_eq_conj_diagonal (unitary_mul_star hS) t).symm
  rw [traceExpRemainder_eq_sum hS]
  have hnn : ∀ j, 0 ≤ Real.exp (θ * hS.eigenvalues j) - θ * hS.eigenvalues j - 1 := fun j => by
    linarith [Real.add_one_le_exp (θ * hS.eigenvalues j)]
  calc Real.exp (θ * t) - θ * t - 1
      ≤ Real.exp (θ * hS.eigenvalues i) - θ * hS.eigenvalues i - 1 :=
        exp_sub_sub_one_mono (mul_nonneg hθ.le ht) (mul_le_mul_of_nonneg_left hi.le hθ.le)
    _ ≤ _ := single_le_sum (f := fun j => Real.exp (θ * hS.eigenvalues j) -
        θ * hS.eigenvalues j - 1) (fun j _ => hnn j) (mem_univ i)

lemma exp_smul_le_quadratic {Y : Matrix ι ι ℂ} (hY : Y.IsHermitian) {L θ : ℝ}
    (hYL : Y ≤ (L : ℂ) • 1) (hθ : 0 ≤ θ) (hθL : θ * L ≤ 1) :
    exp (θ • Y) ≤ 1 + (θ : ℂ) • Y + ((θ ^ 2 : ℝ) : ℂ) • (Y * Y) := by
  have hl : ∀ i, hY.eigenvalues i ≤ L := fun i =>
    le_of_le_smul_one_of_eigen hYL
      ((WithLp.ofLp_eq_zero 2).ne.2 (hY.eigenvectorBasis.orthonormal.ne_zero i))
      (by rw [hY.mulVec_eigenvectorBasis i]; ext j; simp [Complex.real_smul])
  have hle : ∀ i, Real.exp (θ * hY.eigenvalues i) ≤
      1 + θ * hY.eigenvalues i + θ ^ 2 * hY.eigenvalues i ^ 2 := fun i => by
    have h1 : θ * hY.eigenvalues i ≤ 1 := (mul_le_mul_of_nonneg_left (hl i) hθ).trans hθL
    have := exp_le_one_add_add_sq h1
    nlinarith
  have key := conj_diagonal_le (hY.eigenvectorUnitary : Matrix ι ι ℂ) hle
  rw [← (exp_smul_eq hY) θ] at key
  refine key.trans (le_of_eq ?_)
  set U := (hY.eigenvectorUnitary : Matrix ι ι ℂ)
  set l := hY.eigenvalues
  have hU : U * star U = 1 := (unitary_mul_star hY)
  have hU' : star U * U = 1 := (star_mul_unitary hY)
  have hYD : Y = U * diagonal (fun i => (l i : ℂ)) * star U := (eq_conj_diagonal hY)
  have hdiag : diagonal (fun i => ((1 + θ * l i + θ ^ 2 * l i ^ 2 : ℝ) : ℂ)) =
      1 + (θ : ℂ) • diagonal (fun i => (l i : ℂ)) +
        ((θ ^ 2 : ℝ) : ℂ) • (diagonal (fun i => (l i : ℂ)) * diagonal (fun i => (l i : ℂ))) := by
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h
      simp only [diagonal_apply_eq, Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply,
        smul_eq_mul]
      push_cast
      ring
    · simp [h]
  have hYY : Y * Y =
      U * (diagonal (fun i => (l i : ℂ)) * diagonal (fun i => (l i : ℂ))) * star U := by
    rw [hYD]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star U) U, hU', Matrix.one_mul]
  rw [hdiag, hYY, hYD, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
    Matrix.mul_one, hU, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]

lemma re_trace_mul_mono {P Q Q' : Matrix ι ι ℂ} (hP : P.PosSemidef) (h : Q ≤ Q') :
    (P * Q).trace.re ≤ (P * Q').trace.re := by
  have := re_trace_mul_nonneg hP (Matrix.le_iff.mp h)
  rw [Matrix.mul_sub, trace_sub, Complex.sub_re] at this
  linarith

variable {κ : Type*} {G : Finset κ} {p : κ → ℝ} {Y : κ → Matrix ι ι ℂ}

lemma sum_smul_exp_le_one_add (hp : ∀ T ∈ G, 0 ≤ p T) (hp1 : ∑ T ∈ G, p T = 1)
    (hY : ∀ T ∈ G, (Y T).IsHermitian) {L : ℝ} (hYL : ∀ T ∈ G, Y T ≤ (L : ℂ) • 1)
    (hmean : ∑ T ∈ G, (p T : ℂ) • Y T = 0) {V : Matrix ι ι ℂ}
    (hvar : ∑ T ∈ G, (p T : ℂ) • (Y T * Y T) ≤ V) {θ : ℝ} (hθ : 0 ≤ θ) (hθL : θ * L ≤ 1) :
    ∑ T ∈ G, (p T : ℂ) • exp (θ • Y T) ≤ 1 + ((θ ^ 2 : ℝ) : ℂ) • V := by
  calc ∑ T ∈ G, (p T : ℂ) • exp (θ • Y T)
      ≤ ∑ T ∈ G, (p T : ℂ) • (1 + (θ : ℂ) • Y T + ((θ ^ 2 : ℝ) : ℂ) • (Y T * Y T)) :=
        sum_le_sum fun T hT => smul_le_smul_of_nonneg_real
          (exp_smul_le_quadratic (hY T hT) (hYL T hT) hθ hθL) (hp T hT)
    _ = (∑ T ∈ G, (p T : ℂ)) • 1 + (θ : ℂ) • ∑ T ∈ G, (p T : ℂ) • Y T +
          ((θ ^ 2 : ℝ) : ℂ) • ∑ T ∈ G, (p T : ℂ) • (Y T * Y T) := by
        rw [sum_smul, smul_sum, smul_sum, ← sum_add_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun T _ => ?_
        rw [smul_add, smul_add, smul_comm (p T : ℂ) (θ : ℂ), smul_comm (p T : ℂ)]
    _ = 1 + ((θ ^ 2 : ℝ) : ℂ) • ∑ T ∈ G, (p T : ℂ) • (Y T * Y T) := by
        rw [hmean, smul_zero, add_zero, ← Complex.ofReal_sum, hp1, Complex.ofReal_one,
          one_smul]
    _ ≤ 1 + ((θ ^ 2 : ℝ) : ℂ) • V := by
        rw [Matrix.le_iff, add_sub_add_left_eq_sub, ← smul_sub]
        exact (Matrix.le_iff.mp hvar).smul (Complex.zero_le_real.mpr (sq_nonneg θ))

lemma sum_traceExpRemainder_le (hp : ∀ T ∈ G, 0 ≤ p T) (hp1 : ∑ T ∈ G, p T = 1)
    (hY : ∀ T ∈ G, (Y T).IsHermitian) {L : ℝ} (hYL : ∀ T ∈ G, Y T ≤ (L : ℂ) • 1)
    (hmean : ∑ T ∈ G, (p T : ℂ) • Y T = 0) {V : Matrix ι ι ℂ}
    (hvar : ∑ T ∈ G, (p T : ℂ) • (Y T * Y T) ≤ V) {v : ℝ} (hVv : V ≤ (v : ℂ) • 1)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθL : θ * L ≤ 1) {S : Matrix ι ι ℂ} (hS : S.IsHermitian) :
    ∑ T ∈ G, p T * traceExpRemainder θ (S + Y T) ≤
      (1 + θ ^ 2 * v) * traceExpRemainder θ S + θ ^ 2 * V.trace.re +
        θ ^ 3 * (S * V).trace.re := by
  set E := exp (θ • S)
  set R := E - 1 - (θ : ℂ) • S
  set d : ℝ := (Fintype.card ι : ℝ)
  have hE : E.PosSemidef := (posSemidef_exp_smul hS) θ
  have hR : R.PosSemidef := posSemidef_exp_sub_one_sub hS θ
  have h1 : ∀ T ∈ G, (exp (θ • (S + Y T))).trace.re ≤ (E * exp (θ • Y T)).trace.re :=
    fun T hT => by
      rw [smul_add]
      exact golden_thompson (isHermitian_real_smul hS θ) (isHermitian_real_smul (hY T hT) θ)
  have h2 : ∑ T ∈ G, p T * (E * exp (θ • Y T)).trace.re =
      (E * ∑ T ∈ G, (p T : ℂ) • exp (θ • Y T)).trace.re := by
    rw [Matrix.mul_sum, trace_sum, Complex.re_sum]
    refine sum_congr rfl fun T _ => ?_
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  have h3 := re_trace_mul_mono hE (sum_smul_exp_le_one_add hp hp1 hY hYL hmean hvar hθ hθL)
  have h4 : (E * (1 + ((θ ^ 2 : ℝ) : ℂ) • V)).trace.re =
      E.trace.re + θ ^ 2 * (E * V).trace.re := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, trace_add, trace_smul, Complex.add_re,
      smul_eq_mul, Complex.re_ofReal_mul]
  have h5 : (E * V).trace.re = (R * V).trace.re + V.trace.re + θ * (S * V).trace.re := by
    have e : E = R + 1 + (θ : ℂ) • S := by simp only [R]; abel
    rw [e, Matrix.add_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, trace_add,
      trace_add, trace_smul, Complex.add_re, Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul]
  have h6 : (R * V).trace.re ≤ v * R.trace.re := re_trace_mul_le hR hVv
  have h7 : R.trace.re = traceExpRemainder θ S := (traceExpRemainder_eq θ S).symm
  have h8 : ∑ T ∈ G, p T * (Y T).trace.re = 0 := by
    have := congrArg (fun X : Matrix ι ι ℂ => X.trace.re) hmean
    simp only [trace_sum, trace_smul, Complex.re_sum, smul_eq_mul, Complex.re_ofReal_mul,
      trace_zero, Complex.zero_re] at this
    exact this
  have h9 : ∀ T, traceExpRemainder θ (S + Y T) =
      (exp (θ • (S + Y T))).trace.re - θ * (S.trace.re + (Y T).trace.re) - d := fun T => by
    rw [traceExpRemainder, trace_add, Complex.add_re]
  have hsum : ∑ T ∈ G, p T * traceExpRemainder θ (S + Y T) =
      ∑ T ∈ G, p T * (exp (θ • (S + Y T))).trace.re - (θ * S.trace.re + d) * ∑ T ∈ G, p T -
        θ * ∑ T ∈ G, p T * (Y T).trace.re := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun T _ => ?_
    rw [h9]
    ring
  have hle : ∑ T ∈ G, p T * (exp (θ • (S + Y T))).trace.re ≤
      ∑ T ∈ G, p T * (E * exp (θ • Y T)).trace.re :=
    sum_le_sum fun T hT => mul_le_mul_of_nonneg_left (h1 T hT) (hp T hT)
  have hrem : traceExpRemainder θ S = E.trace.re - θ * S.trace.re - d := rfl
  have hθ2 : 0 ≤ θ ^ 2 := sq_nonneg θ
  have h6' := mul_le_mul_of_nonneg_left h6 hθ2
  have key : ∑ T ∈ G, p T * (exp (θ • (S + Y T))).trace.re ≤
      E.trace.re + θ ^ 2 * (v * R.trace.re) + θ ^ 2 * V.trace.re +
        θ ^ 3 * (S * V).trace.re := by
    calc _ ≤ _ := hle
      _ = _ := h2
      _ ≤ _ := h3
      _ = E.trace.re + θ ^ 2 * (E * V).trace.re := h4
      _ = E.trace.re + θ ^ 2 * (R * V).trace.re + θ ^ 2 * V.trace.re +
          θ ^ 3 * (S * V).trace.re := by rw [h5]; ring
      _ ≤ _ := by linarith
  rw [h7] at key
  rw [hsum, h8, hp1]
  have hexp : (1 + θ ^ 2 * v) * traceExpRemainder θ S =
      traceExpRemainder θ S + θ ^ 2 * (v * traceExpRemainder θ S) := by ring
  linarith

end Remainder

section Bernstein

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ β : Type*} {G : Finset κ} {p : κ → ℝ}

lemma sampleAverage_traceExpRemainder_le (hp : ∀ T ∈ G, 0 ≤ p T) (hp1 : ∑ T ∈ G, p T = 1)
    (Y : κ → β → Matrix ι ι ℂ) (j : β) (hY : ∀ T ∈ G, (Y T j).IsHermitian) {L : ℝ}
    (hYL : ∀ T ∈ G, Y T j ≤ (L : ℂ) • 1) (hmean : ∑ T ∈ G, (p T : ℂ) • Y T j = 0)
    {V : Matrix ι ι ℂ} (hvar : ∑ T ∈ G, (p T : ℂ) • (Y T j * Y T j) ≤ V) (hV : V.PosSemidef)
    {v : ℝ} (hv : 0 ≤ v) (hVv : V ≤ (v : ℂ) • 1) {θ : ℝ} (hθ : 0 ≤ θ) (hθL : θ * L ≤ 1)
    (N : ℕ) :
    sampleAverage G p Y (fun S => traceExpRemainder θ (S j)) N 0 ≤
      N * (θ ^ 2 * V.trace.re) * (1 + θ ^ 2 * v) ^ N := by
  set Φ : (β → Matrix ι ι ℂ) → ℝ := fun S => traceExpRemainder θ (S j)
  set ℓ : (β → Matrix ι ι ℂ) → ℝ := fun S => (S j * V).trace.re
  have hP : ∀ (S : β → Matrix ι ι ℂ), ∀ T ∈ G, (S j).IsHermitian → ((S + Y T) j).IsHermitian :=
    fun S T hT hS => hS.add (hY T hT)
  have hstep : ∀ S : β → Matrix ι ι ℂ, (S j).IsHermitian →
      ∑ T ∈ G, p T * Φ (S + Y T) ≤
        (1 + θ ^ 2 * v) * Φ S + θ ^ 2 * V.trace.re + θ ^ 3 * ℓ S :=
    fun S hS => sum_traceExpRemainder_le hp hp1 hY hYL hmean hvar hVv hθ hθL hS
  have hℓ : ∀ (S : β → Matrix ι ι ℂ) T, ℓ (S + Y T) = ℓ S + ℓ (Y T) := fun S T => by
    simp only [ℓ, Pi.add_apply, Matrix.add_mul, trace_add, Complex.add_re]
  have hℓmean : ∑ T ∈ G, p T * ℓ (Y T) = 0 := by
    have := congrArg (fun X : Matrix ι ι ℂ => (X * V).trace.re) hmean
    simp only [Matrix.sum_mul, Matrix.smul_mul, trace_sum, trace_smul, Complex.re_sum,
      smul_eq_mul, Complex.re_ofReal_mul, Matrix.zero_mul, trace_zero, Complex.zero_re] at this
    exact this
  have htr : 0 ≤ V.trace.re := (Complex.le_def.mp hV.trace_nonneg).1
  induction N with
  | zero => simp [sampleAverage_zero, Φ, traceExpRemainder_zero]
  | succ N ih =>
    rw [sampleAverage_succ]
    have h1 := sampleAverage_mono G p Y hp (fun S => (S j).IsHermitian) hP hstep N
      (S := 0) isHermitian_zero
    rw [sampleAverage_affine G p Y hp1 Φ ℓ, sampleAverage_additive G p Y hp1 ℓ hℓ hℓmean] at h1
    have hℓ0 : ℓ 0 = 0 := by simp [ℓ]
    rw [hℓ0, mul_zero, add_zero] at h1
    have hc : 0 ≤ θ ^ 2 * V.trace.re := mul_nonneg (sq_nonneg θ) htr
    have hr1 : 0 ≤ θ ^ 2 * v := mul_nonneg (sq_nonneg θ) hv
    have hr : 1 ≤ (1 + θ ^ 2 * v) ^ N := one_le_pow₀ (by linarith)
    calc sampleAverage G p Y (fun S => ∑ T ∈ G, p T * Φ (S + Y T)) N 0
        ≤ (1 + θ ^ 2 * v) * sampleAverage G p Y Φ N 0 + θ ^ 2 * V.trace.re := h1
      _ ≤ (1 + θ ^ 2 * v) * (N * (θ ^ 2 * V.trace.re) * (1 + θ ^ 2 * v) ^ N) +
          θ ^ 2 * V.trace.re :=
          add_le_add (mul_le_mul_of_nonneg_left ih (by linarith : (0 : ℝ) ≤ 1 + θ ^ 2 * v)) le_rfl
      _ ≤ ((N + 1 : ℕ) : ℝ) * (θ ^ 2 * V.trace.re) * (1 + θ ^ 2 * v) ^ (N + 1) := by
          push_cast
          rw [pow_succ (1 + θ ^ 2 * v) N]
          nlinarith [mul_le_mul_of_nonneg_left hr hc,
            mul_nonneg (mul_nonneg hc (zero_le_one.trans hr)) hr1]

theorem exists_sample_forall_le_smul_one (hp : ∀ T ∈ G, 0 ≤ p T) (hp1 : ∑ T ∈ G, p T = 1)
    (J : Finset β) (Y : β → κ → Matrix ι ι ℂ) (L θ v t : β → ℝ) (V : β → Matrix ι ι ℂ)
    (hY : ∀ j ∈ J, ∀ T ∈ G, (Y j T).IsHermitian) (hYL : ∀ j ∈ J, ∀ T ∈ G, Y j T ≤ (L j : ℂ) • 1)
    (hmean : ∀ j ∈ J, ∑ T ∈ G, (p T : ℂ) • Y j T = 0)
    (hvar : ∀ j ∈ J, ∑ T ∈ G, (p T : ℂ) • (Y j T * Y j T) ≤ V j)
    (hV : ∀ j ∈ J, (V j).PosSemidef) (hv : ∀ j ∈ J, 0 ≤ v j)
    (hVv : ∀ j ∈ J, V j ≤ (v j : ℂ) • 1) (hθ : ∀ j ∈ J, 0 < θ j)
    (hθL : ∀ j ∈ J, θ j * L j ≤ 1) (ht : ∀ j ∈ J, 0 < t j) (N : ℕ)
    (hN : ∑ j ∈ J, N * (θ j ^ 2 * (V j).trace.re) * (1 + θ j ^ 2 * v j) ^ N /
      (Real.exp (θ j * t j) - θ j * t j - 1) < 1) :
    ∃ s : Fin N → κ, (∀ k, s k ∈ G) ∧ ∀ j ∈ J, ∑ k, Y j (s k) ≤ (t j : ℂ) • 1 := by
  set c : β → ℝ := fun j => Real.exp (θ j * t j) - θ j * t j - 1
  have hc : ∀ j ∈ J, 0 < c j := fun j hj => by
    have h := Real.add_one_lt_exp (mul_pos (hθ j hj) (ht j hj)).ne'
    simp only [c]
    linarith
  set Z : κ → β → Matrix ι ι ℂ := fun T j => Y j T
  set Φ : (β → Matrix ι ι ℂ) → ℝ := fun S => ∑ j ∈ J, (c j)⁻¹ * traceExpRemainder (θ j) (S j)
  have havg : sampleAverage G p Z Φ N 0 < 1 := by
    rw [sampleAverage_sum]
    refine lt_of_le_of_lt (sum_le_sum fun j hj => ?_) hN
    rw [sampleAverage_const_mul]
    have h := sampleAverage_traceExpRemainder_le hp hp1 Z j (hY j hj) (hYL j hj) (hmean j hj)
      (hvar j hj) (hV j hj) (hv j hj) (hVv j hj) (hθ j hj).le (hθL j hj) N
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (hc j hj).le)
  obtain ⟨s, hs, hΦ⟩ := exists_sample_of_sampleAverage_lt G p Z hp hp1 Φ N 0 havg
  rw [zero_add] at hΦ
  refine ⟨s, hs, fun j hj => ?_⟩
  have hsum : (∑ k, Z (s k)) j = ∑ k, Y j (s k) := by simp [Z, Finset.sum_apply]
  have hherm : (∑ k, Y j (s k)).IsHermitian :=
    isHermitian_finset_sum _ _ fun k _ => hY j hj (s k) (hs k)
  have hnn : ∀ i ∈ J, 0 ≤ (c i)⁻¹ * traceExpRemainder (θ i) ((∑ k, Z (s k)) i) :=
    fun i hi => by
      refine mul_nonneg (inv_nonneg.mpr (hc i hi).le) (traceExpRemainder_nonneg ?_ _)
      have : (∑ k, Z (s k)) i = ∑ k, Y i (s k) := by simp [Z, Finset.sum_apply]
      rw [this]
      exact isHermitian_finset_sum _ _ fun k _ => hY i hi (s k) (hs k)
  have hj1 : (c j)⁻¹ * traceExpRemainder (θ j) (∑ k, Y j (s k)) < 1 := by
    rw [← hsum]
    exact lt_of_le_of_lt (single_le_sum hnn hj) hΦ
  by_contra hcon
  have h2 := exp_sub_sub_one_le_traceExpRemainder hherm (hθ j hj) (ht j hj).le hcon
  have h3 : 1 ≤ (c j)⁻¹ * traceExpRemainder (θ j) (∑ k, Y j (s k)) := by
    rw [inv_mul_eq_div, le_div_iff₀ (hc j hj), one_mul]
    exact h2
  linarith

end Bernstein

end B0156
