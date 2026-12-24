module

public import B0098.Matrix.TraceNorm

@[expose] public section

namespace B0098

open Matrix Statements
open scoped ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem le_sqrt_of_sq_le_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (h : x ^ 2 ≤ y) : x ≤ Real.sqrt y := by
  rw [← Real.sqrt_sq hx]
  exact Real.sqrt_le_sqrt h

theorem le_of_sq_le_sq_of_nonneg {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  by_contra hc
  have hc' := not_le.mp hc
  nlinarith

theorem sqrt_mul_add_le {p p' p'' q q' q'' : ℝ} (hp : 0 ≤ p) (hp' : 0 ≤ p') (hp'' : 0 ≤ p'')
    (hq : 0 ≤ q) (hq' : 0 ≤ q') (hq'' : 0 ≤ q'') (h1 : p + p' + p'' = 1)
    (h2 : q + q' + q'' = 1) :
    Real.sqrt p * Real.sqrt q + Real.sqrt p' * Real.sqrt q' + Real.sqrt (p'' * q'') ≤
      Real.sqrt (1 - (p - q) ^ 2) := by
  rw [Real.sqrt_mul hp'' q'']
  have ha := Real.sq_sqrt hp
  have ha' := Real.sq_sqrt hp'
  have ha'' := Real.sq_sqrt hp''
  have hb := Real.sq_sqrt hq
  have hb' := Real.sq_sqrt hq'
  have hb'' := Real.sq_sqrt hq''
  have hc := Real.sq_sqrt (show 0 ≤ 1 - p by linarith)
  have hd := Real.sq_sqrt (show 0 ≤ 1 - q by linarith)
  have n1 := Real.sqrt_nonneg p
  have n2 := Real.sqrt_nonneg q
  have n7 := Real.sqrt_nonneg (1 - p)
  have n8 := Real.sqrt_nonneg (1 - q)
  generalize Real.sqrt p = a at *
  generalize Real.sqrt q = b at *
  generalize Real.sqrt p' = a' at *
  generalize Real.sqrt q' = b' at *
  generalize Real.sqrt p'' = a'' at *
  generalize Real.sqrt q'' = b'' at *
  generalize Real.sqrt (1 - p) = c at *
  generalize Real.sqrt (1 - q) = d at *
  have hA : a' * b' + a'' * b'' ≤ c * d := by
    refine le_of_sq_le_sq_of_nonneg (mul_nonneg n7 n8) ?_
    have e : (c * d) ^ 2 = (a' ^ 2 + a'' ^ 2) * (b' ^ 2 + b'' ^ 2) := by
      rw [mul_pow, hc, hd, ha', ha'', hb', hb'']
      linarith [show (1 - p) * (1 - q) = (p' + p'') * (q' + q'') by
        rw [show 1 - p = p' + p'' by linarith, show 1 - q = q' + q'' by linarith]]
    rw [e]
    nlinarith [sq_nonneg (a' * b'' - a'' * b')]
  have hB : (a * b + c * d) ^ 2 ≤ 1 - (p - q) ^ 2 := by
    have e : (a * b + c * d) ^ 2 = a ^ 2 * b ^ 2 + c ^ 2 * d ^ 2 + 2 * (a * c) * (b * d) := by
      ring
    have hAM : 2 * (a * c) * (b * d) ≤ a ^ 2 * c ^ 2 + b ^ 2 * d ^ 2 := by
      nlinarith [sq_nonneg (a * c - b * d)]
    rw [e]
    rw [ha, hb, hc, hd] at hAM ⊢
    nlinarith
  calc a * b + a' * b' + a'' * b'' = a * b + (a' * b' + a'' * b'') := by ring
    _ ≤ a * b + c * d := by linarith
    _ ≤ Real.sqrt (1 - (p - q) ^ 2) :=
        le_sqrt_of_sq_le_of_nonneg (add_nonneg (mul_nonneg n1 n2) (mul_nonneg n7 n8)) hB

theorem one_sub_mul_one_sub {Q : Matrix ι ι ℂ} (hQQ : Q * Q = Q) :
    (1 - Q) * (1 - Q) = 1 - Q := by
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hQQ]
  simp

theorem traceNorm_mul_le_frobeniusNorm {A B Q : Matrix ι ι ℂ} (hQQ : Q * Q = Q) :
    traceNorm (A * B) ≤ frobeniusNorm (A * Q) * frobeniusNorm (Q * B) +
      frobeniusNorm (A * (1 - Q)) * frobeniusNorm ((1 - Q) * B) := by
  obtain ⟨W, hW, -, htr⟩ := exists_polar (A * B) (posSemidef_conjTranspose_mul_self _)
  have e : A * B * W = (A * Q) * (Q * B * W) + (A * (1 - Q)) * ((1 - Q) * B * W) := by
    calc A * B * W = A * (Q * Q + (1 - Q) * (1 - Q)) * B * W := by
          rw [hQQ, one_sub_mul_one_sub hQQ]
          simp
      _ = _ := by simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  have key : traceNorm (A * B) = ((A * Q) * (Q * B * W)).trace.re +
      ((A * (1 - Q)) * ((1 - Q) * B * W)).trace.re := by
    rw [← Complex.add_re, ← trace_add, ← e, htr, Complex.ofReal_re]
  rw [key]
  refine add_le_add ((Complex.re_le_norm _).trans ((norm_trace_mul_le _ _).trans ?_))
    ((Complex.re_le_norm _).trans ((norm_trace_mul_le _ _).trans ?_))
  · exact mul_le_mul_of_nonneg_left (frobeniusNorm_mul_le_right hW _) (frobeniusNorm_nonneg _)
  · exact mul_le_mul_of_nonneg_left (frobeniusNorm_mul_le_right hW _) (frobeniusNorm_nonneg _)

omit [DecidableEq ι] in
theorem frobeniusNorm_mul_eq {A Q : Matrix ι ι ℂ} (hA : Aᴴ = A) (hQ : Qᴴ = Q)
    (hQQ : Q * Q = Q) : frobeniusNorm (A * Q) = Real.sqrt (Q * (A * A)).trace.re := by
  rw [← Real.sqrt_sq (frobeniusNorm_nonneg _), frobeniusNorm_sq_eq_re_trace, conjTranspose_mul,
    hA, hQ, show Q * A * (A * Q) = Q * (A * A) * Q by simp only [Matrix.mul_assoc],
    trace_mul_cycle, hQQ]

omit [DecidableEq ι] in
theorem frobeniusNorm_mul_eq' {B Q : Matrix ι ι ℂ} (hB : Bᴴ = B) (hQ : Qᴴ = Q)
    (hQQ : Q * Q = Q) : frobeniusNorm (Q * B) = Real.sqrt (Q * (B * B)).trace.re := by
  rw [← Real.sqrt_sq (frobeniusNorm_nonneg _), frobeniusNorm_sq_eq_re_trace', conjTranspose_mul,
    hB, hQ, show Q * B * (B * Q) = Q * (B * B) * Q by simp only [Matrix.mul_assoc],
    trace_mul_cycle, hQQ]

theorem fidelity_eq {ρ σ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    fidelity ρ σ = traceNorm (hρ.1.cfc Real.sqrt * hσ.1.cfc Real.sqrt) +
      Real.sqrt ((1 - ρ.trace.re) * (1 - σ.trace.re)) := by
  rw [fidelity, sqrt_eq_cfc hρ, sqrt_eq_cfc hσ]

theorem fidelity_nonneg (ρ σ : Matrix ι ι ℂ) : 0 ≤ fidelity ρ σ :=
  add_nonneg (traceNorm_nonneg _) (Real.sqrt_nonneg _)

theorem re_trace_one_sub_mul (Q M : Matrix ι ι ℂ) :
    ((1 - Q) * M).trace.re = M.trace.re - (Q * M).trace.re := by
  rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re]

theorem fidelity_le_sqrt {ρ σ Q : Matrix ι ι ℂ} (hρ : Subnormalised ρ) (hσ : Subnormalised σ)
    (hQ : Q.PosSemidef) (hQ1 : (1 - Q).PosSemidef) (hQQ : Q * Q = Q) :
    fidelity ρ σ ≤ Real.sqrt (1 - ((Q * ρ).trace.re - (Q * σ).trace.re) ^ 2) := by
  have hQh : Qᴴ = Q := hQ.1
  have hQh' : (1 - Q)ᴴ = 1 - Q := by rw [conjTranspose_sub, conjTranspose_one, hQh]
  have hQQ' := one_sub_mul_one_sub hQQ
  have h1 := traceNorm_mul_le_frobeniusNorm (A := hρ.1.1.cfc Real.sqrt)
    (B := hσ.1.1.cfc Real.sqrt) hQQ
  rw [frobeniusNorm_mul_eq (conjTranspose_cfc _ _) hQh hQQ,
    frobeniusNorm_mul_eq' (conjTranspose_cfc _ _) hQh hQQ,
    frobeniusNorm_mul_eq (conjTranspose_cfc _ _) hQh' hQQ',
    frobeniusNorm_mul_eq' (conjTranspose_cfc _ _) hQh' hQQ', cfc_sqrt_mul_self hρ.1,
    cfc_sqrt_mul_self hσ.1, re_trace_one_sub_mul, re_trace_one_sub_mul] at h1
  rw [fidelity_eq hρ.1 hσ.1]
  have hp := re_trace_mul_nonneg hQ hρ.1
  have hq := re_trace_mul_nonneg hQ hσ.1
  have hp' := re_trace_mul_nonneg hQ1 hρ.1
  have hq' := re_trace_mul_nonneg hQ1 hσ.1
  rw [re_trace_one_sub_mul] at hp' hq'
  have h2 := sqrt_mul_add_le hp hp' (sub_nonneg.mpr hρ.2) hq hq' (sub_nonneg.mpr hσ.2)
    (by ring) (by ring)
  linarith

theorem fidelity_le_one {ρ σ : Matrix ι ι ℂ} (hρ : Subnormalised ρ) (hσ : Subnormalised σ) :
    fidelity ρ σ ≤ 1 := by
  have h := fidelity_le_sqrt hρ hσ PosSemidef.one (by rw [sub_self]; exact PosSemidef.zero)
    (Matrix.one_mul 1)
  calc fidelity ρ σ ≤ _ := h
    _ ≤ Real.sqrt 1 :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ((1 * ρ).trace.re - (1 * σ).trace.re)])
    _ = 1 := Real.sqrt_one

theorem abs_sub_le_purifiedDistance {ρ σ Q : Matrix ι ι ℂ} (hρ : Subnormalised ρ)
    (hσ : Subnormalised σ) (hQ : Q.PosSemidef) (hQ1 : (1 - Q).PosSemidef) (hQQ : Q * Q = Q) :
    |(Q * ρ).trace.re - (Q * σ).trace.re| ≤ purifiedDistance ρ σ := by
  have h := fidelity_le_sqrt hρ hσ hQ hQ1 hQQ
  have hF := fidelity_nonneg ρ σ
  have hp := re_trace_mul_nonneg hQ hρ.1
  have hq := re_trace_mul_nonneg hQ hσ.1
  have hp1 := re_trace_mul_le hQ1 hρ.1
  have hq1 := re_trace_mul_le hQ1 hσ.1
  have hρ2 := hρ.2
  have hσ2 := hσ.2
  have hl : 0 ≤ 1 - ((Q * ρ).trace.re - (Q * σ).trace.re) := by linarith
  have hr : 0 ≤ 1 + ((Q * ρ).trace.re - (Q * σ).trace.re) := by linarith
  have hy : 0 ≤ 1 - ((Q * ρ).trace.re - (Q * σ).trace.re) ^ 2 := by nlinarith [mul_nonneg hl hr]
  have hsq : fidelity ρ σ ^ 2 ≤ 1 - ((Q * ρ).trace.re - (Q * σ).trace.re) ^ 2 := by
    rw [← Real.sq_sqrt hy]
    exact pow_le_pow_left₀ hF h 2
  rw [purifiedDistance, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith)

theorem traceDistance_le_purifiedDistance {ρ σ : Matrix ι ι ℂ} (hρ : Subnormalised ρ)
    (hσ : Subnormalised σ) : traceDistance ρ σ ≤ purifiedDistance ρ σ := by
  have hD : (ρ - σ).IsHermitian := hρ.1.1.sub hσ.1.1
  rw [traceDistance_eq_max hD, sum_max_eq_re_trace hD, sum_max_neg_eq_re_trace hD]
  refine max_le ?_ ?_
  · have h := abs_sub_le_purifiedDistance hρ hσ (posSemidef_cfc_heaviside hD id)
      (posSemidef_one_sub_cfc_heaviside' hD id) (cfc_heaviside_mul_self hD id)
    rw [Matrix.mul_sub, trace_sub, Complex.sub_re]
    exact (le_abs_self _).trans h
  · have h := abs_sub_le_purifiedDistance hρ hσ (posSemidef_cfc_heaviside hD (fun x => -x))
      (posSemidef_one_sub_cfc_heaviside' hD (fun x => -x))
      (cfc_heaviside_mul_self hD (fun x => -x))
    rw [Matrix.mul_sub, trace_sub, Complex.sub_re]
    exact (neg_le_abs _).trans h

end B0098
