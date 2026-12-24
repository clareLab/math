module

public import B0098.Matrix.Fidelity

@[expose] public section

namespace B0098

open Matrix Statements
open scoped ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem cfc_add {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    hA.cfc (fun x => f x + g x) = hA.cfc f + hA.cfc g := by
  rw [cfc_eq_conj, cfc_eq_conj, cfc_eq_conj, ← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]
  simp only [Complex.ofReal_add]

theorem sign_mul_self_le_one (x : ℝ) :
    (heaviside x - heaviside (-x)) * (heaviside x - heaviside (-x)) ≤ 1 := by
  unfold heaviside
  split_ifs <;> norm_num

theorem sign_mul_self_eq (x : ℝ) :
    (heaviside x - heaviside (-x)) * x = max x 0 + max (-x) 0 := by
  rw [sub_mul, heaviside_mul_self_eq_max, heaviside_neg_mul_self_eq, sub_neg_eq_add]

theorem re_trace_sub_sqrt_sq_le {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ((hA.1.cfc Real.sqrt - hB.1.cfc Real.sqrt) *
      (hA.1.cfc Real.sqrt - hB.1.cfc Real.sqrt)).trace.re ≤ traceNorm (A - B) := by
  have haa := cfc_sqrt_mul_self hA
  have hbb := cfc_sqrt_mul_self hB
  have ha := posSemidef_cfc_sqrt hA
  have hb := posSemidef_cfc_sqrt hB
  generalize hA.1.cfc Real.sqrt = a at *
  generalize hB.1.cfc Real.sqrt = b at *
  subst haa hbb
  have hX : (a - b).IsHermitian := ha.1.sub hb.1
  have hP := posSemidef_cfc hX (f := fun x => max x 0) fun _ => le_max_right _ _
  have hN := posSemidef_cfc hX (f := fun x => max (-x) 0) fun _ => le_max_right _ _
  have hXX : hX.cfc (fun x => x) = a - b := cfc_id_eq hX
  have hSX : hX.cfc (fun x => heaviside x - heaviside (-x)) * (a - b) =
      hX.cfc (fun x => max x 0) + hX.cfc (fun x => max (-x) 0) := by
    have e : hX.cfc (fun x => heaviside x - heaviside (-x)) * hX.cfc (fun x => x) =
        hX.cfc (fun x => max x 0) + hX.cfc (fun x => max (-x) 0) := by
      rw [cfc_mul_cfc, ← cfc_add]
      exact cfc_congr_eigenvalues hX fun k => sign_mul_self_eq _
    rwa [hXX] at e
  have hcomm : (a - b) * hX.cfc (fun x => heaviside x - heaviside (-x)) =
      hX.cfc (fun x => heaviside x - heaviside (-x)) * (a - b) := by
    have e : hX.cfc (fun x => x) * hX.cfc (fun x => heaviside x - heaviside (-x)) =
        hX.cfc (fun x => heaviside x - heaviside (-x)) * hX.cfc (fun x => x) := by
      rw [cfc_mul_cfc, cfc_mul_cfc]
      exact cfc_congr_eigenvalues hX fun k => mul_comm _ _
    rwa [hXX] at e
  have hS : (1 - hX.cfc (fun x => heaviside x - heaviside (-x)) *
      (hX.cfc (fun x => heaviside x - heaviside (-x)))ᴴ).PosSemidef := by
    rw [conjTranspose_cfc, cfc_mul_cfc, ← cfc_const_one hX]
    exact posSemidef_cfc_sub hX fun k => sign_mul_self_le_one _
  have hD : hX.cfc (fun x => max x 0) - hX.cfc (fun x => max (-x) 0) = a - b := by
    rw [← cfc_sub]
    exact (cfc_congr_eigenvalues hX fun k => max_sub_max_eq _).trans hXX
  have h1 := re_trace_mul_le_traceNorm (a * a - b * b) hS
  generalize hX.cfc (fun x => heaviside x - heaviside (-x)) = S at hSX hcomm h1
  generalize hX.cfc (fun x => max x 0) = P at hP hSX hD
  generalize hX.cfc (fun x => max (-x) 0) = N at hN hSX hD
  have e2 : (a * a - b * b) * S + (a * a - b * b) * S =
      (a - b) * (a + b) * S + (a + b) * (a - b) * S := by noncomm_ring
  have e4 : ((a * a - b * b) * S).trace = (S * (a - b) * (a + b)).trace := by
    have t := congrArg Matrix.trace e2
    rw [trace_add, trace_add, trace_mul_cycle (a - b) (a + b) S, Matrix.mul_assoc (a + b), hcomm,
      trace_mul_comm (a + b) (S * (a - b))] at t
    linear_combination t / 2
  have hPY : (P * (a + b)).trace.re = (P * (a - b)).trace.re + (P * (b + b)).trace.re := by
    rw [← Complex.add_re, ← trace_add, ← Matrix.mul_add, show a - b + (b + b) = a + b by abel]
  have hNY : (N * (a + b)).trace.re = -(N * (a - b)).trace.re + (N * (a + a)).trace.re := by
    rw [← Complex.neg_re, ← trace_neg, ← Matrix.mul_neg, ← Complex.add_re, ← trace_add,
      ← Matrix.mul_add, show -(a - b) + (a + a) = a + b by abel]
  have hPN : (P * (a - b)).trace.re - (N * (a - b)).trace.re = ((a - b) * (a - b)).trace.re := by
    rw [← Complex.sub_re, ← trace_sub, ← Matrix.sub_mul, hD]
  have hT : ((a * a - b * b) * S).trace.re = (P * (a + b)).trace.re + (N * (a + b)).trace.re := by
    rw [e4, hSX, Matrix.add_mul, trace_add, Complex.add_re]
  have h3 := re_trace_mul_nonneg hP (hb.add hb)
  have h4 := re_trace_mul_nonneg hN (ha.add ha)
  linarith

theorem one_sub_fidelity_le_traceDistance {ρ σ : Matrix ι ι ℂ} (hρ : Subnormalised ρ)
    (hσ : Subnormalised σ) : 1 - fidelity ρ σ ≤ traceDistance ρ σ := by
  rw [fidelity_eq hρ.1 hσ.1, traceDistance]
  have h1 := re_trace_le_traceNorm (hρ.1.1.cfc Real.sqrt * hσ.1.1.cfc Real.sqrt)
  have h2 := re_trace_sub_sqrt_sq_le hρ.1 hσ.1
  have haa := cfc_sqrt_mul_self hρ.1
  have hbb := cfc_sqrt_mul_self hσ.1
  generalize hρ.1.1.cfc Real.sqrt = a at *
  generalize hσ.1.1.cfc Real.sqrt = b at *
  have e : ((a - b) * (a - b)).trace = ρ.trace + σ.trace - ((a * b).trace + (a * b).trace) := by
    rw [show (a - b) * (a - b) = a * a + b * b - (a * b + b * a) by noncomm_ring, trace_sub,
      trace_add, trace_add, trace_mul_comm b a, haa, hbb]
  rw [e, Complex.sub_re, Complex.add_re, Complex.add_re] at h2
  have hr := hρ.2
  have hs := hσ.2
  have hm : 0 ≤ 1 - max ρ.trace.re σ.trace.re := sub_nonneg.mpr (max_le hr hs)
  have h3 : 1 - max ρ.trace.re σ.trace.re ≤ Real.sqrt ((1 - ρ.trace.re) * (1 - σ.trace.re)) := by
    refine le_sqrt_of_sq_le_of_nonneg hm ?_
    rw [sq]
    exact mul_le_mul (by linarith [le_max_left ρ.trace.re σ.trace.re])
      (by linarith [le_max_right ρ.trace.re σ.trace.re]) hm (by linarith)
  have h4 : |ρ.trace.re - σ.trace.re| =
      2 * max ρ.trace.re σ.trace.re - ρ.trace.re - σ.trace.re := by
    rcases le_total ρ.trace.re σ.trace.re with h | h
    · rw [abs_of_nonpos (by linarith), max_eq_right h]
      ring
    · rw [abs_of_nonneg (by linarith), max_eq_left h]
      ring
  rw [h4]
  linarith

theorem purifiedDistance_le_sqrt {ρ σ : Matrix ι ι ℂ} (hρ : Subnormalised ρ)
    (hσ : Subnormalised σ) : purifiedDistance ρ σ ≤ Real.sqrt (2 * traceDistance ρ σ) := by
  have h := one_sub_fidelity_le_traceDistance hρ hσ
  have hF := fidelity_nonneg ρ σ
  rw [purifiedDistance]
  apply Real.sqrt_le_sqrt
  rcases le_total (traceDistance ρ σ) 1 with hΔ | hΔ
  · have h' : (1 - traceDistance ρ σ) ^ 2 ≤ fidelity ρ σ ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith [sq_nonneg (traceDistance ρ σ)]
  · nlinarith [sq_nonneg (fidelity ρ σ)]

theorem fidelity_bounds : FidelityBounds := by
  intro ι _ _ ρ σ hρ hσ
  exact ⟨fidelity_nonneg ρ σ, fidelity_le_one hρ hσ⟩

theorem distance_comparison : DistanceComparison := by
  intro ι _ _ ρ σ hρ hσ
  exact ⟨traceDistance_le_purifiedDistance hρ hσ, purifiedDistance_le_sqrt hρ hσ,
    one_sub_fidelity_le_traceDistance hρ hσ⟩

end B0098
