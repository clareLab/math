module

public import B0098.Matrix.Smoothing
public import Mathlib.Data.Matrix.ColumnRowPartitioned

@[expose] public section

namespace B0098

open Matrix Statements
open scoped ComplexOrder MatrixOrder

variable {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ]

theorem norm_trace_mul_mul_le_traceNorm {m n k : Type} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] [Fintype k] (X : Matrix m n ℂ) {L : Matrix k m ℂ}
    (hL : (1 - Lᴴ * L).PosSemidef) {M : Matrix n k ℂ} (hM : (1 - M * Mᴴ).PosSemidef) :
    ‖(L * X * M).trace‖ ≤ traceNorm X := by
  have h := posSemidef_conjTranspose_mul_self X
  obtain ⟨W, hW, hWX, -⟩ := exists_polar X h
  have hRR : h.1.cfc (fun x => Real.sqrt (Real.sqrt x)) *
      h.1.cfc (fun x => Real.sqrt (Real.sqrt x)) = h.1.cfc Real.sqrt := by
    rw [cfc_mul_cfc]
    exact cfc_congr_eigenvalues _ fun k => Real.mul_self_sqrt (Real.sqrt_nonneg _)
  have hRh := conjTranspose_cfc h.1 (fun x => Real.sqrt (Real.sqrt x))
  generalize h.1.cfc (fun x => Real.sqrt (Real.sqrt x)) = R at hRR hRh
  have htr : (L * X * M).trace = ((L * (Wᴴ * R)) * (R * M)).trace := by
    rw [← hWX, ← hRR]
    simp only [Matrix.mul_assoc]
  have h1 : frobeniusNorm (L * (Wᴴ * R)) ≤ frobeniusNorm R :=
    (frobeniusNorm_mul_le_left hL _).trans
      (frobeniusNorm_mul_le_left (C := Wᴴ) (by rw [conjTranspose_conjTranspose]; exact hW) R)
  have h2 : frobeniusNorm (R * M) ≤ frobeniusNorm R := frobeniusNorm_mul_le_right hM R
  have hF : frobeniusNorm R * frobeniusNorm R = traceNorm X := by
    rw [← sq, frobeniusNorm_sq_eq_re_trace, hRh, hRR, traceNorm_eq X h]
  calc ‖(L * X * M).trace‖ = ‖((L * (Wᴴ * R)) * (R * M)).trace‖ := by rw [htr]
    _ ≤ frobeniusNorm (L * (Wᴴ * R)) * frobeniusNorm (R * M) := norm_trace_mul_le _ _
    _ ≤ frobeniusNorm R * frobeniusNorm R :=
        mul_le_mul h1 h2 (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _)
    _ = traceNorm X := hF

theorem norm_trace_le_traceNorm_sqrt {k : Type} [Fintype k] {ρ σ : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) {A B : Matrix ι k ℂ} (hA : A * Aᴴ = ρ)
    (hB : B * Bᴴ = σ) :
    ‖(Aᴴ * B).trace‖ ≤ traceNorm (hρ.1.cfc Real.sqrt * hσ.1.cfc Real.sqrt) := by
  obtain ⟨hVA, hV⟩ := factor_through_sqrt hρ hA
  obtain ⟨hWB, hW⟩ := factor_through_sqrt hσ hB
  generalize hρ.1.cfc pseudoInverseSqrt * A = V at hVA hV
  generalize hσ.1.cfc pseudoInverseSqrt * B = W at hWB hW
  have e : Aᴴ * B = Vᴴ * (hρ.1.cfc Real.sqrt * hσ.1.cfc Real.sqrt) * W := by
    rw [← hVA, ← hWB, conjTranspose_mul, conjTranspose_cfc]
    simp only [Matrix.mul_assoc]
  rw [e]
  exact norm_trace_mul_mul_le_traceNorm _ (by rw [conjTranspose_conjTranspose]; exact hV) hW

theorem exists_trace_eq_traceNorm {ρ σ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    ∃ A B : Matrix ι (ι ⊕ ι) ℂ, A * Aᴴ = ρ ∧ B * Bᴴ = σ ∧
      (Aᴴ * B).trace = (traceNorm (hρ.1.cfc Real.sqrt * hσ.1.cfc Real.sqrt) : ℂ) := by
  obtain ⟨W, hW, -, htr⟩ := exists_polar (hρ.1.cfc Real.sqrt * hσ.1.cfc Real.sqrt)
    (posSemidef_conjTranspose_mul_self _)
  have hR : (σ - hσ.1.cfc Real.sqrt * W * (hσ.1.cfc Real.sqrt * W)ᴴ).PosSemidef := by
    have h := posSemidef_sub_congr hW (hσ.1.cfc Real.sqrt)
    rw [Matrix.mul_one, cfc_sqrt_mul_conjTranspose hσ] at h
    convert h using 2
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  refine ⟨fromCols (hρ.1.cfc Real.sqrt) 0,
    fromCols (hσ.1.cfc Real.sqrt * W) (hR.1.cfc Real.sqrt), ?_, ?_, ?_⟩
  · rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows,
      conjTranspose_zero, Matrix.zero_mul, add_zero, cfc_sqrt_mul_conjTranspose hρ]
  · rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows,
      cfc_sqrt_mul_conjTranspose hR]
    abel
  · rw [trace_mul_comm, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows,
      conjTranspose_zero, Matrix.mul_zero, add_zero, conjTranspose_cfc, trace_mul_cycle, htr]

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem stack_mul_conjTranspose {k : Type} [Fintype k] (K : μ → Matrix κ ι ℂ)
    (A B : Matrix ι k ℂ) :
    (Matrix.of fun a (p : μ × k) => (K p.1 * A) a p.2) *
        (Matrix.of fun a (p : μ × k) => (K p.1 * B) a p.2)ᴴ =
      ∑ m, K m * (A * Bᴴ) * (K m)ᴴ := by
  ext a a'
  rw [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [show K m * (A * Bᴴ) * (K m)ᴴ = (K m * A) * (K m * B)ᴴ by
    rw [conjTranspose_mul]; simp only [Matrix.mul_assoc], Matrix.mul_apply]
  simp only [conjTranspose_apply, of_apply]

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem posSemidef_kraus (K : μ → Matrix κ ι ℂ) {Y : Matrix ι ι ℂ} (hY : Y.PosSemidef) :
    (∑ m, K m * Y * (K m)ᴴ).PosSemidef :=
  posSemidef_sum _ fun m _ => hY.mul_mul_conjTranspose_same (K m)

omit [DecidableEq ι] [DecidableEq κ] in
theorem trace_kraus (K : μ → Matrix κ ι ℂ) (Y : Matrix ι ι ℂ) :
    (∑ m, K m * Y * (K m)ᴴ).trace = ((∑ m, (K m)ᴴ * K m) * Y).trace := by
  rw [trace_sum, Matrix.sum_mul, trace_sum]
  exact Finset.sum_congr rfl fun m _ => by rw [trace_mul_cycle]

omit [DecidableEq κ] in
theorem subnormalised_kraus {K : μ → Matrix κ ι ℂ} (hG : (1 - ∑ m, (K m)ᴴ * K m).PosSemidef)
    {ρ : Matrix ι ι ℂ} (hρ : Subnormalised ρ) : Subnormalised (∑ m, K m * ρ * (K m)ᴴ) :=
  ⟨posSemidef_kraus K hρ.1, by rw [trace_kraus]; exact (re_trace_mul_le hG hρ.1).trans hρ.2⟩

omit [DecidableEq ι] [DecidableEq κ] in
theorem trace_mul_kraus (Q : Matrix κ κ ℂ) (K : μ → Matrix κ ι ℂ) (D : Matrix ι ι ℂ) :
    (Q * ∑ m, K m * D * (K m)ᴴ).trace = ((∑ m, (K m)ᴴ * Q * K m) * D).trace := by
  rw [Matrix.mul_sum, Matrix.sum_mul, trace_sum, trace_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [show Q * (K m * D * (K m)ᴴ) = (Q * K m * D) * (K m)ᴴ by simp only [Matrix.mul_assoc],
    trace_mul_comm]
  simp only [Matrix.mul_assoc]

omit [Fintype ι] in
theorem kraus_adjoint_bounds {K : μ → Matrix κ ι ℂ} (hG : (1 - ∑ m, (K m)ᴴ * K m).PosSemidef)
    {Q : Matrix κ κ ℂ} (hQ : Q.PosSemidef) (hQ1 : (1 - Q).PosSemidef) :
    (∑ m, (K m)ᴴ * Q * K m).PosSemidef ∧ (1 - ∑ m, (K m)ᴴ * Q * K m).PosSemidef := by
  refine ⟨posSemidef_sum _ fun m _ => hQ.conjTranspose_mul_mul_same (K m), ?_⟩
  have e : 1 - ∑ m, (K m)ᴴ * Q * K m =
      (1 - ∑ m, (K m)ᴴ * K m) + ∑ m, (K m)ᴴ * (1 - Q) * K m := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Finset.sum_sub_distrib]
    abel
  rw [e]
  exact hG.add (posSemidef_sum _ fun m _ => hQ1.conjTranspose_mul_mul_same (K m))

theorem neg_re_trace_mul_le_sum_max {D Q : Matrix ι ι ℂ} (hD : D.IsHermitian)
    (hQ : Q.PosSemidef) (hQ1 : (1 - Q).PosSemidef) :
    -(Q * D).trace.re ≤ ∑ k, max (-hD.eigenvalues k) 0 := by
  have hP : (hD.cfc (fun x => max x 0)).PosSemidef := posSemidef_cfc hD fun _ => le_max_right _ _
  have hN : (hD.cfc (fun x => max (-x) 0)).PosSemidef :=
    posSemidef_cfc hD fun _ => le_max_right _ _
  have e : D = hD.cfc (fun x => max x 0) - hD.cfc (fun x => max (-x) 0) := by
    rw [← cfc_sub]
    exact (cfc_id_eq hD).symm.trans (cfc_congr_eigenvalues hD fun k => (max_sub_max_eq _).symm)
  have h1 := re_trace_mul_nonneg hQ hP
  have h2 := re_trace_mul_le hQ1 hN
  have hs := sum_eigenvalues_eq_re_trace hD (fun x => max (-x) 0)
  rw [hs]
  conv_lhs => rw [e]
  rw [Matrix.mul_sub, trace_sub, Complex.sub_re]
  linarith

theorem traceDistance_kraus_le {K : μ → Matrix κ ι ℂ}
    (hG : (1 - ∑ m, (K m)ᴴ * K m).PosSemidef) {ρ σ : Matrix ι ι ℂ} (hρ : Subnormalised ρ)
    (hσ : Subnormalised σ) :
    traceDistance (∑ m, K m * ρ * (K m)ᴴ) (∑ m, K m * σ * (K m)ᴴ) ≤ traceDistance ρ σ := by
  have hD : (ρ - σ).IsHermitian := hρ.1.1.sub hσ.1.1
  have hD' : (∑ m, K m * ρ * (K m)ᴴ - ∑ m, K m * σ * (K m)ᴴ).IsHermitian :=
    (posSemidef_kraus K hρ.1).1.sub (posSemidef_kraus K hσ.1).1
  have e : ∑ m, K m * ρ * (K m)ᴴ - ∑ m, K m * σ * (K m)ᴴ = ∑ m, K m * (ρ - σ) * (K m)ᴴ := by
    rw [← Finset.sum_sub_distrib]
    simp only [Matrix.mul_sub, Matrix.sub_mul]
  rw [traceDistance_eq_max hD', traceDistance_eq_max hD]
  refine max_le_max ?_ ?_
  · have hQ : (hD'.cfc heaviside).PosSemidef := posSemidef_cfc_heaviside hD' id
    have hQ1 : (1 - hD'.cfc heaviside).PosSemidef := posSemidef_one_sub_cfc_heaviside' hD' id
    rw [sum_max_eq_re_trace hD']
    generalize hD'.cfc heaviside = Q at hQ hQ1 ⊢
    rw [e, trace_mul_kraus]
    obtain ⟨h1, h2⟩ := kraus_adjoint_bounds hG hQ hQ1
    exact re_trace_mul_le_sum_max hD h1 h2
  · have hQ : (hD'.cfc (fun x => heaviside (-x))).PosSemidef :=
      posSemidef_cfc_heaviside hD' (fun x => -x)
    have hQ1 : (1 - hD'.cfc (fun x => heaviside (-x))).PosSemidef :=
      posSemidef_one_sub_cfc_heaviside' hD' (fun x => -x)
    rw [sum_max_neg_eq_re_trace hD']
    generalize hD'.cfc (fun x => heaviside (-x)) = Q at hQ hQ1 ⊢
    rw [e, trace_mul_kraus]
    obtain ⟨h1, h2⟩ := kraus_adjoint_bounds hG hQ hQ1
    exact neg_re_trace_mul_le_sum_max hD h1 h2

theorem sqrt_mul_add_sqrt_mul_le {x₁ x₂ y₁ y₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hy₁ : 0 ≤ y₁)
    (hy₂ : 0 ≤ y₂) :
    Real.sqrt x₁ * Real.sqrt y₁ + Real.sqrt x₂ * Real.sqrt y₂ ≤
      Real.sqrt ((x₁ + x₂) * (y₁ + y₂)) := by
  refine le_sqrt_of_sq_le_of_nonneg (add_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) ?_
  have h1 := Real.sq_sqrt hx₁
  have h2 := Real.sq_sqrt hx₂
  have h3 := Real.sq_sqrt hy₁
  have h4 := Real.sq_sqrt hy₂
  generalize Real.sqrt x₁ = a₁ at *
  generalize Real.sqrt x₂ = a₂ at *
  generalize Real.sqrt y₁ = b₁ at *
  generalize Real.sqrt y₂ = b₂ at *
  subst h1 h2 h3 h4
  nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁)]

theorem fidelity_le_kraus {K : μ → Matrix κ ι ℂ} (hG : (1 - ∑ m, (K m)ᴴ * K m).PosSemidef)
    {ρ σ : Matrix ι ι ℂ} (hρ : Subnormalised ρ) (hσ : Subnormalised σ) :
    fidelity ρ σ ≤ fidelity (∑ m, K m * ρ * (K m)ᴴ) (∑ m, K m * σ * (K m)ᴴ) := by
  obtain ⟨A, B, hA, hB, htr⟩ := exists_trace_eq_traceNorm hρ.1 hσ.1
  have hA' := stack_mul_conjTranspose K A A
  have hB' := stack_mul_conjTranspose K B B
  rw [hA] at hA'
  rw [hB] at hB'
  have h1 := norm_trace_le_traceNorm_sqrt (posSemidef_kraus K hρ.1) (posSemidef_kraus K hσ.1)
    hA' hB'
  have htr' : ((Matrix.of fun a (p : μ × (ι ⊕ ι)) => (K p.1 * A) a p.2)ᴴ *
      Matrix.of fun a (p : μ × (ι ⊕ ι)) => (K p.1 * B) a p.2).trace =
        (Aᴴ * (∑ m, (K m)ᴴ * K m) * B).trace := by
    rw [trace_mul_comm, stack_mul_conjTranspose, trace_kraus,
      show (∑ m, (K m)ᴴ * K m) * (B * Aᴴ) = ((∑ m, (K m)ᴴ * K m) * B) * Aᴴ from
        (Matrix.mul_assoc _ _ _).symm, trace_mul_comm, ← Matrix.mul_assoc]
  rw [htr'] at h1
  rw [fidelity_eq hρ.1 hσ.1, fidelity_eq (posSemidef_kraus K hρ.1) (posSemidef_kraus K hσ.1),
    trace_kraus, trace_kraus]
  have hg := cfc_sqrt_mul_self hG
  have hgh := conjTranspose_cfc hG.1 Real.sqrt
  generalize hG.1.cfc Real.sqrt = g at hg hgh
  generalize ∑ m, (K m)ᴴ * K m = G at hG hg hgh h1 ⊢
  have hsplit : (Aᴴ * B).trace = (Aᴴ * G * B).trace + ((g * A)ᴴ * (g * B)).trace := by
    rw [← trace_add, conjTranspose_mul, hgh,
      show Aᴴ * g * (g * B) = Aᴴ * (g * g) * B by simp only [Matrix.mul_assoc], hg,
      ← Matrix.add_mul, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
  have h2 := norm_trace_mul_le (g * A)ᴴ (g * B)
  rw [frobeniusNorm_conjTranspose] at h2
  have hfA : frobeniusNorm (g * A) = Real.sqrt (ρ.trace.re - (G * ρ).trace.re) := by
    rw [← Real.sqrt_sq (frobeniusNorm_nonneg _), frobeniusNorm_sq_eq_re_trace', conjTranspose_mul,
      hgh, show g * A * (Aᴴ * g) = g * (A * Aᴴ) * g by simp only [Matrix.mul_assoc], hA,
      trace_mul_cycle, hg, re_trace_one_sub_mul]
  have hfB : frobeniusNorm (g * B) = Real.sqrt (σ.trace.re - (G * σ).trace.re) := by
    rw [← Real.sqrt_sq (frobeniusNorm_nonneg _), frobeniusNorm_sq_eq_re_trace', conjTranspose_mul,
      hgh, show g * B * (Bᴴ * g) = g * (B * Bᴴ) * g by simp only [Matrix.mul_assoc], hB,
      trace_mul_cycle, hg, re_trace_one_sub_mul]
  rw [hfA, hfB] at h2
  have hT : traceNorm (hρ.1.1.cfc Real.sqrt * hσ.1.1.cfc Real.sqrt) ≤
      traceNorm ((posSemidef_kraus K hρ.1).1.cfc Real.sqrt *
        (posSemidef_kraus K hσ.1).1.cfc Real.sqrt) +
        Real.sqrt (ρ.trace.re - (G * ρ).trace.re) * Real.sqrt (σ.trace.re - (G * σ).trace.re) := by
    have e := congrArg Complex.re htr
    rw [Complex.ofReal_re, hsplit, Complex.add_re] at e
    rw [← e]
    exact add_le_add ((Complex.re_le_norm _).trans h1) ((Complex.re_le_norm _).trans h2)
  have hr1 := re_trace_mul_le hG hρ.1
  have hs1 := re_trace_mul_le hG hσ.1
  have hCS := sqrt_mul_add_sqrt_mul_le (sub_nonneg.mpr hr1) (sub_nonneg.mpr hρ.2)
    (sub_nonneg.mpr hs1) (sub_nonneg.mpr hσ.2)
  rw [show ρ.trace.re - (G * ρ).trace.re + (1 - ρ.trace.re) = 1 - (G * ρ).trace.re by ring,
    show σ.trace.re - (G * σ).trace.re + (1 - σ.trace.re) = 1 - (G * σ).trace.re by ring,
    ← Real.sqrt_mul (sub_nonneg.mpr hρ.2)] at hCS
  linarith

theorem kraus_monotonicity : KrausMonotonicity := by
  intro ι κ μ _ _ _ _ _ K hG ρ σ hρ hσ
  have hF := fidelity_le_kraus hG hρ hσ
  refine ⟨traceDistance_kraus_le hG hρ hσ, hF, ?_⟩
  rw [purifiedDistance, purifiedDistance]
  exact Real.sqrt_le_sqrt (by nlinarith [fidelity_nonneg ρ σ])

end B0098
