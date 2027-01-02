module

public import B0189.Petz.LimitRadius
public import Mathlib.Analysis.MeanInequalitiesPow

@[expose] public section

noncomputable section

namespace B0189

open Statements Module Matrix Filter Topology
open scoped InnerProductSpace ComplexOrder

theorem powerMean_mono {ι : Type} [Fintype ι] (w x : ι → ℝ) (hw : ∀ k, 0 ≤ w k)
    (hsum : ∑ k, w k = 1) (hx : ∀ k, 0 ≤ x k) {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    (∑ k, w k * x k ^ p) ^ p⁻¹ ≤ (∑ k, w k * x k ^ q) ^ q⁻¹ := by
  have hq : 0 < q := hp.trans_le hpq
  have hr : 1 ≤ q / p := (one_le_div hp).2 hpq
  have h1 := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ w (fun k => x k ^ p)
    (fun k _ => hw k) hsum (fun k _ => Real.rpow_nonneg (hx k) _) hr
  have h2 : ∀ k, (x k ^ p) ^ (q / p) = x k ^ q := fun k => by
    rw [← Real.rpow_mul (hx k)]
    congr 1
    field_simp
  simp only [h2] at h1
  have hS0 : 0 ≤ ∑ k, w k * x k ^ p :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (Real.rpow_nonneg (hx k) _)
  calc (∑ k, w k * x k ^ p) ^ p⁻¹ = ((∑ k, w k * x k ^ p) ^ (q / p)) ^ q⁻¹ := by
        rw [← Real.rpow_mul hS0]
        congr 1
        field_simp
    _ ≤ (∑ k, w k * x k ^ q) ^ q⁻¹ :=
        Real.rpow_le_rpow (Real.rpow_nonneg hS0 _) h1 (inv_nonneg.2 hq.le)

theorem expPetzRenyiDivergence_mono {d : ℕ} {T S : Matrix (Fin d) (Fin d) ℂ}
    (hT : T.PosSemidef) (htr : T.trace = 1) (hS : S.PosDef) {a b : ℝ} (ha : 1 < a)
    (hab : a ≤ b) : expPetzRenyiDivergence a T S ≤ expPetzRenyiDivergence b T S := by
  rw [expPetzRenyiDivergence_eq hT hS ha, expPetzRenyiDivergence_eq hT hS (ha.trans_le hab)]
  refine powerMean_mono _ _ (fun k => mul_nonneg (hT.eigenvalues_nonneg _) (sq_nonneg _)) ?_
    (fun k => div_nonneg (hT.eigenvalues_nonneg _) (hS.eigenvalues_pos _).le) (by linarith)
    (by linarith)
  calc ∑ k : Fin d × Fin d, hT.1.eigenvalues k.1 *
        ‖⟪hS.1.eigenvectorBasis k.2, hT.1.eigenvectorBasis k.1⟫_ℂ‖ ^ 2 =
        ∑ i, ∑ j, hT.1.eigenvalues i *
          ‖⟪hS.1.eigenvectorBasis j, hT.1.eigenvectorBasis i⟫_ℂ‖ ^ 2 :=
        Fintype.sum_prod_type _
    _ = ∑ i, hT.1.eigenvalues i := Finset.sum_congr rfl fun i _ => by
        rw [← Finset.mul_sum, sum_norm_inner_sq hT.1 hS.1, mul_one]
    _ = 1 := sum_eigenvalues_eq_one hT.1 htr

def radiusValues (a : ℝ) (G : Graph) : Set ℝ :=
  {b | 0 ≤ b ∧ ∃ (d : ℕ) (S : Matrix (Fin d) (Fin d) ℂ)
    (T : Fin G.n → Matrix (Fin d) (Fin d) ℂ), S.PosDef ∧ S.trace = 1 ∧
    (∀ v, (T v).PosSemidef ∧ (T v).trace = 1) ∧ (∀ v w, ¬ G.rel v w → T v * T w = 0) ∧
    ∀ v, expPetzRenyiDivergence a (T v) S ≤ b}

theorem petzRenyiRadius_eq (a : ℝ) (G : Graph) :
    petzRenyiRadius a G = sInf (radiusValues a G) := rfl

theorem radiusValues_nonempty (a : ℝ) (G : Graph) : (radiusValues a G).Nonempty := by
  rcases Nat.eq_zero_or_pos G.n with hG | hG
  · exact ⟨0, le_rfl, 1, 1, fun v => absurd v.2 (by omega), Matrix.PosDef.one, by simp,
      fun v => absurd v.2 (by omega), fun v => absurd v.2 (by omega),
      fun v => absurd v.2 (by omega)⟩
  obtain ⟨c, hc⟩ := projectiveValues_nonempty G.refl
  obtain ⟨-, d, S, T, hS, hStr, hT, hTo, -⟩ := mem_limitRadiusValues_of_mem_projectiveValues hG hc
  exact ⟨∑ v, |expPetzRenyiDivergence a (T v) S|,
    Finset.sum_nonneg fun _ _ => abs_nonneg _, d, S, T, hS, hStr, hT, hTo, fun v =>
      (le_abs_self _).trans (Finset.single_le_sum (f := fun v => |expPetzRenyiDivergence a (T v) S|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ v))⟩

theorem petzRenyiRadius_mono {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) (G : Graph) :
    petzRenyiRadius a G ≤ petzRenyiRadius b G := by
  rw [petzRenyiRadius_eq, petzRenyiRadius_eq]
  refine csInf_le_csInf ⟨0, fun _ h => h.1⟩ (radiusValues_nonempty b G) ?_
  rintro c ⟨hc, d, S, T, hS, hStr, hT, hTo, hD⟩
  exact ⟨hc, d, S, T, hS, hStr, hT, hTo, fun v =>
    (expPetzRenyiDivergence_mono (hT v).1 (hT v).2 hS ha hab).trans (hD v)⟩

end B0189

end
