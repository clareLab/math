module

public import B0189.Petz.SpectralCut
public import B0189.Petz.SpectralResolution

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix Filter Topology
open scoped ComplexOrder

open Module

variable {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}

theorem sum_finrank_spectralSubspace (hA : A.IsHermitian) (K : ℕ) (h q : ℝ) :
    ∑ t : Fin K, finrank ℂ (spectralSubspace hA q (((t : ℕ) + 1 : ℝ) * h)) =
      ∑ i, (Finset.univ.filter fun t : Fin K =>
        ((t : ℕ) + 1 : ℝ) * h ≤ hA.eigenvalues i ^ q).card := by
  rw [← sum_card_filter_comm (fun (t : Fin K) i =>
    ((t : ℕ) + 1 : ℝ) * h ≤ hA.eigenvalues i ^ q)]
  exact Finset.sum_congr rfl fun t _ => finrank_eigenSpan _ _

theorem sum_finrank_spectralSubspace_le (hA : A.PosSemidef) (K : ℕ) {h : ℝ} (hh : 0 < h)
    (q : ℝ) :
    (↑(∑ t : Fin K, finrank ℂ (spectralSubspace hA.1 q (((t : ℕ) + 1 : ℝ) * h))) : ℝ) ≤
      (cfc (fun x : ℝ => x ^ q) A).trace.re / h := by
  rw [sum_finrank_spectralSubspace, Nat.cast_sum, trace_cfc_eq_sum hA.1, Complex.re_sum,
    Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Complex.ofReal_re]
  exact card_filter_threshold_le K hh (Real.rpow_nonneg (hA.eigenvalues_nonneg i) _)

theorem le_sum_finrank_spectralSubspace (hA : A.PosSemidef) (K : ℕ) {h : ℝ} (hh : 0 < h)
    {q : ℝ} (hK : (cfc (fun x : ℝ => x ^ q) A).trace.re ≤ K * h) :
    (cfc (fun x : ℝ => x ^ q) A).trace.re / h - d ≤
      (↑(∑ t : Fin K, finrank ℂ (spectralSubspace hA.1 q (((t : ℕ) + 1 : ℝ) * h))) : ℝ) := by
  rw [sum_finrank_spectralSubspace, Nat.cast_sum]
  simp only [trace_cfc_eq_sum hA.1, Complex.re_sum, Complex.ofReal_re] at hK ⊢
  calc _ = ∑ i, (hA.1.eigenvalues i ^ q / h - 1) := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_div]
          simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => le_card_filter_threshold K hh
      (Real.rpow_nonneg (hA.eigenvalues_nonneg i) _)
      ((Finset.single_le_sum (f := fun i => hA.1.eigenvalues i ^ q)
        (fun j _ => Real.rpow_nonneg (hA.eigenvalues_nonneg j) _) (Finset.mem_univ i)).trans hK)

end B0189

end
