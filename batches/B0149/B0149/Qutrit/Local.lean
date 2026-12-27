module

public import B0149.Controlled.Separable
public import B0149.Qutrit.Robust

@[expose] public section

namespace B0149

open Matrix B0059 B0059.Statements Statements
open scoped Kronecker

noncomputable section

def robustWitness (N : Op (Fin 3 × Fin 3)) : ℂ :=
  ((1 / robustBound : ℝ) : ℂ) *
    (separableWitness qutritTargets N + (1 / 524288 : ℂ) * traceFunctional N)

theorem robustBound_pos : 0 < robustBound := by
  rw [robustBound]
  norm_num

theorem isSumLinear_robustWitness : IsSumLinear robustWitness :=
  ((isSumLinear_separableWitness qutritTargets).add
    (isSumLinear_traceFunctional.const_mul (1 / 524288 : ℂ))).const_mul
      ((1 / robustBound : ℝ) : ℂ)

theorem robustWitness_ad (K L : Matrix (Fin 3) (Fin 3) ℂ) :
    robustWitness (fun X => (K ⊗ₖ L) * X * (K ⊗ₖ L)ᴴ) =
      (((overlapValue qutritTargets K L - (1 - 1 / 524288) * productTrace K L) /
        robustBound : ℝ) : ℂ) := by
  rw [robustWitness, separableWitness_ad_kronecker, traceFunctional_ad_kronecker]
  push_cast
  ring

theorem robustWitness_controlledUnitary :
    robustWitness (fun X => controlledUnitary qutritTargets * X *
      (controlledUnitary qutritTargets)ᴴ) = (((5 + 1 / 524288) / robustBound : ℝ) : ℂ) := by
  have h1 := separableWitness_controlledUnitary (V := qutritTargets) qutritTargets_unitary
  have h2 : traceFunctional (fun X => controlledUnitary qutritTargets * X *
      (controlledUnitary qutritTargets)ᴴ) = 1 := by
    rw [traceFunctional_ad, frobeniusNormSq_controlledUnitary qutritTargets_unitary,
      Fintype.card_prod, Fintype.card_fin]
    norm_num
  rw [robustWitness, h1, h2, Fintype.card_fin]
  push_cast
  ring

theorem sum_abs_robust_le_finset {r s : ℕ} (K : ℕ → Fin r → Matrix (Fin 3) (Fin 3) ℂ)
    (L : ℕ → Fin s → Matrix (Fin 3) (Fin 3) ℂ)
    (hK : ∀ (F : Finset ℕ) (j : Fin 3), ∑ i ∈ F, ∑ l, (((K i l)ᴴ * K i l) j j).re ≤ 1)
    (hL : ∀ (F : Finset ℕ) (v : Fin 3 → ℂ), ∑ i ∈ F, ∑ m, sqNorm (L i m *ᵥ v) ≤ sqNorm v)
    (F : Finset (ℕ × ℕ)) :
    ∑ p ∈ F, ∑ l, ∑ m, |overlapValue qutritTargets (K p.1 l) (L p.2 m) -
      (1 - 1 / 524288) * productTrace (K p.1 l) (L p.2 m)| ≤ robustBound := by
  set A := F.image Prod.fst
  set B := F.image Prod.snd
  have hKd : ∀ j, ∑ q ∈ A ×ˢ (Finset.univ : Finset (Fin r)),
      (((K q.1 q.2)ᴴ * K q.1 q.2) j j).re ≤ 1 := by
    intro j
    rw [Finset.sum_product]
    exact hK A j
  have hLd : ∀ v, ∑ q ∈ B ×ˢ (Finset.univ : Finset (Fin s)), sqNorm (L q.1 q.2 *ᵥ v) ≤
      sqNorm v := by
    intro v
    rw [Finset.sum_product]
    exact hL B v
  have hrob := sum_abs_robust_le (A ×ˢ (Finset.univ : Finset (Fin r)))
    (B ×ˢ (Finset.univ : Finset (Fin s))) (fun q : ℕ × Fin r => K q.1 q.2)
    (fun q : ℕ × Fin s => L q.1 q.2) hKd hLd
  have hsub : F ⊆ A ×ˢ B := fun p hp =>
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  calc ∑ p ∈ F, ∑ l, ∑ m, |overlapValue qutritTargets (K p.1 l) (L p.2 m) -
        (1 - 1 / 524288) * productTrace (K p.1 l) (L p.2 m)|
      ≤ ∑ p ∈ A ×ˢ B, ∑ l, ∑ m, |overlapValue qutritTargets (K p.1 l) (L p.2 m) -
          (1 - 1 / 524288) * productTrace (K p.1 l) (L p.2 m)| :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    _ = ∑ i ∈ A, ∑ j ∈ B, ∑ l, ∑ m, |overlapValue qutritTargets (K i l) (L j m) -
          (1 - 1 / 524288) * productTrace (K i l) (L j m)| :=
        Finset.sum_product _ _ _
    _ = ∑ i ∈ A, ∑ l, ∑ j ∈ B, ∑ m, |overlapValue qutritTargets (K i l) (L j m) -
          (1 - 1 / 524288) * productTrace (K i l) (L j m)| :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ q ∈ A ×ˢ (Finset.univ : Finset (Fin r)), ∑ q' ∈ B ×ˢ (Finset.univ : Finset (Fin s)),
          |overlapValue qutritTargets (K q.1 q.2) (L q'.1 q'.2) -
            (1 - 1 / 524288) * productTrace (K q.1 q.2) (L q'.1 q'.2)| := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
        exact Eq.symm (Finset.sum_product _ _ _)
    _ ≤ robustBound := hrob

theorem robustWitness_loStar {G : Op (Fin 3 × Fin 3)} (hG : IsLOStar G) :
    ‖robustWitness G‖ ≤ 1 := by
  obtain ⟨r, s, K, L, a, hK, hL, ha, hGX⟩ := hG
  have h2 : ∀ p : ℕ × ℕ, robustWitness (fun X => (a p.1 p.2 : ℂ) •
      ∑ l, ∑ m, (K p.1 l ⊗ₖ L p.2 m) * X * (K p.1 l ⊗ₖ L p.2 m)ᴴ) =
        (a p.1 p.2 : ℂ) * ((∑ l, ∑ m,
          ((overlapValue qutritTargets (K p.1 l) (L p.2 m) -
            (1 - 1 / 524288) * productTrace (K p.1 l) (L p.2 m)) / robustBound) : ℝ) : ℂ) := by
    intro p
    rw [isSumLinear_robustWitness.map_ad_sum (a p.1 p.2 : ℂ) (fun l m => K p.1 l ⊗ₖ L p.2 m),
      Complex.ofReal_sum]
    refine congrArg (fun t => (a p.1 p.2 : ℂ) * t) (Finset.sum_congr rfl fun l _ => ?_)
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun m _ => robustWitness_ad (K p.1 l) (L p.2 m)
  have h1 := isSumLinear_robustWitness.map_hasSum hGX
  simp only [h2] at h1
  refine norm_le_one_of_majorant (g := fun p : ℕ × ℕ => ∑ l, ∑ m,
      |overlapValue qutritTargets (K p.1 l) (L p.2 m) -
        (1 - 1 / 524288) * productTrace (K p.1 l) (L p.2 m)| / robustBound)
    (fun p => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      div_nonneg (abs_nonneg _) robustBound_pos.le) (fun F => ?_) (fun p => ?_) h1
  · have h := sum_abs_robust_le_finset K L (fun F j => instr_diag_le hK F j)
      (fun F v => instr_finset_le hL v F) F
    simp only [← Finset.sum_div]
    rw [div_le_one robustBound_pos]
    exact h
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs]
    have habs : |∑ l, ∑ m, ((overlapValue qutritTargets (K p.1 l) (L p.2 m) -
        (1 - 1 / 524288) * productTrace (K p.1 l) (L p.2 m)) / robustBound)| ≤
        ∑ l, ∑ m, |overlapValue qutritTargets (K p.1 l) (L p.2 m) -
          (1 - 1 / 524288) * productTrace (K p.1 l) (L p.2 m)| / robustBound :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun m _ => by
          rw [abs_div, abs_of_pos robustBound_pos])))
    calc |a p.1 p.2| * |∑ l, ∑ m, ((overlapValue qutritTargets (K p.1 l) (L p.2 m) -
          (1 - 1 / 524288) * productTrace (K p.1 l) (L p.2 m)) / robustBound)|
        ≤ 1 * ∑ l, ∑ m, |overlapValue qutritTargets (K p.1 l) (L p.2 m) -
          (1 - 1 / 524288) * productTrace (K p.1 l) (L p.2 m)| / robustBound :=
          mul_le_mul (ha _ _) habs (abs_nonneg _) zero_le_one
      _ = _ := one_mul _

theorem qutrit_lower_loStar (m : ℕ) (c : Fin m → ℝ) (G : Fin m → Op (Fin 3 × Fin 3))
    (hG : ∀ t, IsLOStar (G t))
    (hdec : ∀ X, controlledUnitary qutritTargets * X * (controlledUnitary qutritTargets)ᴴ =
      ∑ t, (c t : ℂ) • G t X) :
    5 + 67971 / 1924146069017 ≤ ∑ t, |c t| := by
  have h := cost_ge isSumLinear_robustWitness IsLOStar (fun _ h => robustWitness_loStar h)
    robustWitness_controlledUnitary c G hG hdec
  have hv : (5 : ℝ) + 67971 / 1924146069017 ≤ (5 + 1 / 524288) / robustBound := by
    rw [robustBound]
    norm_num
  linarith

end

end B0149
