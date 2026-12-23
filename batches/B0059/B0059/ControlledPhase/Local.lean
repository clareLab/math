module

public import B0059.ControlledPhase.Robust
public import B0059.ControlledPhase.Separable
public import B0059.ControlledPhase.Protocol

@[expose] public section

namespace B0059

open Matrix Statements
open scoped Kronecker

noncomputable section

def robustWitness (N : Op (Fin 4 × Target)) : ℂ := witness N + (1 / 65536 : ℂ) * traceFun N

theorem robustWitness_isSumLinear : IsSumLinear robustWitness :=
  witness_isSumLinear.add (traceFun_isSumLinear.const_mul (1 / 65536))

theorem robustWitness_ad (K : Matrix (Fin 4) (Fin 4) ℂ) (L : Matrix Target Target ℂ) :
    robustWitness (fun X => (K ⊗ₖ L) * X * (K ⊗ₖ L)ᴴ) =
      ((phaseOverlap K L - (1 - 1 / 65536) * productTrace K L : ℝ) : ℂ) := by
  rw [robustWitness, witness_ad, productTrace_ad]
  push_cast
  ring

theorem robustWitness_controlledPhase :
    robustWitness (fun X => controlledPhase * X * controlledPhaseᴴ) =
      ((7 + 1 / 65536 : ℝ) : ℂ) := by
  rw [robustWitness, witness_controlledPhase, traceFun_controlledPhase]
  push_cast
  ring

theorem sum_abs_robustWitness_ad_le_finset {r s : ℕ} (K : ℕ → Fin r → Matrix (Fin 4) (Fin 4) ℂ)
    (L : ℕ → Fin s → Matrix Target Target ℂ)
    (hK : ∀ (F : Finset ℕ) (j : Fin 4), ∑ i ∈ F, ∑ l, (((K i l)ᴴ * K i l) j j).re ≤ 1)
    (hL : ∀ (F : Finset ℕ) (w : Target), ∑ i ∈ F, ∑ m, (((L i m)ᴴ * L i m) w w).re ≤ 1)
    (F : Finset (ℕ × ℕ)) :
    ∑ p ∈ F, ∑ l, ∑ m,
      |phaseOverlap (K p.1 l) (L p.2 m) - (1 - 1 / 65536) * productTrace (K p.1 l) (L p.2 m)|
        ≤ 1 := by
  set A := F.image Prod.fst
  set B := F.image Prod.snd
  have hKd : ∀ j, ∑ q ∈ A ×ˢ (Finset.univ : Finset (Fin r)),
      (((K q.1 q.2)ᴴ * K q.1 q.2) j j).re ≤ 1 := by
    intro j
    rw [Finset.sum_product]
    exact hK A j
  have hLd : ∀ w, ∑ q ∈ B ×ˢ (Finset.univ : Finset (Fin s)),
      (((L q.1 q.2)ᴴ * L q.1 q.2) w w).re ≤ 1 := by
    intro w
    rw [Finset.sum_product]
    exact hL B w
  have hrob := sum_abs_robustWitness_ad_le (A ×ˢ (Finset.univ : Finset (Fin r)))
    (B ×ˢ (Finset.univ : Finset (Fin s)))
    (fun q : ℕ × Fin r => K q.1 q.2) (fun q : ℕ × Fin s => L q.1 q.2) hKd hLd
  have hsub : F ⊆ A ×ˢ B := fun p hp =>
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  calc ∑ p ∈ F, ∑ l, ∑ m,
        |phaseOverlap (K p.1 l) (L p.2 m) - (1 - 1 / 65536) * productTrace (K p.1 l) (L p.2 m)|
      ≤ ∑ p ∈ A ×ˢ B, ∑ l, ∑ m,
          |phaseOverlap (K p.1 l) (L p.2 m) - (1 - 1 / 65536) * productTrace (K p.1 l) (L p.2 m)| :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    _ = ∑ i ∈ A, ∑ j ∈ B, ∑ l, ∑ m,
          |phaseOverlap (K i l) (L j m) - (1 - 1 / 65536) * productTrace (K i l) (L j m)| :=
        Finset.sum_product _ _ _
    _ = ∑ i ∈ A, ∑ l, ∑ j ∈ B, ∑ m,
          |phaseOverlap (K i l) (L j m) - (1 - 1 / 65536) * productTrace (K i l) (L j m)| :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ q ∈ A ×ˢ (Finset.univ : Finset (Fin r)), ∑ q' ∈ B ×ˢ (Finset.univ : Finset (Fin s)),
          |phaseOverlap (K q.1 q.2) (L q'.1 q'.2) -
            (1 - 1 / 65536) * productTrace (K q.1 q.2) (L q'.1 q'.2)| := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
        exact Eq.symm (Finset.sum_product _ _ _)
    _ ≤ 1 := hrob

theorem witness_loStar {G : Op (Fin 4 × Target)} (hG : IsLOStar G) : ‖robustWitness G‖ ≤ 1 := by
  obtain ⟨r, s, K, L, a, hK, hL, ha, hGX⟩ := hG
  have h2 : ∀ p : ℕ × ℕ, robustWitness (fun X => (a p.1 p.2 : ℂ) •
      ∑ l, ∑ m, (K p.1 l ⊗ₖ L p.2 m) * X * (K p.1 l ⊗ₖ L p.2 m)ᴴ) =
        (a p.1 p.2 : ℂ) * ((∑ l, ∑ m,
          (phaseOverlap (K p.1 l) (L p.2 m) -
            (1 - 1 / 65536) * productTrace (K p.1 l) (L p.2 m)) : ℝ) : ℂ) := by
    intro p
    rw [robustWitness_isSumLinear.map_ad_sum (a p.1 p.2 : ℂ) (fun l m => K p.1 l ⊗ₖ L p.2 m),
      Complex.ofReal_sum]
    refine congrArg (fun t => (a p.1 p.2 : ℂ) * t) (Finset.sum_congr rfl fun l _ => ?_)
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun m _ => robustWitness_ad (K p.1 l) (L p.2 m)
  have h1 := robustWitness_isSumLinear.map_hasSum hGX
  simp only [h2] at h1
  refine norm_le_one_of_majorant (g := fun p : ℕ × ℕ => ∑ l, ∑ m,
      |phaseOverlap (K p.1 l) (L p.2 m) - (1 - 1 / 65536) * productTrace (K p.1 l) (L p.2 m)|)
    (fun p => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (fun F => sum_abs_robustWitness_ad_le_finset K L (fun F j => instr_diag_le hK F j)
      (fun F w => instr_diag_le hL F w) F) (fun p => ?_) h1
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |a p.1 p.2| * |∑ l, ∑ m,
        (phaseOverlap (K p.1 l) (L p.2 m) - (1 - 1 / 65536) * productTrace (K p.1 l) (L p.2 m))|
      ≤ 1 * ∑ l, ∑ m,
          |phaseOverlap (K p.1 l) (L p.2 m) - (1 - 1 / 65536) * productTrace (K p.1 l) (L p.2 m)| :=
        mul_le_mul (ha _ _) ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun l _ => Finset.abs_sum_le_sum_abs _ _)) (abs_nonneg _)
          zero_le_one
    _ = _ := one_mul _

theorem phase_lower_loStar (m : ℕ) (c : Fin m → ℝ) (G : Fin m → Op (Fin 4 × Target))
    (hG : ∀ t, IsLOStar (G t))
    (hdec : ∀ X, controlledPhase * X * controlledPhaseᴴ = ∑ t, (c t : ℂ) • G t X) :
    7 + 1 / 65536 ≤ ∑ t, |c t| :=
  cost_ge robustWitness_isSumLinear IsLOStar (fun _ h => witness_loStar h)
    robustWitness_controlledPhase c G hG hdec

theorem controlled_phase_costs : ControlledPhaseCosts :=
  ⟨fun _ hG => IsLOCCChannel.isSEPStar hG, phase_upper, phase_lower_sepStar, phase_lower_loStar⟩

end

end B0059
