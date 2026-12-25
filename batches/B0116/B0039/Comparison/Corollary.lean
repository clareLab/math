module

public import B0039.Comparison.PairComparison
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace B0039

open Real

noncomputable section

section Laws

variable {V : Type*} [Fintype V] [DecidableEq V]

def symm2 (w : V × V → ℝ) : V × V → ℝ := fun p => (w p + w p.swap) / 2

def diagLaw (ρ : V → ℝ) : V × V → ℝ := fun p => if p.1 = p.2 then ρ p.1 else 0

def halfMix (w₁ w₂ : V × V → ℝ) : V × V → ℝ := fun p => (w₁ p + w₂ p) / 2

omit [DecidableEq V] [Fintype V] in
theorem symm2_nonneg {w : V × V → ℝ} (hw : ∀ p, 0 ≤ w p) (p : V × V) : 0 ≤ symm2 w p := by
  have := hw p
  have := hw p.swap
  unfold symm2
  positivity

omit [Fintype V] in
theorem diagLaw_nonneg {ρ : V → ℝ} (hρ : ∀ x, 0 ≤ ρ x) (p : V × V) : 0 ≤ diagLaw ρ p := by
  unfold diagLaw
  split_ifs
  · exact hρ _
  · exact le_rfl

omit [DecidableEq V] [Fintype V] in
theorem halfMix_nonneg {w₁ w₂ : V × V → ℝ} (h1 : ∀ p, 0 ≤ w₁ p) (h2 : ∀ p, 0 ≤ w₂ p)
    (p : V × V) : 0 ≤ halfMix w₁ w₂ p := by
  have := h1 p
  have := h2 p
  unfold halfMix
  positivity

theorem marg_diagLaw (ρ : V → ℝ) (x : V) : marg (diagLaw ρ) x = ρ x := by
  simp [marg, diagLaw]

omit [DecidableEq V] in
theorem marg_halfMix (w₁ w₂ : V × V → ℝ) (x : V) :
    marg (halfMix w₁ w₂) x = marg w₁ x / 2 + marg w₂ x / 2 := by
  unfold marg halfMix
  exact sum_half_add _ _

omit [DecidableEq V] [Fintype V] in
theorem symm2_symm (w : V × V → ℝ) (x y : V) : symm2 w (x, y) = symm2 w (y, x) := by
  unfold symm2
  simp only [Prod.swap_prod_mk]
  ring

omit [Fintype V] in
theorem diagLaw_symm (ρ : V → ℝ) (x y : V) : diagLaw ρ (x, y) = diagLaw ρ (y, x) := by
  unfold diagLaw
  by_cases h : x = y
  · subst h
    rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

omit [DecidableEq V] [Fintype V] in
theorem halfMix_symm {w₁ w₂ : V × V → ℝ} (h1 : ∀ x y, w₁ (x, y) = w₁ (y, x))
    (h2 : ∀ x y, w₂ (x, y) = w₂ (y, x)) (x y : V) :
    halfMix w₁ w₂ (x, y) = halfMix w₁ w₂ (y, x) := by
  unfold halfMix
  rw [h1, h2]

omit [DecidableEq V] in
theorem sum_swap (w : V × V → ℝ) : ∑ p : V × V, w p.swap = ∑ p, w p :=
  Equiv.sum_comp (Equiv.prodComm V V) w

omit [DecidableEq V] in
theorem sum_symm2 (w : V × V → ℝ) : ∑ p, symm2 w p = ∑ p, w p := by
  unfold symm2
  rw [← Finset.sum_div, Finset.sum_add_distrib, sum_swap]
  ring

theorem sum_diagLaw (ρ : V → ℝ) : ∑ p, diagLaw ρ p = ∑ x, ρ x := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun x _ => by simp [diagLaw]

omit [DecidableEq V] in
theorem sum_marg_eq (w : V × V → ℝ) : ∑ x, marg w x = ∑ p, w p := sum_marg w

theorem energy_diagLaw {X : Type*} [PseudoMetricSpace X] (ρ : V → ℝ) (f : V → X) :
    energy (diagLaw ρ) f = 0 := by
  unfold energy
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  unfold diagLaw
  split_ifs with h
  · simp only at h
    rw [h, dist_self]
    ring
  · ring

omit [DecidableEq V] in
theorem energy_symm2 {X : Type*} [PseudoMetricSpace X] (w : V × V → ℝ) (f : V → X) :
    energy (symm2 w) f = energy w f := by
  have h := energy_half_add w (fun p => w p.swap) f
  rw [energy_swap] at h
  unfold symm2
  rw [h]
  ring

theorem condEntropy_diagLaw {ρ : V → ℝ} (hρ : ∀ x, 0 ≤ ρ x) : condEntropy (diagLaw ρ) = 0 := by
  rw [condEntropy_eq_rowG (diagLaw_nonneg hρ)]
  refine Finset.sum_eq_zero fun x _ => ?_
  have e : (fun y => diagLaw ρ (x, y)) = fun y => if x = y then ρ x else 0 := by
    funext y
    rfl
  rw [e]
  simp only [rowG]
  have hs : ∑ y', (if x = y' then ρ x else 0) = ρ x := by simp
  rw [hs]
  have h0 : ∑ y, phiL (if x = y then ρ x else 0) (ρ x) = 0 :=
    Finset.sum_eq_zero fun y _ => by split_ifs <;> simp [phiL_eq]
  rw [h0, zero_div]

omit [DecidableEq V] in
theorem condEntropy_swap_nonneg {w : V × V → ℝ} (hw : ∀ p, 0 ≤ w p) :
    0 ≤ condEntropy (fun p => w p.swap) :=
  condEntropy_nonneg fun p => hw p.swap

omit [DecidableEq V] in
theorem condEntropy_symm2_ge {w : V × V → ℝ} (hw : ∀ p, 0 ≤ w p) :
    condEntropy w / 2 ≤ condEntropy (symm2 w) := by
  have h := condEntropy_half_ge hw (fun p => hw p.swap)
  have h0 := condEntropy_swap_nonneg hw
  unfold symm2
  linarith

end Laws

theorem one_div_log_two_lt : 1 / Real.log 2 < 2 := by
  have h := Real.log_two_gt_d9
  rw [div_lt_iff₀ (by linarith)]
  linarith

theorem entropyEnergyComparison_of_kernelEntropyComparison {C : ℝ} (hCpos : 0 < C)
    (hC : KernelEntropyComparison C) :
    EntropyEnergyComparison (12 * C) := by
  classical
  intro V _ μ α β hμ hα hβ hen
  have hμs0 := symm2_nonneg hμ.1
  have hαs0 := symm2_nonneg hα.1
  have hρ0 : ∀ x, 0 ≤ marg (symm2 μ) x := fun x => marg_nonneg hμs0 x
  have hσ0 : ∀ x, 0 ≤ marg (symm2 α) x := fun x => marg_nonneg hαs0 x
  let ν : V → ℝ := fun x => (marg (symm2 μ) x + marg (symm2 α) x) / 2
  let lD := halfMix (symm2 μ) (diagLaw (marg (symm2 α)))
  let lP := halfMix (symm2 α) (diagLaw (marg (symm2 μ)))
  have hlD0 : ∀ p, 0 ≤ lD p := halfMix_nonneg hμs0 (diagLaw_nonneg hσ0)
  have hlP0 : ∀ p, 0 ≤ lP p := halfMix_nonneg hαs0 (diagLaw_nonneg hρ0)
  have hmD : ∀ x, marg lD x = ν x := fun x => by
    show marg (halfMix _ _) x = _
    rw [marg_halfMix, marg_diagLaw]
    ring
  have hmP : ∀ x, marg lP x = ν x := fun x => by
    show marg (halfMix _ _) x = _
    rw [marg_halfMix, marg_diagLaw]
    ring
  have hsD : ∀ x y, lD (x, y) = lD (y, x) :=
    halfMix_symm (symm2_symm μ) (diagLaw_symm _)
  have hsP : ∀ x y, lP (x, y) = lP (y, x) :=
    halfMix_symm (symm2_symm α) (diagLaw_symm _)
  have hν0 : ∀ x, 0 ≤ ν x := fun x => by
    have := hρ0 x
    have := hσ0 x
    positivity
  have hsum1 : ∀ w : V × V → ℝ, IsLaw w → ∑ x, marg (symm2 w) x = 1 := fun w hw => by
    rw [sum_marg_eq, sum_symm2, hw.2]
  have hν : IsLaw ν := by
    refine ⟨hν0, ?_⟩
    show ∑ x, (marg (symm2 μ) x + marg (symm2 α) x) / 2 = 1
    rw [← Finset.sum_div, Finset.sum_add_distrib, hsum1 μ hμ, hsum1 α hα]
    norm_num
  have hβ1 : 1 ≤ max 1 β := le_max_left _ _
  have hcomp : ∀ (X : HadamardSpace) (f : V → X),
      kEnergy ν (pairKernel lD ν) f ≤ max 1 β * kEnergy ν (pairKernel lP ν) f := by
    intro X f
    rw [kEnergy_pairKernel hlD0 hmD, kEnergy_pairKernel hlP0 hmP]
    show energy (halfMix _ _) f ≤ max 1 β * energy (halfMix _ _) f
    have e1 : energy (halfMix (symm2 μ) (diagLaw (marg (symm2 α)))) f = energy μ f / 2 := by
      unfold halfMix
      rw [energy_half_add, energy_symm2, energy_diagLaw]
      ring
    have e2 : energy (halfMix (symm2 α) (diagLaw (marg (symm2 μ)))) f = energy α f / 2 := by
      unfold halfMix
      rw [energy_half_add, energy_symm2, energy_diagLaw]
      ring
    rw [e1, e2]
    have h1 := hen X f
    have h2 : 0 ≤ energy α f := energy_nonneg hα.1 f
    have h3 : β * energy α f ≤ max 1 β * energy α f :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) h2
    linarith
  have hmain := hC V ν (pairKernel lP ν) (pairKernel lD ν) (max 1 β) hν
    (isStoch_pairKernel hlP0 hmP hν0) (isStoch_pairKernel hlD0 hmD hν0)
    (isStat_pairKernel hlP0 hmP hsP) (isStat_pairKernel hlD0 hmD hsD) hβ1 hcomp
  rw [kEnt_pairKernel hmD, kEnt_pairKernel hmP] at hmain
  have hlow : condEntropy μ / 4 ≤ condEntropy lD := by
    have h1 := condEntropy_half_ge hμs0 (diagLaw_nonneg hσ0)
    have h2 := condEntropy_symm2_ge hμ.1
    have h3 : 0 ≤ condEntropy (diagLaw (marg (symm2 α))) := condEntropy_nonneg (diagLaw_nonneg hσ0)
    show condEntropy μ / 4 ≤ condEntropy (fun p => (symm2 μ p + diagLaw _ p) / 2)
    linarith
  have hup : condEntropy lP ≤ condEntropy (fun p => (α p + α p.swap) / 2) / 2 + 2 := by
    have h1 := condEntropy_half_le hαs0 (diagLaw_nonneg hρ0)
    rw [condEntropy_diagLaw hρ0, sum_symm2, hα.2, sum_diagLaw, hsum1 μ hμ] at h1
    have h2 := one_div_log_two_lt
    have e : ((1 : ℝ) / 2 + 1 / 2) / Real.log 2 = 1 / Real.log 2 := by ring
    rw [e] at h1
    show condEntropy (fun p => (symm2 α p + diagLaw _ p) / 2) ≤ _
    unfold symm2 at h1 ⊢
    linarith
  have hHα : 0 ≤ condEntropy (fun p => (α p + α p.swap) / 2) := by
    have := condEntropy_nonneg (hαs0)
    unfold symm2 at this
    exact this
  have hmax : max 1 β ≤ 1 + β := max_le (by linarith) (by linarith)
  have hk1 : 0 ≤ 1 + condEntropy lP := by
    have := condEntropy_nonneg hlP0
    linarith
  have h4 : C * max 1 β * (1 + condEntropy lP) ≤
      C * (1 + β) * (3 + condEntropy (fun p => (α p + α p.swap) / 2) / 2) := by
    have h5 : C * max 1 β ≤ C * (1 + β) := mul_le_mul_of_nonneg_left hmax hCpos.le
    have h6 : 0 ≤ C * (1 + β) := by positivity
    calc C * max 1 β * (1 + condEntropy lP) ≤ C * (1 + β) * (1 + condEntropy lP) :=
          mul_le_mul_of_nonneg_right h5 hk1
      _ ≤ C * (1 + β) * (3 + condEntropy (fun p => (α p + α p.swap) / 2) / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) h6
  have h7 : 0 ≤ C * (1 + β) := by positivity
  have h8 : C * (1 + β) * (3 + condEntropy (fun p => (α p + α p.swap) / 2) / 2) ≤
      C * (1 + β) * (3 * (1 + condEntropy (fun p => (α p + α p.swap) / 2))) :=
    mul_le_mul_of_nonneg_left (by linarith) h7
  nlinarith

end

end B0039
