module

public import B0139.Sofic.Entropy

@[expose] public section

namespace B0139

open Finset Real Statements

variable {n : ℕ}

def deterministicKernel (f : (Fin n → Fin 2) → Fin n → Fin 2) :
    (Fin n → Fin 2) → (Fin n → Fin 2) → ℝ :=
  fun x y => if y = f x then 1 else 0

noncomputable def couplingLaw (C : (Fin n → Fin 2) → (Fin n → Fin 2) × (Fin n → Fin 2) → ℝ) :
    (Fin n → Fin 2) × (Fin n → Fin 2) × (Fin n → Fin 2) → ℝ :=
  fun ω => C ω.1 ω.2 / 2 ^ n

noncomputable def chainLaw (K L : (Fin n → Fin 2) → (Fin n → Fin 2) → ℝ) :
    (Fin n → Fin 2) × (Fin n → Fin 2) × (Fin n → Fin 2) → ℝ :=
  fun ω => L ω.1 ω.2.1 * K ω.2.1 ω.2.2 / 2 ^ n

def productCoupling (K L : (Fin n → Fin 2) → (Fin n → Fin 2) → ℝ) :
    (Fin n → Fin 2) → (Fin n → Fin 2) × (Fin n → Fin 2) → ℝ :=
  fun x p => K x p.1 * L x p.2

noncomputable def kernelDeviation (K : (Fin n → Fin 2) → (Fin n → Fin 2) → ℝ)
    (σ : Equiv.Perm (Fin n)) : ℝ :=
  entropyNats (kernelLaw K) (fun ω => ω.2 + permuteCoords σ ω.1)

noncomputable def couplingEntropy
    (C : (Fin n → Fin 2) → (Fin n → Fin 2) × (Fin n → Fin 2) → ℝ) : ℝ :=
  entropyNats (couplingLaw C) (fun ω => ω.2.1 + ω.2.2)

theorem kernelDistance_eq (K L : (Fin n → Fin 2) → (Fin n → Fin 2) → ℝ) :
    kernelDistance K L =
      (⨅ C : {C // IsKernelCoupling K L C}, couplingEntropy C.1 / log 2) / n := rfl

variable {K L : (Fin n → Fin 2) → (Fin n → Fin 2) → ℝ}
  {C : (Fin n → Fin 2) → (Fin n → Fin 2) × (Fin n → Fin 2) → ℝ}

theorem isLaw_kernelLaw (hK : IsDoublyStochasticKernel K) : IsLaw (kernelLaw K) := by
  refine ⟨fun ω => div_nonneg (hK.1 _ _) (by positivity), ?_⟩
  rw [Fintype.sum_prod_type]
  refine (sum_congr rfl fun x _ => ?_).trans sum_one_div_two_pow
  simp only [kernelLaw]
  rw [← sum_div, hK.2.1 x]

theorem law_kernelLaw_fst (hK : IsDoublyStochasticKernel K) (x : Fin n → Fin 2) :
    law (kernelLaw K) Prod.fst x = uniformLaw n x := by
  rw [law_fst_eq_sum]
  simp only [kernelLaw, uniformLaw]
  rw [← sum_div, hK.2.1 x]

theorem isUniformCoupling_kernelLaw (hK : IsDoublyStochasticKernel K) :
    IsUniformCoupling 2 n (kernelLaw K) := by
  refine ⟨fun ω => div_nonneg (hK.1 _ _) (by positivity), fun x => ?_, fun y => ?_⟩
  · simp only [kernelLaw]
    rw [← sum_div, hK.2.1 x]
    norm_num
  · simp only [kernelLaw]
    rw [← sum_div, hK.2.2 y]
    norm_num

theorem isDoublyStochasticKernel_kernelComp (hK : IsDoublyStochasticKernel K)
    (hL : IsDoublyStochasticKernel L) : IsDoublyStochasticKernel (kernelComp K L) := by
  refine ⟨fun x z => sum_nonneg fun y _ => mul_nonneg (hL.1 _ _) (hK.1 _ _), fun x => ?_,
    fun z => ?_⟩
  · unfold kernelComp
    rw [sum_comm]
    simp only [← mul_sum, hK.2.1, mul_one]
    exact hL.2.1 x
  · unfold kernelComp
    rw [sum_comm]
    simp only [← sum_mul, hL.2.2, one_mul]
    exact hK.2.2 z

theorem isDoublyStochasticKernel_deterministicKernel
    (e : (Fin n → Fin 2) ≃ (Fin n → Fin 2)) : IsDoublyStochasticKernel (deterministicKernel e) := by
  refine ⟨fun x y => ?_, fun x => ?_, fun y => ?_⟩
  · unfold deterministicKernel
    split_ifs <;> norm_num
  · simp [deterministicKernel]
  · have h : ∀ x, (y = e x) ↔ (x = e.symm y) := fun x => eq_comm.trans e.eq_symm_apply.symm
    simp only [deterministicKernel, h]
    simp

theorem isDoublyStochasticKernel_permuteCoords (σ : Equiv.Perm (Fin n)) :
    IsDoublyStochasticKernel (deterministicKernel (permuteCoords σ)) :=
  isDoublyStochasticKernel_deterministicKernel (permuteCoordsEquiv σ)

theorem kernelComp_deterministicKernel (f g : (Fin n → Fin 2) → Fin n → Fin 2) :
    kernelComp (deterministicKernel f) (deterministicKernel g) =
      deterministicKernel (fun x => f (g x)) := by
  funext x z
  unfold kernelComp deterministicKernel
  rw [sum_eq_single (g x)]
  · simp
  · intro y _ hy
    simp [hy]
  · simp

theorem kernelComp_permuteCoords (σ τ : Equiv.Perm (Fin n)) :
    kernelComp (deterministicKernel (permuteCoords σ)) (deterministicKernel (permuteCoords τ)) =
      deterministicKernel (permuteCoords (σ * τ)) := by
  rw [kernelComp_deterministicKernel]
  congr 1

theorem identityKernel_eq (n : ℕ) :
    identityKernel n = deterministicKernel (permuteCoords (1 : Equiv.Perm (Fin n))) := by
  funext x y
  by_cases h : y = x <;> simp [identityKernel, deterministicKernel, permuteCoords_one, h]

theorem isLaw_couplingLaw (hK : IsDoublyStochasticKernel K) (hC : IsKernelCoupling K L C) :
    IsLaw (couplingLaw C) := by
  refine ⟨fun ω => div_nonneg (hC.1 _ _) (by positivity), ?_⟩
  rw [Fintype.sum_prod_type]
  refine (sum_congr rfl fun x _ => ?_).trans sum_one_div_two_pow
  simp only [couplingLaw]
  rw [← sum_div, Fintype.sum_prod_type]
  simp only [hC.2.1 x]
  rw [hK.2.1 x]

theorem law_couplingLaw_fst (hK : IsDoublyStochasticKernel K) (hC : IsKernelCoupling K L C)
    (x : Fin n → Fin 2) : law (couplingLaw C) Prod.fst x = uniformLaw n x := by
  rw [law_fst_eq_sum]
  simp only [couplingLaw, uniformLaw]
  rw [← sum_div, Fintype.sum_prod_type]
  simp only [hC.2.1 x]
  rw [hK.2.1 x]

theorem law_couplingLaw_left (hC : IsKernelCoupling K L C)
    (p : (Fin n → Fin 2) × (Fin n → Fin 2)) :
    law (couplingLaw C) (fun ω => (ω.1, ω.2.1)) p = kernelLaw K p := by
  obtain ⟨x, y⟩ := p
  rw [law_fst_fst_eq_sum]
  simp only [couplingLaw, kernelLaw]
  rw [← sum_div, hC.2.1 x y]

theorem law_couplingLaw_right (hC : IsKernelCoupling K L C)
    (p : (Fin n → Fin 2) × (Fin n → Fin 2)) :
    law (couplingLaw C) (fun ω => (ω.1, ω.2.2)) p = kernelLaw L p := by
  obtain ⟨x, y⟩ := p
  rw [law_fst_snd_eq_sum]
  simp only [couplingLaw, kernelLaw]
  rw [← sum_div, hC.2.2 x y]

theorem law_chainLaw_outer (p : (Fin n → Fin 2) × (Fin n → Fin 2)) :
    law (chainLaw K L) (fun ω => (ω.1, ω.2.2)) p = kernelLaw (kernelComp K L) p := by
  obtain ⟨x, z⟩ := p
  rw [law_fst_snd_eq_sum]
  simp only [chainLaw, kernelLaw, kernelComp]
  rw [← sum_div]

theorem law_chainLaw_first (hK : IsDoublyStochasticKernel K)
    (p : (Fin n → Fin 2) × (Fin n → Fin 2)) :
    law (chainLaw K L) (fun ω => (ω.1, ω.2.1)) p = kernelLaw L p := by
  obtain ⟨x, w⟩ := p
  rw [law_fst_fst_eq_sum]
  simp only [chainLaw, kernelLaw]
  rw [← sum_div, ← mul_sum, hK.2.1 w, mul_one]

theorem law_chainLaw_second (hL : IsDoublyStochasticKernel L)
    (p : (Fin n → Fin 2) × (Fin n → Fin 2)) :
    law (chainLaw K L) (fun ω => (ω.2.1, ω.2.2)) p = kernelLaw K p := by
  obtain ⟨w, y⟩ := p
  rw [law_snd_eq_sum]
  simp only [chainLaw, kernelLaw]
  rw [← sum_div, ← sum_mul, hL.2.2 w, one_mul]

theorem isLaw_chainLaw (hK : IsDoublyStochasticKernel K) (hL : IsDoublyStochasticKernel L) :
    IsLaw (chainLaw K L) := by
  refine ⟨fun ω => div_nonneg (mul_nonneg (hL.1 _ _) (hK.1 _ _)) (by positivity), ?_⟩
  rw [← sum_law (chainLaw K L) (fun ω => (ω.1, ω.2.2))]
  simp only [law_chainLaw_outer]
  exact (isLaw_kernelLaw (isDoublyStochasticKernel_kernelComp hK hL)).2

theorem isKernelCoupling_productCoupling (hK : IsDoublyStochasticKernel K)
    (hL : IsDoublyStochasticKernel L) : IsKernelCoupling K L (productCoupling K L) := by
  refine ⟨fun x p => mul_nonneg (hK.1 _ _) (hL.1 _ _), fun x y => ?_, fun x y' => ?_⟩
  · simp only [productCoupling]
    rw [← mul_sum, hL.2.1 x, mul_one]
  · simp only [productCoupling]
    rw [← sum_mul, hK.2.1 x, one_mul]

theorem couplingEntropy_nonneg (hK : IsDoublyStochasticKernel K) (hC : IsKernelCoupling K L C) :
    0 ≤ couplingEntropy C :=
  entropyNats_nonneg (isLaw_couplingLaw hK hC) _

theorem permEntropy_le_coupling (hK : IsDoublyStochasticKernel K) (hC : IsKernelCoupling K L C)
    (α β : Equiv.Perm (Fin n)) :
    permEntropy α β ≤ kernelDeviation K α + couplingEntropy C + kernelDeviation L β := by
  have hR := isLaw_couplingLaw hK hC
  have e0 : permEntropy α β =
      entropyNats (couplingLaw C) (fun ω => permuteCoords α ω.1 + permuteCoords β ω.1) :=
    (entropyNats_comp_eq (couplingLaw C) Prod.fst (uniformLaw n) (law_couplingLaw_fst hK hC)
      (fun x => permuteCoords α x + permuteCoords β x)).symm
  have e1 : entropyNats (couplingLaw C) (fun ω => ω.2.1 + permuteCoords α ω.1) =
      kernelDeviation K α :=
    entropyNats_comp_eq (couplingLaw C) (fun ω => (ω.1, ω.2.1)) (kernelLaw K)
      (law_couplingLaw_left hC) (fun p => p.2 + permuteCoords α p.1)
  have e2 : entropyNats (couplingLaw C) (fun ω => ω.2.2 + permuteCoords β ω.1) =
      kernelDeviation L β :=
    entropyNats_comp_eq (couplingLaw C) (fun ω => (ω.1, ω.2.2)) (kernelLaw L)
      (law_couplingLaw_right hC) (fun p => p.2 + permuteCoords β p.1)
  have hfun : (fun ω : (Fin n → Fin 2) × (Fin n → Fin 2) × (Fin n → Fin 2) =>
      permuteCoords α ω.1 + permuteCoords β ω.1) = fun ω =>
      ((ω.2.1 + permuteCoords α ω.1) + (ω.2.1 + ω.2.2)) + (ω.2.2 + permuteCoords β ω.1) :=
    funext fun ω => bits_add_eq_add_add_add' _ _ _ _
  rw [e0, hfun]
  have h1 := entropyNats_add_le hR
    (fun ω => (ω.2.1 + permuteCoords α ω.1) + (ω.2.1 + ω.2.2))
    (fun ω => ω.2.2 + permuteCoords β ω.1)
  have h2 := entropyNats_add_le hR (fun ω => ω.2.1 + permuteCoords α ω.1)
    (fun ω => ω.2.1 + ω.2.2)
  rw [e2] at h1
  rw [e1] at h2
  unfold couplingEntropy
  linarith

theorem kernelDeviation_le_coupling (hK : IsDoublyStochasticKernel K)
    (hC : IsKernelCoupling K L C) (α : Equiv.Perm (Fin n)) :
    kernelDeviation L α ≤ couplingEntropy C + kernelDeviation K α := by
  have hR := isLaw_couplingLaw hK hC
  have e1 : entropyNats (couplingLaw C) (fun ω => ω.2.1 + permuteCoords α ω.1) =
      kernelDeviation K α :=
    entropyNats_comp_eq (couplingLaw C) (fun ω => (ω.1, ω.2.1)) (kernelLaw K)
      (law_couplingLaw_left hC) (fun p => p.2 + permuteCoords α p.1)
  have e2 : entropyNats (couplingLaw C) (fun ω => ω.2.2 + permuteCoords α ω.1) =
      kernelDeviation L α :=
    entropyNats_comp_eq (couplingLaw C) (fun ω => (ω.1, ω.2.2)) (kernelLaw L)
      (law_couplingLaw_right hC) (fun p => p.2 + permuteCoords α p.1)
  have hfun : (fun ω : (Fin n → Fin 2) × (Fin n → Fin 2) × (Fin n → Fin 2) =>
      ω.2.2 + permuteCoords α ω.1) = fun ω =>
      (ω.2.1 + ω.2.2) + (ω.2.1 + permuteCoords α ω.1) :=
    funext fun ω => bits_add_eq_add_add _ _ _
  rw [← e2, hfun]
  have h := entropyNats_add_le hR (fun ω => ω.2.1 + ω.2.2)
    (fun ω => ω.2.1 + permuteCoords α ω.1)
  rw [e1] at h
  exact h

theorem couplingEntropy_le (hK : IsDoublyStochasticKernel K) (hC : IsKernelCoupling K L C)
    (α β : Equiv.Perm (Fin n)) :
    couplingEntropy C ≤ kernelDeviation K α + permEntropy α β + kernelDeviation L β := by
  have hR := isLaw_couplingLaw hK hC
  have e0 : permEntropy α β =
      entropyNats (couplingLaw C) (fun ω => permuteCoords α ω.1 + permuteCoords β ω.1) :=
    (entropyNats_comp_eq (couplingLaw C) Prod.fst (uniformLaw n) (law_couplingLaw_fst hK hC)
      (fun x => permuteCoords α x + permuteCoords β x)).symm
  have e1 : entropyNats (couplingLaw C) (fun ω => ω.2.1 + permuteCoords α ω.1) =
      kernelDeviation K α :=
    entropyNats_comp_eq (couplingLaw C) (fun ω => (ω.1, ω.2.1)) (kernelLaw K)
      (law_couplingLaw_left hC) (fun p => p.2 + permuteCoords α p.1)
  have e2 : entropyNats (couplingLaw C) (fun ω => ω.2.2 + permuteCoords β ω.1) =
      kernelDeviation L β :=
    entropyNats_comp_eq (couplingLaw C) (fun ω => (ω.1, ω.2.2)) (kernelLaw L)
      (law_couplingLaw_right hC) (fun p => p.2 + permuteCoords β p.1)
  have hfun : (fun ω : (Fin n → Fin 2) × (Fin n → Fin 2) × (Fin n → Fin 2) =>
      ω.2.1 + ω.2.2) = fun ω =>
      ((ω.2.1 + permuteCoords α ω.1) + (permuteCoords α ω.1 + permuteCoords β ω.1)) +
        (ω.2.2 + permuteCoords β ω.1) :=
    funext fun ω => bits_add_eq_add_add_add _ _ _ _
  unfold couplingEntropy
  rw [hfun]
  have h1 := entropyNats_add_le hR
    (fun ω => (ω.2.1 + permuteCoords α ω.1) + (permuteCoords α ω.1 + permuteCoords β ω.1))
    (fun ω => ω.2.2 + permuteCoords β ω.1)
  have h2 := entropyNats_add_le hR (fun ω => ω.2.1 + permuteCoords α ω.1)
    (fun ω => permuteCoords α ω.1 + permuteCoords β ω.1)
  rw [e2] at h1
  rw [e1, ← e0] at h2
  linarith

theorem kernelDeviation_kernelComp_le (hK : IsDoublyStochasticKernel K)
    (hL : IsDoublyStochasticKernel L) (α β : Equiv.Perm (Fin n)) :
    kernelDeviation (kernelComp K L) (α * β) ≤ kernelDeviation K α + kernelDeviation L β := by
  have hQ := isLaw_chainLaw hK hL
  have e0 : kernelDeviation (kernelComp K L) (α * β) =
      entropyNats (chainLaw K L) (fun ω => ω.2.2 + permuteCoords (α * β) ω.1) :=
    (entropyNats_comp_eq (chainLaw K L) (fun ω => (ω.1, ω.2.2)) (kernelLaw (kernelComp K L))
      law_chainLaw_outer (fun p => p.2 + permuteCoords (α * β) p.1)).symm
  have e1 : entropyNats (chainLaw K L) (fun ω => ω.2.2 + permuteCoords α ω.2.1) =
      kernelDeviation K α :=
    entropyNats_comp_eq (chainLaw K L) (fun ω => (ω.2.1, ω.2.2)) (kernelLaw K)
      (law_chainLaw_second hL) (fun p => p.2 + permuteCoords α p.1)
  have e2 : entropyNats (chainLaw K L)
      (fun ω => permuteCoords α (ω.2.1 + permuteCoords β ω.1)) = kernelDeviation L β := by
    refine (entropyNats_comp_injective (chainLaw K L) (fun ω => ω.2.1 + permuteCoords β ω.1)
      (permuteCoords_injective α)).trans ?_
    exact entropyNats_comp_eq (chainLaw K L) (fun ω => (ω.1, ω.2.1)) (kernelLaw L)
      (law_chainLaw_first hK) (fun p => p.2 + permuteCoords β p.1)
  have hfun : (fun ω : (Fin n → Fin 2) × (Fin n → Fin 2) × (Fin n → Fin 2) =>
      ω.2.2 + permuteCoords (α * β) ω.1) = fun ω =>
      (ω.2.2 + permuteCoords α ω.2.1) + permuteCoords α (ω.2.1 + permuteCoords β ω.1) := by
    funext ω
    rw [permuteCoords_add, ← permuteCoords_mul]
    exact bits_add_add _ _ _
  rw [e0, hfun]
  have h := entropyNats_add_le hQ (fun ω => ω.2.2 + permuteCoords α ω.2.1)
    (fun ω => permuteCoords α (ω.2.1 + permuteCoords β ω.1))
  rw [e1, e2] at h
  exact h

theorem kernelDeviation_permuteCoords (σ : Equiv.Perm (Fin n)) :
    kernelDeviation (deterministicKernel (permuteCoords σ)) σ = 0 := by
  refine entropyNats_eq_zero_of_eq (isLaw_kernelLaw (isDoublyStochasticKernel_permuteCoords σ))
    _ 0 fun ω hω => ?_
  have h : ω.2 = permuteCoords σ ω.1 := by
    by_contra h
    simp [kernelLaw, deterministicKernel, h] at hω
  show ω.2 + permuteCoords σ ω.1 = 0
  rw [h, bits_add_self]

theorem meanMinVariationOfInformation_nonneg {P : (Fin n → Fin 2) × (Fin n → Fin 2) → ℝ}
    (hP : IsLaw P) : 0 ≤ meanMinVariationOfInformation P := by
  unfold meanMinVariationOfInformation
  refine div_nonneg (sum_nonneg fun I _ => le_inf' _ _ fun J _ => ?_) (by positivity)
  unfold variationOfInformation
  rw [condEntropy_eq, condEntropy_eq]
  have hl := log_pos one_lt_two
  refine add_nonneg (div_nonneg (sub_nonneg.mpr ?_) hl.le) (div_nonneg (sub_nonneg.mpr ?_) hl.le)
  · exact entropyNats_le_of_determines hP.1 fun ω ω' h => by
      simp only [Prod.mk.injEq] at h
      exact h.2
  · exact entropyNats_le_of_determines hP.1 fun ω ω' h => by
      simp only [Prod.mk.injEq] at h
      exact h.2

theorem meanMinVariationOfInformation_permuteCoords (σ : Equiv.Perm (Fin n)) :
    meanMinVariationOfInformation (kernelLaw (deterministicKernel (permuteCoords σ))) = 0 := by
  have hK := isDoublyStochasticKernel_permuteCoords σ
  have hP := isLaw_kernelLaw hK
  obtain ⟨-, -, h⟩ := (uniformCouplingBitStrings n _ (isUniformCoupling_kernelLaw hK)).1 σ
  have hz : Statements.entropy 2 (kernelLaw (deterministicKernel (permuteCoords σ)))
      (fun ω i => ω.1 i + ω.2 (σ i)) = 0 := by
    rw [entropy_eq, entropyNats_eq_zero_of_eq hP _ 0 fun ω hω => ?_, zero_div]
    have h1 : ω.2 = permuteCoords σ ω.1 := by
      by_contra h1
      simp [kernelLaw, deterministicKernel, h1] at hω
    funext i
    simp only [h1, permuteCoords, Equiv.symm_apply_apply, fin_two_add_self, Pi.zero_apply]
  rw [hz, mul_zero] at h
  exact le_antisymm h (meanMinVariationOfInformation_nonneg hP)

theorem exists_kernelDeviation_le (hK : IsDoublyStochasticKernel K) :
    ∃ σ : Equiv.Perm (Fin n),
      kernelDeviation K σ ≤ 1872 * meanMinVariationOfInformation (kernelLaw K) * log 2 := by
  obtain ⟨τ, -, hτ⟩ := (uniformCouplingBitStrings n _ (isUniformCoupling_kernelLaw hK)).2
  refine ⟨τ, ?_⟩
  have hl := log_pos one_lt_two
  have e : kernelDeviation K τ =
      entropyNats (kernelLaw K) (fun ω (i : Fin n) => ω.1 i + ω.2 (τ i)) := by
    unfold kernelDeviation
    refine Eq.trans ?_ (entropyNats_comp_injective (kernelLaw K)
      (fun ω (i : Fin n) => ω.1 i + ω.2 (τ i)) (permuteCoords_injective τ))
    refine congrArg (entropyNats (kernelLaw K)) (funext fun ω => funext fun j => ?_)
    simp only [permuteCoords, Pi.add_apply, Equiv.apply_symm_apply]
    exact add_comm _ _
  rw [e]
  rw [entropy_eq, div_le_iff₀ hl] at hτ
  exact hτ

theorem mul_kernelDistance_eq (hn : 0 < n) (K L : (Fin n → Fin 2) → (Fin n → Fin 2) → ℝ) :
    (n : ℝ) * kernelDistance K L =
      ⨅ C : {C // IsKernelCoupling K L C}, couplingEntropy C.1 / log 2 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [kernelDistance_eq]
  field_simp

theorem mul_kernelDistance_le (hn : 0 < n) (hK : IsDoublyStochasticKernel K)
    (hC : IsKernelCoupling K L C) : (n : ℝ) * kernelDistance K L ≤ couplingEntropy C / log 2 := by
  rw [mul_kernelDistance_eq hn]
  have hb : BddBelow (Set.range fun C : {C // IsKernelCoupling K L C} =>
      couplingEntropy C.1 / log 2) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨C', rfl⟩
    exact div_nonneg (couplingEntropy_nonneg hK C'.2) (log_pos one_lt_two).le
  exact ciInf_le hb ⟨C, hC⟩

theorem le_mul_kernelDistance (hn : 0 < n) (hK : IsDoublyStochasticKernel K)
    (hL : IsDoublyStochasticKernel L) {t : ℝ}
    (h : ∀ C, IsKernelCoupling K L C → t ≤ couplingEntropy C / log 2) :
    t ≤ (n : ℝ) * kernelDistance K L := by
  rw [mul_kernelDistance_eq hn]
  have : Nonempty {C // IsKernelCoupling K L C} :=
    ⟨⟨productCoupling K L, isKernelCoupling_productCoupling hK hL⟩⟩
  exact le_ciInf fun C => h C.1 C.2

theorem mul_kernelDistance_le_permEntropy (hn : 0 < n) (hK : IsDoublyStochasticKernel K)
    (hL : IsDoublyStochasticKernel L) (α β : Equiv.Perm (Fin n)) :
    (n : ℝ) * kernelDistance K L ≤
      (kernelDeviation K α + permEntropy α β + kernelDeviation L β) / log 2 :=
  (mul_kernelDistance_le hn hK (isKernelCoupling_productCoupling hK hL)).trans
    (div_le_div_of_nonneg_right
      (couplingEntropy_le hK (isKernelCoupling_productCoupling hK hL) α β)
      (log_pos one_lt_two).le)

theorem permEntropy_le_mul_kernelDistance (hn : 0 < n) (hK : IsDoublyStochasticKernel K)
    (hL : IsDoublyStochasticKernel L) (α β : Equiv.Perm (Fin n)) :
    (permEntropy α β - kernelDeviation K α - kernelDeviation L β) / log 2 ≤
      (n : ℝ) * kernelDistance K L := by
  refine le_mul_kernelDistance hn hK hL fun C hC => ?_
  refine div_le_div_of_nonneg_right ?_ (log_pos one_lt_two).le
  have := permEntropy_le_coupling hK hC α β
  linarith

theorem kernelDeviation_le_mul_kernelDistance (hn : 0 < n) (hK : IsDoublyStochasticKernel K)
    (hL : IsDoublyStochasticKernel L) (α : Equiv.Perm (Fin n)) :
    (kernelDeviation L α - kernelDeviation K α) / log 2 ≤ (n : ℝ) * kernelDistance K L := by
  refine le_mul_kernelDistance hn hK hL fun C hC => ?_
  refine div_le_div_of_nonneg_right ?_ (log_pos one_lt_two).le
  have := kernelDeviation_le_coupling hK hC α
  linarith

theorem kernelDistance_nonneg (hK : IsDoublyStochasticKernel K)
    (hL : IsDoublyStochasticKernel L) : 0 ≤ kernelDistance K L := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    rw [kernelDistance_eq, Nat.cast_zero, div_zero]
  · have h := le_mul_kernelDistance hn hK hL (t := 0) fun C hC =>
      div_nonneg (couplingEntropy_nonneg hK hC) (log_pos one_lt_two).le
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact nonneg_of_mul_nonneg_right (by linarith) hn'

end B0139
