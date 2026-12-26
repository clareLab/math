module

public import B0138.Matrix.TwoParameter
public import B0138.Rank.FibreRank
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace B0138

open Finset B0055 Function Matrix MultilinearSystem

section Forms

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {d : ℕ}

omit [AddCommGroup V] in
theorem update_apply_of_notMem {s : Finset (Fin d)} {i : Fin d} (hi : i ∉ s) (z : Fin d → V)
    (x : V) : ∀ j ∈ s, update z i x j = z j := fun j hj =>
  update_of_ne (fun hji => hi (by rw [← hji]; exact hj)) _ _

theorem isMultilinearOn_mul {A B : Finset (Fin d)} {f g : (Fin d → V) → K}
    (hf : IsMultilinearOn A f) (hg : IsMultilinearOn B g) (hAB : Disjoint A B) :
    IsMultilinearOn (A ∪ B) fun h => f h * g h where
  eq_of_eqOn h h' hh := by
    rw [hf.eq_of_eqOn h h' fun i hi => hh i (mem_union_left _ hi),
      hg.eq_of_eqOn h h' fun i hi => hh i (mem_union_right _ hi)]
  map_add h i hi a b := by
    rcases mem_union.1 hi with hiA | hiB
    · have hg' : ∀ x, g (update h i x) = g h := fun x =>
        hg.eq_of_eqOn _ _ (update_apply_of_notMem (disjoint_left.1 hAB hiA) h x)
      rw [hg', hg', hg', hf.map_add h i hiA, add_mul]
    · have hf' : ∀ x, f (update h i x) = f h := fun x =>
        hf.eq_of_eqOn _ _ (update_apply_of_notMem (disjoint_right.1 hAB hiB) h x)
      rw [hf', hf', hf', hg.map_add h i hiB, mul_add]
  map_smul h i hi c a := by
    rcases mem_union.1 hi with hiA | hiB
    · have hg' : ∀ x, g (update h i x) = g h := fun x =>
        hg.eq_of_eqOn _ _ (update_apply_of_notMem (disjoint_left.1 hAB hiA) h x)
      rw [hg', hg', hf.map_smul h i hiA, mul_assoc]
    · have hf' : ∀ x, f (update h i x) = f h := fun x =>
        hf.eq_of_eqOn _ _ (update_apply_of_notMem (disjoint_right.1 hAB hiB) h x)
      rw [hf', hf', hg.map_smul h i hiB, mul_left_comm]

theorem isMultilinearOn_update_erase {s : Finset (Fin d)} {f : (Fin d → V) → K}
    (hf : IsMultilinearOn s f) (i : Fin d) (c : V) :
    IsMultilinearOn (s.erase i) fun h => f (update h i c) where
  eq_of_eqOn h h' hh := hf.eq_of_eqOn _ _ fun j hj => by
    by_cases hji : j = i
    · rw [hji, update_self, update_self]
    · rw [update_of_ne hji, update_of_ne hji]
      exact hh j (mem_erase.2 ⟨hji, hj⟩)
  map_add h j hj a b := by
    have hji := ne_of_mem_erase hj
    simp only [update_comm hji]
    exact hf.map_add _ j (mem_of_mem_erase hj) a b
  map_smul h j hj t a := by
    have hji := ne_of_mem_erase hj
    simp only [update_comm hji]
    exact hf.map_smul _ j (mem_of_mem_erase hj) t a

theorem form_update_add_smul_eq_zero {s : Finset (Fin d)} {f : (Fin d → V) → K}
    (hf : IsMultilinearOn s f) (z : Fin d → V) (i : Fin d) (w : V) (u : K) (h0 : f z = 0)
    (h1 : f (update z i w) = 0) : f (update z i (z i + u • w)) = 0 := by
  by_cases hi : i ∈ s
  · rw [hf.map_add z i hi, hf.map_smul z i hi, update_eq_self, h0, h1, mul_zero, add_zero]
  · rw [hf.eq_of_eqOn _ z (update_apply_of_notMem hi z (z i + u • w)), h0]

theorem form_update_zero_eq_zero {s : Finset (Fin d)} {f : (Fin d → V) → K}
    (hf : IsMultilinearOn s f) (z : Fin d → V) (i : Fin d) (hz : f z = 0) :
    f (update z i 0) = 0 := by
  by_cases hi : i ∈ s
  · have h := hf.map_smul z i hi 0 0
    rwa [zero_smul, zero_mul] at h
  · rw [hf.eq_of_eqOn _ z (update_apply_of_notMem hi z 0), hz]

theorem isMultilinearOn_univ_sum_mul {ι : Type} [Fintype ι] (A : ι → Finset (Fin d))
    (fa fb : ι → (Fin d → V) → K) (ha : ∀ j, IsMultilinearOn (A j) (fa j))
    (hb : ∀ j, IsMultilinearOn (A j)ᶜ (fb j)) :
    IsMultilinearOn univ fun h => ∑ j, fa j h * fb j h :=
  IsMultilinearOn.sum univ fun j _ => by
    have h := isMultilinearOn_mul (ha j) (hb j) disjoint_compl_right
    rwa [union_compl] at h

end Forms

section Fibre

variable {K : Type} [Field K] {n : ℕ}

theorem isMultilinearOn_dotProduct_apply {d : ℕ} (i : Fin d) (c : Fin n → K) :
    IsMultilinearOn {i} fun h : Fin d → Fin n → K => h i ⬝ᵥ c where
  eq_of_eqOn h h' hh := by rw [hh i (mem_singleton_self i)]
  map_add h j hj a b := by
    rw [mem_singleton.1 hj, update_self, update_self, update_self, add_dotProduct]
  map_smul h j hj t a := by
    rw [mem_singleton.1 hj, update_self, update_self, smul_dotProduct, smul_eq_mul]

theorem isMultilinearOn_piecewise (T : (Fin 4 → Fin n → K) →ₘₗ[K] K) (s : Finset (Fin 4))
    (p : Fin 4 → Fin n → K) : IsMultilinearOn s fun h => T (s.piecewise h p) := by
  have h := (isMultilinearOn_of_multilinearMap T).slice s p
  rwa [inter_univ] at h

theorem isMultilinearOn_apply_zero_one (T : (Fin 4 → Fin n → K) →ₘₗ[K] K) (z w : Fin n → K) :
    IsMultilinearOn {0, 1} fun h : Fin 4 → Fin n → K => T ![h 0, h 1, z, w] :=
  (isMultilinearOn_piecewise T {0, 1} ![0, 0, z, w]).congr fun h => by
    congr 1
    funext l
    fin_cases l <;> simp [Finset.piecewise]

theorem isMultilinearOn_apply_zero (T : (Fin 4 → Fin n → K) →ₘₗ[K] K) (y z w : Fin n → K) :
    IsMultilinearOn {0} fun h : Fin 4 → Fin n → K => T ![h 0, y, z, w] :=
  (isMultilinearOn_piecewise T {0} ![0, y, z, w]).congr fun h => by
    congr 1
    funext l
    fin_cases l <;> simp [Finset.piecewise]

theorem isMultilinearOn_apply_one (T : (Fin 4 → Fin n → K) →ₘₗ[K] K) (y z w : Fin n → K) :
    IsMultilinearOn {1} fun h : Fin 4 → Fin n → K => T ![y, h 1, z, w] :=
  (isMultilinearOn_piecewise T {1} ![y, 0, z, w]).congr fun h => by
    congr 1
    funext l
    fin_cases l <;> simp [Finset.piecewise]

theorem apply_add_smul_left (T : (Fin 4 → Fin n → K) →ₘₗ[K] K) (p p' q z w : Fin n → K)
    (u : K) : T ![p + u • p', q, z, w] = T ![p, q, z, w] + u * T ![p', q, z, w] := by
  have e : ∀ y, T ![y, q, z, w] = T.toLinearMap ![0, q, z, w] 0 y := fun y => by
    rw [MultilinearMap.toLinearMap_apply]
    congr 1
    funext l
    fin_cases l <;> rfl
  rw [e, map_add, map_smul, ← e, ← e, smul_eq_mul]

theorem apply_add_smul_right (T : (Fin 4 → Fin n → K) →ₘₗ[K] K) (p q q' z w : Fin n → K)
    (v : K) : T ![p, q + v • q', z, w] = T ![p, q, z, w] + v * T ![p, q', z, w] := by
  have e : ∀ y, T ![p, y, z, w] = T.toLinearMap ![p, 0, z, w] 1 y := fun y => by
    rw [MultilinearMap.toLinearMap_apply]
    congr 1
    funext l
    fin_cases l <;> rfl
  rw [e, map_add, map_smul, ← e, ← e, smul_eq_mul]

theorem apply_eq_dotProduct_mulVec (T : (Fin 4 → Fin n → K) →ₘₗ[K] K)
    (x : Fin 2 → Fin n → K) (z w : Fin n → K) :
    T ![x 0, x 1, z, w] = z ⬝ᵥ (fibreMatrix T x *ᵥ w) := by
  have e : ∀ v, T ![x 0, x 1, z, v] = T.toLinearMap ![x 0, x 1, z, 0] 3 v := fun v => by
    rw [MultilinearMap.toLinearMap_apply]
    congr 1
    funext l
    fin_cases l <;> rfl
  conv_lhs => rw [e, pi_eq_sum_univ' w, map_sum]
  rw [dotProduct_mulVec, dotProduct]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul, ← e, smul_eq_mul, ← mulVec_transpose, mulVec_transpose_fibreMatrix, mul_comm]

theorem dotProduct_mulVec_submatrix {ι κ : Type} [Fintype ι] [Fintype κ] (p q : ι → K)
    (N : Matrix ι ι K) (e : ι ≃ κ) :
    (p ∘ e.symm) ⬝ᵥ (N.submatrix e.symm e.symm *ᵥ (q ∘ e.symm)) = p ⬝ᵥ (N *ᵥ q) := by
  simp only [dotProduct, mulVec, Function.comp_apply, submatrix_apply]
  refine Fintype.sum_equiv e.symm _ _ fun x => ?_
  congr 1
  exact Fintype.sum_equiv e.symm _ _ fun y => rfl

theorem dotProduct_mulVec_eq_blocks {b c : ℕ} (p q : Fin b ⊕ Fin c → K)
    (G : Matrix (Fin b ⊕ Fin c) (Fin b ⊕ Fin c) K) :
    p ⬝ᵥ (G *ᵥ q) = (p ∘ Sum.inl) ⬝ᵥ ((G *ᵥ q) ∘ Sum.inl) +
      (p ∘ Sum.inr) ⬝ᵥ (G.toBlocks₂₁ *ᵥ (q ∘ Sum.inl)) +
        (p ∘ Sum.inr) ⬝ᵥ (G.toBlocks₂₂ *ᵥ (q ∘ Sum.inr)) := by
  simp only [dotProduct, mulVec, Fintype.sum_sum_type, Function.comp_apply, toBlocks₂₁,
    toBlocks₂₂, of_apply, mul_add, sum_add_distrib]
  ring

end Fibre

section Correction

variable {K : Type} [Field K] {n b c : ℕ}

noncomputable def transformedFibreMatrix (T : (Fin 4 → Fin n → K) →ₘₗ[K] K)
    (V U : Matrix (Fin n) (Fin n) K) (e : Fin n ≃ Fin b ⊕ Fin c) (x : Fin 2 → Fin n → K) :
    Matrix (Fin b ⊕ Fin c) (Fin b ⊕ Fin c) K :=
  (V * fibreMatrix T x * U).submatrix e.symm e.symm

theorem transformedFibreMatrix_apply (T : (Fin 4 → Fin n → K) →ₘₗ[K] K)
    (V U : Matrix (Fin n) (Fin n) K) (e : Fin n ≃ Fin b ⊕ Fin c) (x : Fin 2 → Fin n → K)
    (α β : Fin b ⊕ Fin c) :
    transformedFibreMatrix T V U e x α β = T ![x 0, x 1, V (e.symm α), Uᵀ (e.symm β)] := by
  rw [transformedFibreMatrix, submatrix_apply, mul_mul_apply, apply_eq_dotProduct_mulVec]

theorem rank_transformedFibreMatrix_le (T : (Fin 4 → Fin n → K) →ₘₗ[K] K)
    (V U : Matrix (Fin n) (Fin n) K) (e : Fin n ≃ Fin b ⊕ Fin c) (x : Fin 2 → Fin n → K) :
    (transformedFibreMatrix T V U e x).rank ≤ (fibreMatrix T x).rank := by
  rw [transformedFibreMatrix, rank_submatrix]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem apply_eq_dotProduct_transformedFibreMatrix (T : (Fin 4 → Fin n → K) →ₘₗ[K] K)
    {V U : Matrix (Fin n) (Fin n) K} (e : Fin n ≃ Fin b ⊕ Fin c) (hV : IsUnit V.det)
    (hU : IsUnit U.det) (y₀ y₁ z w : Fin n → K) :
    T ![y₀, y₁, z, w] = ((z ᵥ* V⁻¹) ∘ e.symm) ⬝ᵥ
      (transformedFibreMatrix T V U e ![y₀, y₁] *ᵥ ((U⁻¹ *ᵥ w) ∘ e.symm)) := by
  rw [show T ![y₀, y₁, z, w] = z ⬝ᵥ (fibreMatrix T ![y₀, y₁] *ᵥ w) from
      apply_eq_dotProduct_mulVec T ![y₀, y₁] z w,
    transformedFibreMatrix, dotProduct_mulVec_submatrix, mulVec_mulVec,
    Matrix.mul_assoc (V * fibreMatrix T ![y₀, y₁]) U U⁻¹, mul_nonsing_inv U hU, Matrix.mul_one,
    ← mulVec_mulVec, dotProduct_mulVec (z ᵥ* V⁻¹) V, vecMul_vecMul, nonsing_inv_mul V hV,
    vecMul_one]

noncomputable def schurCorrectionMatrix (T : (Fin 4 → Fin n → K) →ₘₗ[K] K)
    (V U : Matrix (Fin n) (Fin n) K) (e : Fin n ≃ Fin b ⊕ Fin c) (a : Fin 2 → Fin n → K)
    (y₀ y₁ : Fin n → K) : Matrix (Fin c) (Fin c) K :=
  (transformedFibreMatrix T V U e ![y₀, y₁]).toBlocks₂₂ -
    (transformedFibreMatrix T V U e ![y₀, a 1]).toBlocks₂₁ *
      (transformedFibreMatrix T V U e ![a 0, y₁]).toBlocks₁₂ -
    (transformedFibreMatrix T V U e ![a 0, y₁]).toBlocks₂₁ *
      (transformedFibreMatrix T V U e ![y₀, a 1]).toBlocks₁₂

noncomputable def schurCorrectionForm (T : (Fin 4 → Fin n → K) →ₘₗ[K] K)
    (V U : Matrix (Fin n) (Fin n) K) (e : Fin n ≃ Fin b ⊕ Fin c) (a : Fin 2 → Fin n → K)
    (h : Fin 4 → Fin n → K) : K :=
  (((h 2 ᵥ* V⁻¹) ∘ e.symm) ∘ Sum.inr) ⬝ᵥ
    (schurCorrectionMatrix T V U e a (h 0) (h 1) *ᵥ (((U⁻¹ *ᵥ h 3) ∘ e.symm) ∘ Sum.inr))

theorem dotProduct_mulVec_eq_schurCorrection (p q : Fin b ⊕ Fin c → K)
    (G G₀ G₁ : Matrix (Fin b ⊕ Fin c) (Fin b ⊕ Fin c) K) :
    p ⬝ᵥ (G *ᵥ q) = (p ∘ Sum.inl) ⬝ᵥ ((G *ᵥ q) ∘ Sum.inl) +
      (q ∘ Sum.inl) ⬝ᵥ ((p ∘ Sum.inr) ᵥ* G.toBlocks₂₁) +
      ((p ∘ Sum.inr) ᵥ* G₀.toBlocks₂₁) ⬝ᵥ (G₁.toBlocks₁₂ *ᵥ (q ∘ Sum.inr)) +
      ((p ∘ Sum.inr) ᵥ* G₁.toBlocks₂₁) ⬝ᵥ (G₀.toBlocks₁₂ *ᵥ (q ∘ Sum.inr)) +
      (p ∘ Sum.inr) ⬝ᵥ ((G.toBlocks₂₂ - G₀.toBlocks₂₁ * G₁.toBlocks₁₂ -
        G₁.toBlocks₂₁ * G₀.toBlocks₁₂) *ᵥ (q ∘ Sum.inr)) := by
  rw [dotProduct_mulVec_eq_blocks p q G, sub_mulVec, sub_mulVec, dotProduct_sub, dotProduct_sub,
    ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (p ∘ Sum.inr) G₀.toBlocks₂₁,
    dotProduct_mulVec (p ∘ Sum.inr) G₁.toBlocks₂₁, dotProduct_comm (q ∘ Sum.inl),
    dotProduct_mulVec (p ∘ Sum.inr) G.toBlocks₂₁]
  ring

theorem apply_eq_add_schurCorrectionForm (T : (Fin 4 → Fin n → K) →ₘₗ[K] K)
    {V U : Matrix (Fin n) (Fin n) K} (e : Fin n ≃ Fin b ⊕ Fin c) (hV : IsUnit V.det)
    (hU : IsUnit U.det) (a : Fin 2 → Fin n → K) (h : Fin 4 → Fin n → K) :
    T h = (((h 2 ᵥ* V⁻¹) ∘ e.symm) ∘ Sum.inl) ⬝ᵥ
        ((transformedFibreMatrix T V U e ![h 0, h 1] *ᵥ ((U⁻¹ *ᵥ h 3) ∘ e.symm)) ∘ Sum.inl) +
      (((U⁻¹ *ᵥ h 3) ∘ e.symm) ∘ Sum.inl) ⬝ᵥ
        ((((h 2 ᵥ* V⁻¹) ∘ e.symm) ∘ Sum.inr) ᵥ*
          (transformedFibreMatrix T V U e ![h 0, h 1]).toBlocks₂₁) +
      ((((h 2 ᵥ* V⁻¹) ∘ e.symm) ∘ Sum.inr) ᵥ*
          (transformedFibreMatrix T V U e ![h 0, a 1]).toBlocks₂₁) ⬝ᵥ
        ((transformedFibreMatrix T V U e ![a 0, h 1]).toBlocks₁₂ *ᵥ
          (((U⁻¹ *ᵥ h 3) ∘ e.symm) ∘ Sum.inr)) +
      ((((h 2 ᵥ* V⁻¹) ∘ e.symm) ∘ Sum.inr) ᵥ*
          (transformedFibreMatrix T V U e ![a 0, h 1]).toBlocks₂₁) ⬝ᵥ
        ((transformedFibreMatrix T V U e ![h 0, a 1]).toBlocks₁₂ *ᵥ
          (((U⁻¹ *ᵥ h 3) ∘ e.symm) ∘ Sum.inr)) +
      schurCorrectionForm T V U e a h := by
  have hh : h = ![h 0, h 1, h 2, h 3] := by
    funext l
    fin_cases l <;> rfl
  calc T h = T ![h 0, h 1, h 2, h 3] := congrArg T hh
    _ = _ := by
      rw [apply_eq_dotProduct_transformedFibreMatrix T e hV hU]
      exact dotProduct_mulVec_eq_schurCorrection _ _ _ _ _

theorem isMultilinearOn_schurCorrectionForm (T : (Fin 4 → Fin n → K) →ₘₗ[K] K)
    {V U : Matrix (Fin n) (Fin n) K} (e : Fin n ≃ Fin b ⊕ Fin c) (hV : IsUnit V.det)
    (hU : IsUnit U.det) (a : Fin 2 → Fin n → K) :
    IsMultilinearOn univ (schurCorrectionForm T V U e a) ∧
      Statements.PartitionRankLE (fun h => T h - schurCorrectionForm T V U e a h) (4 * b) := by
  have hp : ∀ α, IsMultilinearOn {2} fun h : Fin 4 → Fin n → K => ((h 2 ᵥ* V⁻¹) ∘ e.symm) α :=
    fun α => (isMultilinearOn_dotProduct_apply (2 : Fin 4) fun i => V⁻¹ i (e.symm α)).congr
      fun _ => rfl
  have hq : ∀ β, IsMultilinearOn {3} fun h : Fin 4 → Fin n → K => ((U⁻¹ *ᵥ h 3) ∘ e.symm) β :=
    fun β => (isMultilinearOn_dotProduct_apply (3 : Fin 4) (U⁻¹ (e.symm β))).congr fun _ =>
      dotProduct_comm _ _
  have hG : ∀ α β, IsMultilinearOn {0, 1} fun h : Fin 4 → Fin n → K =>
      transformedFibreMatrix T V U e ![h 0, h 1] α β := fun α β =>
    (isMultilinearOn_apply_zero_one T (V (e.symm α)) (Uᵀ (e.symm β))).congr fun h =>
      (transformedFibreMatrix_apply T V U e ![h 0, h 1] α β).symm
  have hG₀ : ∀ α β, IsMultilinearOn {0} fun h : Fin 4 → Fin n → K =>
      transformedFibreMatrix T V U e ![h 0, a 1] α β := fun α β =>
    (isMultilinearOn_apply_zero T (a 1) (V (e.symm α)) (Uᵀ (e.symm β))).congr fun h =>
      (transformedFibreMatrix_apply T V U e ![h 0, a 1] α β).symm
  have hG₁ : ∀ α β, IsMultilinearOn {1} fun h : Fin 4 → Fin n → K =>
      transformedFibreMatrix T V U e ![a 0, h 1] α β := fun α β =>
    (isMultilinearOn_apply_one T (a 0) (V (e.symm α)) (Uᵀ (e.symm β))).congr fun h =>
      (transformedFibreMatrix_apply T V U e ![a 0, h 1] α β).symm
  have hA₁ : ∀ _ : Fin b, ({2} : Finset (Fin 4)).Nonempty ∧ ({2} : Finset (Fin 4))ᶜ.Nonempty :=
    fun _ => ⟨by decide, by decide⟩
  have hA₂ : ∀ _ : Fin b, ({3} : Finset (Fin 4)).Nonempty ∧ ({3} : Finset (Fin 4))ᶜ.Nonempty :=
    fun _ => ⟨by decide, by decide⟩
  have hA₃ : ∀ _ : Fin b, ({2} ∪ {0} : Finset (Fin 4)).Nonempty ∧
      ({2} ∪ {0} : Finset (Fin 4))ᶜ.Nonempty := fun _ => ⟨by decide, by decide⟩
  have hA₄ : ∀ _ : Fin b, ({2} ∪ {1} : Finset (Fin 4)).Nonempty ∧
      ({2} ∪ {1} : Finset (Fin 4))ᶜ.Nonempty := fun _ => ⟨by decide, by decide⟩
  have hc₁ : ({2} : Finset (Fin 4))ᶜ = {0, 1} ∪ {3} := by decide
  have hc₂ : ({3} : Finset (Fin 4))ᶜ = {2} ∪ {0, 1} := by decide
  have hc₃ : ({2} ∪ {0} : Finset (Fin 4))ᶜ = {1} ∪ {3} := by decide
  have hc₄ : ({2} ∪ {1} : Finset (Fin 4))ᶜ = {0} ∪ {3} := by decide
  have ha₁ : ∀ k : Fin b, IsMultilinearOn {2} fun h : Fin 4 → Fin n → K =>
      ((h 2 ᵥ* V⁻¹) ∘ e.symm) (Sum.inl k) := fun k => hp _
  have hb₁ : ∀ k : Fin b, IsMultilinearOn ({2} : Finset (Fin 4))ᶜ fun h : Fin 4 → Fin n → K =>
      (transformedFibreMatrix T V U e ![h 0, h 1] *ᵥ ((U⁻¹ *ᵥ h 3) ∘ e.symm)) (Sum.inl k) :=
    fun k => by
      have h := IsMultilinearOn.sum univ fun β _ =>
        isMultilinearOn_mul (hG (Sum.inl k) β) (hq β) (by decide)
      rw [← hc₁] at h
      exact h.congr fun _ => rfl
  have ha₂ : ∀ k : Fin b, IsMultilinearOn {3} fun h : Fin 4 → Fin n → K =>
      ((U⁻¹ *ᵥ h 3) ∘ e.symm) (Sum.inl k) := fun k => hq _
  have hb₂ : ∀ k : Fin b, IsMultilinearOn ({3} : Finset (Fin 4))ᶜ fun h : Fin 4 → Fin n → K =>
      ((((h 2 ᵥ* V⁻¹) ∘ e.symm) ∘ Sum.inr) ᵥ*
        (transformedFibreMatrix T V U e ![h 0, h 1]).toBlocks₂₁) k := fun k => by
    have h := IsMultilinearOn.sum univ fun j _ =>
      isMultilinearOn_mul (hp (Sum.inr j)) (hG (Sum.inr j) (Sum.inl k)) (by decide)
    rw [← hc₂] at h
    exact h.congr fun _ => rfl
  have ha₃ : ∀ k : Fin b, IsMultilinearOn ({2} ∪ {0}) fun h : Fin 4 → Fin n → K =>
      ((((h 2 ᵥ* V⁻¹) ∘ e.symm) ∘ Sum.inr) ᵥ*
        (transformedFibreMatrix T V U e ![h 0, a 1]).toBlocks₂₁) k := fun k =>
    (IsMultilinearOn.sum univ fun j _ =>
      isMultilinearOn_mul (hp (Sum.inr j)) (hG₀ (Sum.inr j) (Sum.inl k)) (by decide)).congr
        fun _ => rfl
  have hb₃ : ∀ k : Fin b, IsMultilinearOn ({2} ∪ {0} : Finset (Fin 4))ᶜ fun h : Fin 4 → Fin n → K =>
      ((transformedFibreMatrix T V U e ![a 0, h 1]).toBlocks₁₂ *ᵥ
        (((U⁻¹ *ᵥ h 3) ∘ e.symm) ∘ Sum.inr)) k := fun k => by
    have h := IsMultilinearOn.sum univ fun l _ =>
      isMultilinearOn_mul (hG₁ (Sum.inl k) (Sum.inr l)) (hq (Sum.inr l)) (by decide)
    rw [← hc₃] at h
    exact h.congr fun _ => rfl
  have ha₄ : ∀ k : Fin b, IsMultilinearOn ({2} ∪ {1}) fun h : Fin 4 → Fin n → K =>
      ((((h 2 ᵥ* V⁻¹) ∘ e.symm) ∘ Sum.inr) ᵥ*
        (transformedFibreMatrix T V U e ![a 0, h 1]).toBlocks₂₁) k := fun k =>
    (IsMultilinearOn.sum univ fun j _ =>
      isMultilinearOn_mul (hp (Sum.inr j)) (hG₁ (Sum.inr j) (Sum.inl k)) (by decide)).congr
        fun _ => rfl
  have hb₄ : ∀ k : Fin b, IsMultilinearOn ({2} ∪ {1} : Finset (Fin 4))ᶜ fun h : Fin 4 → Fin n → K =>
      ((transformedFibreMatrix T V U e ![h 0, a 1]).toBlocks₁₂ *ᵥ
        (((U⁻¹ *ᵥ h 3) ∘ e.symm) ∘ Sum.inr)) k := fun k => by
    have h := IsMultilinearOn.sum univ fun l _ =>
      isMultilinearOn_mul (hG₀ (Sum.inl k) (Sum.inr l)) (hq (Sum.inr l)) (by decide)
    rw [← hc₄] at h
    exact h.congr fun _ => rfl
  have hT := isMultilinearOn_of_multilinearMap T
  have hS : IsMultilinearOn univ (schurCorrectionForm T V U e a) := by
    refine ((((hT.sub (isMultilinearOn_univ_sum_mul (fun _ : Fin b => {2}) _ _ ha₁ hb₁)).sub
      (isMultilinearOn_univ_sum_mul (fun _ : Fin b => {3}) _ _ ha₂ hb₂)).sub
      (isMultilinearOn_univ_sum_mul (fun _ : Fin b => {2} ∪ {0}) _ _ ha₃ hb₃)).sub
      (isMultilinearOn_univ_sum_mul (fun _ : Fin b => {2} ∪ {1}) _ _ ha₄ hb₄)).congr
        fun h => ?_
    have := apply_eq_add_schurCorrectionForm T e hV hU a h
    simp only [dotProduct, Function.comp_apply] at this ⊢
    linear_combination this
  refine ⟨hS, ?_⟩
  have h₁ := partitionRankLE_of_sum_mul (by norm_num) (fun _ : Fin b => {2}) _ _ hA₁ ha₁ hb₁
    fun _ => rfl
  have h₂ := partitionRankLE_of_sum_mul (by norm_num) (fun _ : Fin b => {3}) _ _ hA₂ ha₂ hb₂
    fun _ => rfl
  have h₃ := partitionRankLE_of_sum_mul (by norm_num) (fun _ : Fin b => {2} ∪ {0}) _ _ hA₃ ha₃
    hb₃ fun _ => rfl
  have h₄ := partitionRankLE_of_sum_mul (by norm_num) (fun _ : Fin b => {2} ∪ {1}) _ _ hA₄ ha₄
    hb₄ fun _ => rfl
  rw [Fintype.card_fin] at h₁ h₂ h₃ h₄
  have hsum := partitionRankLE_add (by norm_num)
    (partitionRankLE_add (by norm_num) (partitionRankLE_add (by norm_num) h₁ h₂) h₃) h₄
  refine partitionRankLE_mono (by norm_num) (partitionRankLE_congr hsum fun h => ?_) (by omega)
  have := apply_eq_add_schurCorrectionForm T e hV hU a h
  simp only [dotProduct, Function.comp_apply] at this ⊢
  linear_combination -this

theorem schurCorrectionForm_apply (T : (Fin 4 → Fin n → K) →ₘₗ[K] K)
    (V U : Matrix (Fin n) (Fin n) K) (e : Fin n ≃ Fin b ⊕ Fin c) (a : Fin 2 → Fin n → K)
    (y₀ y₁ z w : Fin n → K) :
    schurCorrectionForm T V U e a ![y₀, y₁, z, w] = (((z ᵥ* V⁻¹) ∘ e.symm) ∘ Sum.inr) ⬝ᵥ
      (schurCorrectionMatrix T V U e a y₀ y₁ *ᵥ (((U⁻¹ *ᵥ w) ∘ e.symm) ∘ Sum.inr)) :=
  rfl

theorem fibreMatrix_schurCorrection_eq (T : (Fin 4 → Fin n → K) →ₘₗ[K] K)
    (V U : Matrix (Fin n) (Fin n) K) (e : Fin n ≃ Fin b ⊕ Fin c) (a : Fin 2 → Fin n → K)
    (hS : IsMultilinearOn univ (schurCorrectionForm T V U e a)) (x : Fin 2 → Fin n → K) :
    fibreMatrix (B0055.toMultilinearMap _ hS) x =
      (of fun i j => V⁻¹ i (e.symm (Sum.inr j))) * schurCorrectionMatrix T V U e a (x 0) (x 1) *
        of fun l j => U⁻¹ (e.symm (Sum.inr l)) j := by
  ext i j
  rw [mul_mul_apply]
  change schurCorrectionForm T V U e a ![x 0, x 1, Pi.single i 1, Pi.single j 1] = _
  rw [schurCorrectionForm_apply, single_one_vecMul, mulVec_single_one]
  rfl

theorem rank_schurCorrectionMatrix_mul_le [Fintype K] (T : (Fin 4 → Fin n → K) →ₘₗ[K] K)
    (V U : Matrix (Fin n) (Fin n) K) (e : Fin n ≃ Fin b ⊕ Fin c) (a x : Fin 2 → Fin n → K)
    (ha : transformedFibreMatrix T V U e a = fromBlocks 1 0 0 0)
    (hrank : ∀ u v : K,
      (transformedFibreMatrix T V U e ![a 0 + u • x 0, a 1 + v • x 1]).rank ≤ b) :
    (schurCorrectionMatrix T V U e a (x 0) (x 1)).rank * (Fintype.card K - 2) ≤ 4 * b := by
  have hexp : ∀ (u v : K) (α β : Fin b ⊕ Fin c),
      transformedFibreMatrix T V U e ![a 0 + u • x 0, a 1 + v • x 1] α β =
        fromBlocks (1 : Matrix (Fin b) (Fin b) K) 0 0 0 α β +
          u * transformedFibreMatrix T V U e ![x 0, a 1] α β +
          v * transformedFibreMatrix T V U e ![a 0, x 1] α β +
          (u * v) * transformedFibreMatrix T V U e ![x 0, x 1] α β := fun u v α β => by
    rw [← ha]
    simp only [transformedFibreMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [apply_add_smul_left, apply_add_smul_right, apply_add_smul_right]
    ring
  have h := rank_two_parameter_mul_le
    (transformedFibreMatrix T V U e ![x 0, a 1]).toBlocks₁₁
    (transformedFibreMatrix T V U e ![a 0, x 1]).toBlocks₁₁
    (transformedFibreMatrix T V U e ![x 0, x 1]).toBlocks₁₁
    (transformedFibreMatrix T V U e ![x 0, a 1]).toBlocks₁₂
    (transformedFibreMatrix T V U e ![a 0, x 1]).toBlocks₁₂
    (transformedFibreMatrix T V U e ![x 0, x 1]).toBlocks₁₂
    (transformedFibreMatrix T V U e ![x 0, a 1]).toBlocks₂₁
    (transformedFibreMatrix T V U e ![a 0, x 1]).toBlocks₂₁
    (transformedFibreMatrix T V U e ![x 0, x 1]).toBlocks₂₁
    (transformedFibreMatrix T V U e ![x 0, a 1]).toBlocks₂₂
    (transformedFibreMatrix T V U e ![a 0, x 1]).toBlocks₂₂
    (transformedFibreMatrix T V U e ![x 0, x 1]).toBlocks₂₂ fun u v => by
      have he : fromBlocks
          (1 + u • (transformedFibreMatrix T V U e ![x 0, a 1]).toBlocks₁₁ +
            v • (transformedFibreMatrix T V U e ![a 0, x 1]).toBlocks₁₁ +
            (u * v) • (transformedFibreMatrix T V U e ![x 0, x 1]).toBlocks₁₁)
          (u • (transformedFibreMatrix T V U e ![x 0, a 1]).toBlocks₁₂ +
            v • (transformedFibreMatrix T V U e ![a 0, x 1]).toBlocks₁₂ +
            (u * v) • (transformedFibreMatrix T V U e ![x 0, x 1]).toBlocks₁₂)
          (u • (transformedFibreMatrix T V U e ![x 0, a 1]).toBlocks₂₁ +
            v • (transformedFibreMatrix T V U e ![a 0, x 1]).toBlocks₂₁ +
            (u * v) • (transformedFibreMatrix T V U e ![x 0, x 1]).toBlocks₂₁)
          (u • (transformedFibreMatrix T V U e ![x 0, a 1]).toBlocks₂₂ +
            v • (transformedFibreMatrix T V U e ![a 0, x 1]).toBlocks₂₂ +
            (u * v) • (transformedFibreMatrix T V U e ![x 0, x 1]).toBlocks₂₂) =
          transformedFibreMatrix T V U e ![a 0 + u • x 0, a 1 + v • x 1] := by
        ext (i | i) (j | j) <;>
          simp only [hexp, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
            fromBlocks_apply₂₂, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, toBlocks₁₁,
            toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, of_apply, Matrix.zero_apply] <;> ring
      rw [he, Fintype.card_fin]
      exact hrank u v
  rwa [Fintype.card_fin] at h

end Correction

section Refinement

variable {K W : Type} [Field K] [AddCommGroup W] [Module K W]

noncomputable def refinedSystem (Γ : MultilinearSystem K W 2) (a : Fin 2 → W) :
    MultilinearSystem K W 2 :=
  ofFintype (ι := Fin Γ.size × Fin 3)
    (fun p => ![Γ.support p.1, (Γ.support p.1).erase 0, (Γ.support p.1).erase 1] p.2)
    (fun p => ![Γ.form p.1, fun x => Γ.form p.1 (update x 0 (a 0)),
      fun x => Γ.form p.1 (update x 1 (a 1))] p.2)
    (fun p => by
      obtain ⟨j, t⟩ := p
      fin_cases t
      · exact Γ.isMultilinearOn j
      · exact isMultilinearOn_update_erase (Γ.isMultilinearOn j) 0 (a 0)
      · exact isMultilinearOn_update_erase (Γ.isMultilinearOn j) 1 (a 1))

theorem size_refinedSystem (Γ : MultilinearSystem K W 2) (a : Fin 2 → W) :
    (refinedSystem Γ a).size ≤ 3 * Γ.size := by
  simp only [refinedSystem, size_ofFintype, Fintype.card_prod, Fintype.card_fin]
  omega

theorem mem_variety_of_mem_refinedSystem {Γ : MultilinearSystem K W 2} {a x : Fin 2 → W}
    (ha : a ∈ Γ.variety) (hx : x ∈ (refinedSystem Γ a).variety) (u v : K) :
    ![a 0 + u • x 0, a 1 + v • x 1] ∈ Γ.variety := by
  rw [mem_variety]
  intro j
  have hx₀ : Γ.form j x = 0 := mem_variety_ofFintype.1 hx (j, 0)
  have hx₁ : Γ.form j (update x 0 (a 0)) = 0 := mem_variety_ofFintype.1 hx (j, 1)
  have hx₂ : Γ.form j (update x 1 (a 1)) = 0 := mem_variety_ofFintype.1 hx (j, 2)
  have hf := Γ.isMultilinearOn j
  have e₁ : update a 0 (x 0) = update x 1 (a 1) := by
    funext l
    fin_cases l <;> simp
  have e₂ : update a 1 (x 1) = update x 0 (a 0) := by
    funext l
    fin_cases l <;> simp
  have e₃ : update (update a 1 (x 1)) 0 (x 0) = x := by
    funext l
    fin_cases l <;> simp
  have s₁ : Γ.form j (update a 0 (a 0 + u • x 0)) = 0 :=
    form_update_add_smul_eq_zero hf a 0 (x 0) u (ha j) (by rw [e₁]; exact hx₂)
  have s₂ : Γ.form j (update (update a 1 (x 1)) 0 (a 0 + u • x 0)) = 0 := by
    have h := form_update_add_smul_eq_zero hf (update a 1 (x 1)) 0 (x 0) u (by rw [e₂]; exact hx₁)
      (by rw [e₃]; exact hx₀)
    rwa [update_of_ne (by decide : (0 : Fin 2) ≠ 1)] at h
  have s₃ := form_update_add_smul_eq_zero hf (update a 0 (a 0 + u • x 0)) 1 (x 1) v s₁ (by
    rw [update_comm (by decide : (0 : Fin 2) ≠ 1)]
    exact s₂)
  have e₄ : update (update a 0 (a 0 + u • x 0)) 1 (update a 0 (a 0 + u • x 0) 1 + v • x 1) =
      ![a 0 + u • x 0, a 1 + v • x 1] := by
    funext l
    fin_cases l <;> simp
  rw [e₄] at s₃
  exact s₃

theorem zero_mem_refinedSystem {Γ : MultilinearSystem K W 2} {a : Fin 2 → W}
    (ha : a ∈ Γ.variety) : (0 : Fin 2 → W) ∈ (refinedSystem Γ a).variety := by
  refine mem_variety_ofFintype.2 fun p => ?_
  obtain ⟨j, t⟩ := p
  have hf := Γ.isMultilinearOn j
  have e₀ : update (0 : Fin 2 → W) 0 (a 0) = update a 1 0 := by
    funext l
    fin_cases l <;> simp
  have e₁ : update (0 : Fin 2 → W) 1 (a 1) = update a 0 0 := by
    funext l
    fin_cases l <;> simp
  have e₂ : update (update a 0 0) 1 0 = (0 : Fin 2 → W) := by
    funext l
    fin_cases l <;> simp
  have hz : Γ.form j 0 = 0 := by
    rw [← e₂]
    exact form_update_zero_eq_zero hf _ 1 (form_update_zero_eq_zero hf a 0 (ha j))
  fin_cases t
  · exact hz
  · show Γ.form j (update 0 0 (a 0)) = 0
    rw [e₀]
    exact form_update_zero_eq_zero hf a 1 (ha j)
  · show Γ.form j (update 0 1 (a 1)) = 0
    rw [e₁]
    exact form_update_zero_eq_zero hf a 0 (ha j)

end Refinement

theorem cast_le_div_of_mul_le {r D q β : ℕ} (hrD : r ≤ D) (hD : D * (q - 2) ≤ 4 * β)
    (hq : 3 ≤ q) : (r : ℝ) ≤ 4 * β / (q - 2) := by
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  rw [le_div_iff₀ (by linarith)]
  have h1 : ((D * (q - 2) : ℕ) : ℝ) ≤ ((4 * β : ℕ) : ℝ) := by exact_mod_cast hD
  rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_mul] at h1
  push_cast at h1
  have h2 : (r : ℝ) ≤ D := by exact_mod_cast hrD
  have h3 := mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ q - 2)
  linarith

theorem exists_schurCorrection {K : Type} [Field K] [Fintype K] [DecidableEq K] {n : ℕ}
    (T : (Fin 4 → Fin n → K) →ₘₗ[K] K) (Γ : MultilinearSystem K (Fin n → K) 2) (β : ℕ)
    (hq : 3 ≤ Fintype.card K) (h0 : (0 : Fin 2 → Fin n → K) ∈ Γ.variety)
    (hrank : ∀ x ∈ Γ.variety, (fibreMatrix T x).rank ≤ β) :
    ∃ (Γ' : MultilinearSystem K (Fin n → K) 2) (S : (Fin 4 → Fin n → K) →ₘₗ[K] K),
      Γ'.size ≤ 3 * Γ.size ∧ (0 : Fin 2 → Fin n → K) ∈ Γ'.variety ∧
        Statements.PartitionRankLE ⇑(T - S) (4 * β) ∧
        ∀ x ∈ Γ'.variety, ((fibreMatrix S x).rank : ℝ) ≤ 4 * β / (Fintype.card K - 2) := by
  classical
  · obtain ⟨a, haS, hamax⟩ := exists_max_image (univ.filter fun x => x ∈ Γ.variety)
      (fun x => (fibreMatrix T x).rank) ⟨0, mem_filter.2 ⟨mem_univ _, h0⟩⟩
    have ha : a ∈ Γ.variety := (mem_filter.1 haS).2
    have hmax : ∀ x ∈ Γ.variety, (fibreMatrix T x).rank ≤ (fibreMatrix T a).rank :=
      fun x hx => hamax x (mem_filter.2 ⟨mem_univ _, hx⟩)
    obtain ⟨V, U, e, hV, hU, hVU⟩ := exists_rank_normal_form (fibreMatrix T a)
    have hV' : IsUnit V.det := (isUnit_iff_isUnit_det V).1 hV
    have hU' : IsUnit U.det := (isUnit_iff_isUnit_det U).1 hU
    have hGa : transformedFibreMatrix T V U e a = fromBlocks 1 0 0 0 := by
      rw [transformedFibreMatrix, hVU, submatrix_submatrix, Equiv.self_comp_symm,
        submatrix_id_id]
    obtain ⟨hS, hPR⟩ := isMultilinearOn_schurCorrectionForm T e hV' hU' a
    have hb : (fibreMatrix T a).rank ≤ β := hrank a ha
    refine ⟨refinedSystem Γ a, B0055.toMultilinearMap _ hS, size_refinedSystem Γ a,
      zero_mem_refinedSystem ha,
      partitionRankLE_mono (by norm_num) (partitionRankLE_congr hPR fun _ => rfl) (by omega),
      fun x hx => ?_⟩
    rw [fibreMatrix_schurCorrection_eq]
    have h₂ := rank_schurCorrectionMatrix_mul_le T V U e a x hGa fun u v =>
      (rank_transformedFibreMatrix_le T V U e _).trans
        (hmax _ (mem_variety_of_mem_refinedSystem ha hx u v))
    exact cast_le_div_of_mul_le ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))
      (h₂.trans (by omega)) hq

end B0138
