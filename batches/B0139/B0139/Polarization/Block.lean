module

public import B0139.Polarization.Source

@[expose] public section

namespace B0139

open Finset Real Matrix B0061

section Equivs

variable {α κ ι B : Type*} [Fintype α] [Fintype κ] [Fintype ι] [DecidableEq ι]

def blockEquiv (e : α × κ ≃ ι) (B : Type*) : (α → κ → B) ≃ (ι → B) where
  toFun η i := η (e.symm i).1 (e.symm i).2
  invFun ω a x := ω (e (a, x))
  left_inv η := by
    funext a x
    simp
  right_inv ω := by
    funext i
    simp

omit [Fintype α] [Fintype κ] [Fintype ι] [DecidableEq ι] in
theorem blockEquiv_apply (e : α × κ ≃ ι) (η : α → κ → B) (a : α) (x : κ) :
    blockEquiv e B η (e (a, x)) = η a x := by
  simp [blockEquiv]

omit [DecidableEq ι] in
theorem prodLaw_blockEquiv [DecidableEq α] [DecidableEq κ] (e : α × κ ≃ ι) (μ : B → ℝ)
    (η : α → κ → B) :
    prodLaw (fun _ : ι => μ) (blockEquiv e B η) =
      prodLaw (fun _ : α => prodLaw (fun _ : κ => μ)) η := by
  unfold prodLaw
  rw [← Fintype.prod_prod_type' (fun a x => μ (η a x))]
  exact (Fintype.prod_equiv e (fun z => μ (η z.1 z.2)) _ fun z => by simp [blockEquiv]).symm

def permEquiv (σ : ι ≃ ι) (B : Type*) : (ι → B) ≃ (ι → B) where
  toFun ω i := ω (σ.symm i)
  invFun ω i := ω (σ i)
  left_inv ω := by
    funext i
    simp
  right_inv ω := by
    funext i
    simp

omit [DecidableEq ι] in
theorem prodLaw_permEquiv (σ : ι ≃ ι) (μ : B → ℝ) (ω : ι → B) :
    prodLaw (fun _ : ι => μ) (permEquiv σ B ω) = prodLaw (fun _ : ι => μ) ω := by
  unfold prodLaw
  exact Fintype.prod_equiv σ.symm _ _ fun i => rfl

end Equivs

section Block

variable {p : ℕ} [Fact p.Prime] {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]
  {α κ ι : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ] [Fintype ι]
  [DecidableEq ι]

omit [Fintype 𝒴] [DecidableEq 𝒴] [DecidableEq α] [DecidableEq κ] [DecidableEq ι] in
theorem mulVec_blockEquiv {A : Matrix α α (ZMod p)} {Q : Matrix κ κ (ZMod p)}
    {C : Matrix ι ι (ZMod p)} (e : α × κ ≃ ι)
    (hC : ∀ i j, C (e i) (e j) = A i.1 j.1 * Q i.2 j.2) (η : α → κ → ZMod p × 𝒴) (a : α)
    (x : κ) :
    (C *ᵥ fun i => (blockEquiv e _ η i).1) (e (a, x)) =
      ∑ b, A a b * (Q *ᵥ fun y => (η b y).1) x := by
  simp only [mulVec, dotProduct]
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [hC, blockEquiv_apply]
  ring

theorem sideEntropy_block {μ : ZMod p × 𝒴 → ℝ} (hμ : IsLaw μ) {A : Matrix α α (ZMod p)}
    (hA : IsUnit A) {Q : Matrix κ κ (ZMod p)} {C : Matrix ι ι (ZMod p)} (e : α × κ ≃ ι)
    (hC : ∀ i j, C (e i) (e j) = A i.1 j.1 * Q i.2 j.2) (S' : Finset κ) :
    sideEntropy μ C ((univ ×ˢ S').map e.toEmbedding) = Fintype.card α * sideEntropy μ Q S' := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 hA
  have hinj : ∀ v w : α → ZMod p, A *ᵥ v = A *ᵥ w → v = w := fun v w h => by
    have := congrArg (fun u => A⁻¹ *ᵥ u) h
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet] using this
  unfold sideEntropy setEntropy
  have h1 := entropyNats_comp_equiv (blockEquiv e (ZMod p × 𝒴)) (prodLaw fun _ : ι => μ)
    (fun ω => fun i : ↥((((univ : Finset α) ×ˢ S').map e.toEmbedding).disjSum univ) =>
      sourceFamily C ω i.1)
  rw [← h1, funext (prodLaw_blockEquiv e μ)]
  set r : (κ → ZMod p × 𝒴) → ↥(S'.disjSum (univ : Finset κ)) → ZMod p ⊕ 𝒴 :=
    fun ω i => sourceFamily Q ω i
  rw [entropyNats_congr _ (g := fun η a => r (η a)) fun η η' => ?_,
    entropyNats_prodLaw (fun _ => isLaw_prodLaw fun _ => hμ), sum_const, card_univ,
    nsmul_eq_mul]
  rw [restrict_eq_iff, funext_iff]
  simp only [r, restrict_eq_iff]
  constructor
  · intro h a i hi
    rcases i with x | x
    · simp only [inl_mem_disjSum] at hi
      have hv : (fun b => (Q *ᵥ fun y => (η b y).1) x) = fun b => (Q *ᵥ fun y => (η' b y).1) x :=
        hinj _ _ (funext fun a' => by
          have := h (Sum.inl (e (a', x))) (by simp [hi])
          simp only [sourceFamily_inl, Sum.inl.injEq, mulVec_blockEquiv e hC] at this
          simpa [mulVec, dotProduct] using this)
      simp only [sourceFamily_inl]
      rw [congrFun hv a]
    · have := h (Sum.inr (e (a, x))) (by simp)
      simp only [sourceFamily_inr, Sum.inr.injEq, blockEquiv_apply] at this
      simp only [sourceFamily_inr, this]
  · intro h i hi
    rcases i with i | i
    · simp only [inl_mem_disjSum, mem_map, mem_product, mem_univ, true_and,
        Equiv.coe_toEmbedding] at hi
      obtain ⟨⟨a, x⟩, hx, rfl⟩ := hi
      simp only [sourceFamily_inl, mulVec_blockEquiv e hC]
      congr 1
      refine sum_congr rfl fun b _ => ?_
      have := h b (Sum.inl x) (by simp [hx])
      simp only [sourceFamily_inl, Sum.inl.injEq] at this
      rw [this]
    · obtain ⟨⟨a, x⟩, rfl⟩ := e.surjective i
      have := h a (Sum.inr x) (by simp)
      simp only [sourceFamily_inr, Sum.inr.injEq] at this
      simp only [sourceFamily_inr, blockEquiv_apply, this]

theorem outputEntropy_block {μ : ZMod p × 𝒴 → ℝ} (hμ : IsLaw μ) {A : Matrix α α (ZMod p)}
    (hA : IsUnit A) {Q : Matrix κ κ (ZMod p)} {C : Matrix ι ι (ZMod p)} (e : α × κ ≃ ι)
    (hC : ∀ i j, C (e i) (e j) = A i.1 j.1 * Q i.2 j.2) (S' : Finset κ) :
    outputEntropy μ C ((univ ×ˢ S').map e.toEmbedding) =
      Fintype.card α * outputEntropy μ Q S' := by
  have h0 := sideEntropy_block hμ hA e hC ∅
  rw [product_empty, map_empty] at h0
  unfold outputEntropy
  rw [sideEntropy_block hμ hA e hC S', h0]
  ring

theorem sideEntropy_perm (μ : ZMod p × 𝒴 → ℝ) {C : Matrix ι ι (ZMod p)} (σ : ι ≃ ι)
    (hσ : ∀ i j, C (σ i) (σ j) = C i j) (S : Finset ι) :
    sideEntropy μ C (S.map σ.toEmbedding) = sideEntropy μ C S := by
  unfold sideEntropy setEntropy
  have h1 := entropyNats_comp_equiv (permEquiv σ (ZMod p × 𝒴)) (prodLaw fun _ : ι => μ)
    (fun ω => fun i : ↥((S.map σ.toEmbedding).disjSum (univ : Finset ι)) => sourceFamily C ω i.1)
  rw [← h1, funext (prodLaw_permEquiv σ μ)]
  have hZ : ∀ (ω : ι → ZMod p × 𝒴) (x : ι),
      (C *ᵥ fun i => (permEquiv σ (ZMod p × 𝒴) ω i).1) (σ x) = (C *ᵥ fun i => (ω i).1) x := by
    intro ω x
    simp only [mulVec, dotProduct, permEquiv, Equiv.coe_fn_mk]
    rw [← Equiv.sum_comp σ]
    refine sum_congr rfl fun j _ => ?_
    rw [hσ, Equiv.symm_apply_apply]
  refine entropyNats_congr _ fun ω ω' => ?_
  rw [restrict_eq_iff, restrict_eq_iff]
  constructor
  · intro h i hi
    rcases i with x | x
    · have := h (Sum.inl (σ x)) (by simpa using hi)
      simpa only [sourceFamily_inl, hZ] using this
    · have := h (Sum.inr (σ x)) (by simp)
      simpa [sourceFamily_inr, permEquiv] using this
  · intro h i hi
    rcases i with i | i
    · simp only [inl_mem_disjSum, mem_map, Equiv.coe_toEmbedding] at hi
      obtain ⟨x, hx, rfl⟩ := hi
      have := h (Sum.inl x) (by simpa using hx)
      simpa only [sourceFamily_inl, hZ] using this
    · have := h (Sum.inr (σ.symm i)) (by simp)
      simpa [sourceFamily_inr, permEquiv] using this

end Block

end B0139
