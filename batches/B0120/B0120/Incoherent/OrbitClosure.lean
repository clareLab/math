module

public import B0120.Incoherent.TraceBounds
public import B0120.Incoherent.Extension
public import B0120.Incoherent.Semicontinuity

@[expose] public section

namespace B0120

open Module Matrix

theorem rank_le_of_mem_closure {Z a b : Type*} [TopologicalSpace Z] [Fintype a] [Fintype b]
    {O : Set Z} {f : Z → Matrix a b ℂ} (hf : Continuous f) {r : ℕ}
    (h : ∀ z ∈ O, (f z).rank ≤ r) {z : Z} (hz : z ∈ closure O) : (f z).rank ≤ r :=
  closure_minimal (t := f ⁻¹' {A | A.rank ≤ r}) h ((isClosed_setOf_rank_le r).preimage hf) hz

section Continuity

variable {J ι κ n p q r : Type*} [Fintype ι] [Fintype κ] [Fintype p] [Fintype r]

omit [Fintype r] in
theorem continuous_sum_fst_mul_conjTranspose (e : ι → J) :
    Continuous fun z : (J → Matrix n p ℂ) × (J → Matrix q r ℂ) =>
      ∑ j, z.1 (e j) * (z.1 (e j))ᴴ := by
  have h : ∀ j, Continuous fun z : (J → Matrix n p ℂ) × (J → Matrix q r ℂ) => z.1 (e j) :=
    fun j => (continuous_apply _).comp continuous_fst
  exact continuous_finsetSum _ fun j _ => (h j).matrix_mul (h j).matrix_conjTranspose

omit [Fintype p] in
theorem continuous_sum_snd_mul_conjTranspose (e : ι → J) :
    Continuous fun z : (J → Matrix n p ℂ) × (J → Matrix q r ℂ) =>
      ∑ j, z.2 (e j) * (z.2 (e j))ᴴ := by
  have h : ∀ j, Continuous fun z : (J → Matrix n p ℂ) × (J → Matrix q r ℂ) => z.2 (e j) :=
    fun j => (continuous_apply _).comp continuous_snd
  exact continuous_finsetSum _ fun j _ => (h j).matrix_mul (h j).matrix_conjTranspose

omit [Fintype r] in
theorem continuous_add_sum_fst_mul_conjTranspose (e : ι → J) (e' : κ → J) :
    Continuous fun z : (J → Matrix n p ℂ) × (J → Matrix q r ℂ) =>
      ∑ j, z.1 (e j) * (z.1 (e j))ᴴ + ∑ j, z.1 (e' j) * (z.1 (e' j))ᴴ :=
  (continuous_sum_fst_mul_conjTranspose e).add (continuous_sum_fst_mul_conjTranspose e')

omit [Fintype p] in
theorem continuous_add_sum_snd_mul_conjTranspose (e : ι → J) (e' : κ → J) :
    Continuous fun z : (J → Matrix n p ℂ) × (J → Matrix q r ℂ) =>
      ∑ j, z.2 (e j) * (z.2 (e j))ᴴ + ∑ j, z.2 (e' j) * (z.2 (e' j))ᴴ :=
  (continuous_sum_snd_mul_conjTranspose e).add (continuous_sum_snd_mul_conjTranspose e')

theorem continuous_sum_smul_mul_conjTranspose (e : ι → J) (c : ι → ℂ) :
    Continuous fun z : (J → Matrix n p ℂ) × (J → Matrix q p ℂ) =>
      ∑ i, c i • (z.1 (e i) * (z.2 (e i))ᴴ) := by
  have h1 : ∀ i, Continuous fun z : (J → Matrix n p ℂ) × (J → Matrix q p ℂ) => z.1 (e i) :=
    fun i => (continuous_apply _).comp continuous_fst
  have h2 : ∀ i, Continuous fun z : (J → Matrix n p ℂ) × (J → Matrix q p ℂ) => z.2 (e i) :=
    fun i => (continuous_apply _).comp continuous_snd
  exact continuous_finsetSum _ fun i _ =>
    ((h1 i).matrix_mul (h2 i).matrix_conjTranspose).const_smul (c i)

end Continuity

variable {I σ α τ β : Type*} [Fintype I] [Fintype σ] [Fintype α] [Fintype τ] [Fintype β]
  [DecidableEq σ] [DecidableEq α] [DecidableEq τ] [DecidableEq β]

omit [Fintype I] in
theorem mul_conjTranspose_scalingAction (M : I → Matrix τ σ ℂ) (L : Matrix (τ ⊕ β) (τ ⊕ β) ℂ)
    (R : Matrix (σ ⊕ α) (σ ⊕ α) ℂ) (T : I ⊕ (α × τ) ⊕ (β × σ) → Matrix (σ ⊕ α) (σ ⊕ α) ℂ)
    (hT : ∀ j, IsUnit (T j).det) (j : I ⊕ (α × τ) ⊕ (β × σ)) :
    (scalingAction L R T (squareExtension M, sourceProjection I σ α τ β)).1 j *
      ((scalingAction L R T (squareExtension M, sourceProjection I σ α τ β)).2 j)ᴴ =
      L * squareExtension M j * Rᴴ := by
  simp only [scalingAction, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (T j) (T j)⁻¹, mul_nonsing_inv _ (hT j), Matrix.one_mul,
    ← Matrix.mul_assoc (squareExtension M j), squareExtension_mul_conjTranspose]

theorem rank_sum_smul_le_of_mem_closure (M : I → Matrix τ σ ℂ)
    {z : (I ⊕ (α × τ) ⊕ (β × σ) → Matrix (τ ⊕ β) (σ ⊕ α) ℂ) ×
      (I ⊕ (α × τ) ⊕ (β × σ) → Matrix (σ ⊕ α) (σ ⊕ α) ℂ)}
    (hz : z ∈ closure (scalingOrbit (squareExtension M) (sourceProjection I σ α τ β)))
    (c : I → ℂ) :
    (∑ i, c i • (z.1 (Sum.inl i) * (z.2 (Sum.inl i))ᴴ)).rank ≤ (∑ i, c i • M i).rank := by
  refine rank_le_of_mem_closure (continuous_sum_smul_mul_conjTranspose Sum.inl c) ?_ hz
  rintro _ ⟨L, R, T, -, -, hT, rfl⟩
  simp only [mul_conjTranspose_scalingAction M L R T hT]
  have e : ∑ i, c i • (L * squareExtension (α := α) (β := β) M (Sum.inl i) * Rᴴ) =
      L * inlMatrix τ β * (∑ i, c i • M i) * ((inlMatrix σ α)ᴴ * Rᴴ) := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
    simp only [squareExtension, Matrix.mul_assoc]
  rw [e]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem rank_le_card_of_mem_closure (M : I → Matrix τ σ ℂ)
    {z : (I ⊕ (α × τ) ⊕ (β × σ) → Matrix (τ ⊕ β) (σ ⊕ α) ℂ) ×
      (I ⊕ (α × τ) ⊕ (β × σ) → Matrix (σ ⊕ α) (σ ⊕ α) ℂ)}
    (hz : z ∈ closure (scalingOrbit (squareExtension M) (sourceProjection I σ α τ β))) :
    (∑ x : α × τ, z.2 (Sum.inr (Sum.inl x)) * (z.2 (Sum.inr (Sum.inl x)))ᴴ).rank ≤
        Fintype.card α ∧
      (∑ i, z.2 (Sum.inl i) * (z.2 (Sum.inl i))ᴴ +
        ∑ x : β × σ, z.2 (Sum.inr (Sum.inr x)) * (z.2 (Sum.inr (Sum.inr x)))ᴴ).rank ≤
        Fintype.card σ ∧
      (∑ x : β × σ, z.1 (Sum.inr (Sum.inr x)) * (z.1 (Sum.inr (Sum.inr x)))ᴴ).rank ≤
        Fintype.card β ∧
      (∑ i, z.1 (Sum.inl i) * (z.1 (Sum.inl i))ᴴ +
        ∑ x : α × τ, z.1 (Sum.inr (Sum.inl x)) * (z.1 (Sum.inr (Sum.inl x)))ᴴ).rank ≤
        Fintype.card τ := by
  refine ⟨rank_le_of_mem_closure
      (continuous_sum_snd_mul_conjTranspose fun x : α × τ => Sum.inr (Sum.inl x)) ?_ hz,
    rank_le_of_mem_closure (continuous_add_sum_snd_mul_conjTranspose Sum.inl
      fun x : β × σ => Sum.inr (Sum.inr x)) ?_ hz,
    rank_le_of_mem_closure
      (continuous_sum_fst_mul_conjTranspose fun x : β × σ => Sum.inr (Sum.inr x)) ?_ hz,
    rank_le_of_mem_closure (continuous_add_sum_fst_mul_conjTranspose Sum.inl
      fun x : α × τ => Sum.inr (Sum.inl x)) ?_ hz⟩
  · rintro _ ⟨L, R, T, -, -, -, rfl⟩
    refine rank_sum_mul_conjTranspose_le _ (R * inrMatrix σ α)
      (fun x => (inrMatrix σ α)ᴴ * (T (Sum.inr (Sum.inl x)))⁻¹ᴴ) fun x => ?_
    simp only [scalingAction, sourceProjection, Matrix.mul_assoc]
  · rintro _ ⟨L, R, T, -, -, -, rfl⟩
    refine rank_add_sum_mul_conjTranspose_le _ _ (R * inlMatrix σ α)
      (fun i => (inlMatrix σ α)ᴴ * (T (Sum.inl i))⁻¹ᴴ)
      (fun x => (inlMatrix σ α)ᴴ * (T (Sum.inr (Sum.inr x)))⁻¹ᴴ) (fun i => ?_) fun x => ?_
    · simp only [scalingAction, sourceProjection, Matrix.mul_assoc]
    · simp only [scalingAction, sourceProjection, Matrix.mul_assoc]
  · rintro _ ⟨L, R, T, -, -, -, rfl⟩
    refine rank_sum_mul_conjTranspose_le _ (L * inrMatrix τ β)
      (fun x => single x.1 x.2 (1 : ℂ) * (inlMatrix σ α)ᴴ * T (Sum.inr (Sum.inr x)))
      fun x => ?_
    simp only [scalingAction, squareExtension, Matrix.mul_assoc]
  · rintro _ ⟨L, R, T, -, -, -, rfl⟩
    refine rank_add_sum_mul_conjTranspose_le _ _ (L * inlMatrix τ β)
      (fun i => M i * (inlMatrix σ α)ᴴ * T (Sum.inl i))
      (fun x => single x.2 x.1 (1 : ℂ) * (inrMatrix σ α)ᴴ * T (Sum.inr (Sum.inl x)))
      (fun i => ?_) fun x => ?_
    · simp only [scalingAction, squareExtension, Matrix.mul_assoc]
    · simp only [scalingAction, squareExtension, Matrix.mul_assoc]

end B0120
