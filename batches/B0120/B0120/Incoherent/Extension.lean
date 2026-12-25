module

public import B0120.NoncommutativeRank
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

namespace B0120

open Module Matrix

section Blocks

variable (σ α : Type*) [Fintype σ] [Fintype α] [DecidableEq σ] [DecidableEq α]

def inlMatrix : Matrix (σ ⊕ α) σ ℂ := fromRows 1 0

def inrMatrix : Matrix (σ ⊕ α) α ℂ := fromRows 0 1

omit [DecidableEq α] in
theorem conjTranspose_inlMatrix_mul_inlMatrix : (inlMatrix σ α)ᴴ * inlMatrix σ α = 1 := by
  rw [inlMatrix, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
  simp

omit [DecidableEq σ] in
theorem conjTranspose_inrMatrix_mul_inrMatrix : (inrMatrix σ α)ᴴ * inrMatrix σ α = 1 := by
  rw [inrMatrix, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
  simp

theorem conjTranspose_inlMatrix_mul_inrMatrix : (inlMatrix σ α)ᴴ * inrMatrix σ α = 0 := by
  rw [inlMatrix, inrMatrix, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromCols_mul_fromRows]
  simp

theorem inlMatrix_mul_conjTranspose_add :
    inlMatrix σ α * (inlMatrix σ α)ᴴ + inrMatrix σ α * (inrMatrix σ α)ᴴ = 1 := by
  rw [inlMatrix, inrMatrix, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    conjTranspose_fromRows_eq_fromCols_conjTranspose, fromRows_mul_fromCols,
    fromRows_mul_fromCols, fromBlocks_add]
  simp

theorem inlMatrix_mulVec_add (v : σ ⊕ α → ℂ) :
    inlMatrix σ α *ᵥ ((inlMatrix σ α)ᴴ *ᵥ v) + inrMatrix σ α *ᵥ ((inrMatrix σ α)ᴴ *ᵥ v) = v := by
  rw [mulVec_mulVec, mulVec_mulVec, ← add_mulVec, inlMatrix_mul_conjTranspose_add, one_mulVec]

omit [DecidableEq α] in
theorem injective_mulVec_inlMatrix : Function.Injective (inlMatrix σ α).mulVecLin :=
  fun x y h => by
    have h2 := congrArg ((inlMatrix σ α)ᴴ *ᵥ ·) h
    simp only [mulVecLin_apply, mulVec_mulVec, conjTranspose_inlMatrix_mul_inlMatrix,
      one_mulVec] at h2
    exact h2

omit [DecidableEq σ] in
theorem injective_mulVec_inrMatrix : Function.Injective (inrMatrix σ α).mulVecLin :=
  fun x y h => by
    have h2 := congrArg ((inrMatrix σ α)ᴴ *ᵥ ·) h
    simp only [mulVecLin_apply, mulVec_mulVec, conjTranspose_inrMatrix_mul_inrMatrix,
      one_mulVec] at h2
    exact h2

omit [DecidableEq α] in
theorem finrank_range_inlMatrix :
    finrank ℂ ↥(LinearMap.range (inlMatrix σ α).mulVecLin) = Fintype.card σ := by
  rw [LinearMap.finrank_range_of_inj (injective_mulVec_inlMatrix σ α),
    Module.finrank_fintype_fun_eq_card]

omit [DecidableEq σ] in
theorem finrank_range_inrMatrix :
    finrank ℂ ↥(LinearMap.range (inrMatrix σ α).mulVecLin) = Fintype.card α := by
  rw [LinearMap.finrank_range_of_inj (injective_mulVec_inrMatrix σ α),
    Module.finrank_fintype_fun_eq_card]

end Blocks

theorem single_one_mulVec {τ α : Type*} [Fintype α] [DecidableEq τ] [DecidableEq α] (t : τ)
    (a : α) (x : α → ℂ) : (single t a (1 : ℂ)) *ᵥ x = x a • Pi.single t 1 := by
  ext t'
  by_cases h : t' = t
  · subst h
    simp [mulVec, dotProduct, single_apply]
  · simp [mulVec, dotProduct, h, Ne.symm h]

theorem range_mulVecLin_le_of_forall {m q : Type*} [Fintype q] [DecidableEq q]
    (A : Matrix m q ℂ) (W : Submodule ℂ (m → ℂ)) (h : ∀ t, A *ᵥ Pi.single t 1 ∈ W) :
    LinearMap.range A.mulVecLin ≤ W := by
  rw [range_mulVecLin, Submodule.span_le]
  rintro _ ⟨t, rfl⟩
  have h1 := h t
  rwa [mulVec_single_one] at h1

section Extension

variable {I σ α τ β : Type*} [Fintype I] [Fintype σ] [Fintype α] [Fintype τ] [Fintype β]
  [DecidableEq σ] [DecidableEq α] [DecidableEq τ] [DecidableEq β]

noncomputable def squareExtension (M : I → Matrix τ σ ℂ) :
    I ⊕ (α × τ) ⊕ (β × σ) → Matrix (τ ⊕ β) (σ ⊕ α) ℂ
  | Sum.inl i => inlMatrix τ β * M i * (inlMatrix σ α)ᴴ
  | Sum.inr (Sum.inl x) => inlMatrix τ β * single x.2 x.1 (1 : ℂ) * (inrMatrix σ α)ᴴ
  | Sum.inr (Sum.inr x) => inrMatrix τ β * single x.1 x.2 (1 : ℂ) * (inlMatrix σ α)ᴴ

def sourceProjection (I σ α τ β : Type*) [Fintype σ] [Fintype α] [DecidableEq σ]
    [DecidableEq α] : I ⊕ (α × τ) ⊕ (β × σ) → Matrix (σ ⊕ α) (σ ⊕ α) ℂ
  | Sum.inl _ => inlMatrix σ α * (inlMatrix σ α)ᴴ
  | Sum.inr (Sum.inl _) => inrMatrix σ α * (inrMatrix σ α)ᴴ
  | Sum.inr (Sum.inr _) => inlMatrix σ α * (inlMatrix σ α)ᴴ

omit [Fintype I] in
theorem squareExtension_mul_conjTranspose (M : I → Matrix τ σ ℂ)
    (j : I ⊕ (α × τ) ⊕ (β × σ)) :
    squareExtension M j * (sourceProjection I σ α τ β j)ᴴ = squareExtension M j := by
  rcases j with i | x | x
  · simp only [squareExtension, sourceProjection, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (inlMatrix σ α)ᴴ, conjTranspose_inlMatrix_mul_inlMatrix,
      Matrix.one_mul]
  · simp only [squareExtension, sourceProjection, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (inrMatrix σ α)ᴴ, conjTranspose_inrMatrix_mul_inrMatrix,
      Matrix.one_mul]
  · simp only [squareExtension, sourceProjection, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (inlMatrix σ α)ᴴ, conjTranspose_inlMatrix_mul_inlMatrix,
      Matrix.one_mul]

theorem finrank_le_finrank_iSup_squareExtension (M : I → Matrix τ σ ℂ) {ν : ℕ}
    (hν : ∀ U : Submodule ℂ (σ → ℂ),
      ν + finrank ℂ U ≤ Fintype.card σ + finrank ℂ ↥(⨆ i, U.map (M i).mulVecLin))
    (hα : Fintype.card α + ν = Fintype.card τ) (hβ : Fintype.card β + ν = Fintype.card σ)
    (U : Submodule ℂ (σ ⊕ α → ℂ)) :
    finrank ℂ U ≤
      finrank ℂ ↥(⨆ j, U.map (squareExtension (α := α) (β := β) M j).mulVecLin) := by
  set W := ⨆ j, U.map (squareExtension (α := α) (β := β) M j).mulVecLin
  have hW : ∀ j, ∀ u ∈ U, squareExtension (α := α) (β := β) M j *ᵥ u ∈ W := fun j u hu =>
    Submodule.mem_iSup_of_mem j (Submodule.mem_map_of_mem hu)
  have k1 : ∀ (x : α × τ) (u : σ ⊕ α → ℂ),
      squareExtension (β := β) M (Sum.inr (Sum.inl x)) *ᵥ u =
        ((inrMatrix σ α)ᴴ *ᵥ u) x.1 • (inlMatrix τ β *ᵥ Pi.single x.2 1) := fun x u => by
    simp only [squareExtension]
    rw [← mulVec_mulVec, ← mulVec_mulVec, single_one_mulVec, mulVec_smul]
  have k2 : ∀ (x : β × σ) (u : σ ⊕ α → ℂ),
      squareExtension (α := α) M (Sum.inr (Sum.inr x)) *ᵥ u =
        ((inlMatrix σ α)ᴴ *ᵥ u) x.2 • (inrMatrix τ β *ᵥ Pi.single x.1 1) := fun x u => by
    simp only [squareExtension]
    rw [← mulVec_mulVec, ← mulVec_mulVec, single_one_mulVec, mulVec_smul]
  have hAW : ∀ u ∈ U, (inrMatrix σ α)ᴴ *ᵥ u ≠ 0 →
      LinearMap.range (inlMatrix τ β).mulVecLin ≤ W := by
    intro u hu hne
    obtain ⟨a, ha⟩ : ∃ a, ((inrMatrix σ α)ᴴ *ᵥ u) a ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (funext h)
    refine range_mulVecLin_le_of_forall _ _ fun t => ?_
    have h1 := hW (Sum.inr (Sum.inl (a, t))) u hu
    rw [k1] at h1
    exact (Submodule.smul_mem_iff W ha).1 h1
  have hBW : ∀ u ∈ U, (inlMatrix σ α)ᴴ *ᵥ u ≠ 0 →
      LinearMap.range (inrMatrix τ β).mulVecLin ≤ W := by
    intro u hu hne
    obtain ⟨s, hs⟩ : ∃ s, ((inlMatrix σ α)ᴴ *ᵥ u) s ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (funext h)
    refine range_mulVecLin_le_of_forall _ _ fun b => ?_
    have h1 := hW (Sum.inr (Sum.inr (b, s))) u hu
    rw [k2] at h1
    exact (Submodule.smul_mem_iff W hs).1 h1
  have hcardU : finrank ℂ U ≤ Fintype.card σ + Fintype.card α := by
    have h := Submodule.finrank_le U
    rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_sum] at h
  by_cases hA : ∃ u ∈ U, (inrMatrix σ α)ᴴ *ᵥ u ≠ 0
  · obtain ⟨u, hu, hne⟩ := hA
    have h1 := Submodule.finrank_mono (hAW u hu hne)
    rw [finrank_range_inlMatrix] at h1
    by_cases hB : ∃ u ∈ U, (inlMatrix σ α)ᴴ *ᵥ u ≠ 0
    · obtain ⟨u', hu', hne'⟩ := hB
      have htop : W = ⊤ := by
        refine eq_top_iff.2 fun y _ => ?_
        rw [← inlMatrix_mulVec_add τ β y]
        exact W.add_mem (hAW u hu hne ⟨_, rfl⟩) (hBW u' hu' hne' ⟨_, rfl⟩)
      rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_sum]
      omega
    · push Not at hB
      have hinj : Function.Injective ((inrMatrix σ α)ᴴ.mulVecLin ∘ₗ U.subtype) := by
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro u hu0
        have e := inlMatrix_mulVec_add σ α u
        rw [hB u u.2] at e
        have hu1 : (inrMatrix σ α)ᴴ *ᵥ (u : σ ⊕ α → ℂ) = 0 := hu0
        rw [hu1, mulVec_zero, mulVec_zero, add_zero] at e
        exact Subtype.ext e.symm
      have h2 := LinearMap.finrank_le_finrank_of_injective hinj
      rw [Module.finrank_fintype_fun_eq_card] at h2
      omega
  · push Not at hA
    by_cases hB : ∃ u ∈ U, (inlMatrix σ α)ᴴ *ᵥ u ≠ 0
    · obtain ⟨u', hu', hne'⟩ := hB
      set U₀ := U.map (inlMatrix σ α)ᴴ.mulVecLin
      have hinj : Function.Injective ((inlMatrix σ α)ᴴ.mulVecLin ∘ₗ U.subtype) := by
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro u hu0
        have e := inlMatrix_mulVec_add σ α u
        rw [hA u u.2] at e
        have hu1 : (inlMatrix σ α)ᴴ *ᵥ (u : σ ⊕ α → ℂ) = 0 := hu0
        rw [hu1, mulVec_zero, mulVec_zero, add_zero] at e
        exact Subtype.ext e.symm
      have hU₀ : finrank ℂ U₀ = finrank ℂ U := by
        have h := LinearMap.finrank_range_of_inj hinj
        rwa [LinearMap.range_comp, Submodule.range_subtype] at h
      set V := ⨆ i, U₀.map (M i).mulVecLin
      have hV : V.map (inlMatrix τ β).mulVecLin ≤ W := by
        rw [Submodule.map_iSup]
        refine iSup_le fun i => ?_
        rintro _ ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
        have h := hW (Sum.inl i) u hu
        simp only [squareExtension, ← mulVec_mulVec] at h
        exact h
      have hdisj : V.map (inlMatrix τ β).mulVecLin ⊓
          LinearMap.range (inrMatrix τ β).mulVecLin = ⊥ := by
        rw [Submodule.eq_bot_iff]
        rintro y ⟨⟨v, -, rfl⟩, ⟨w, hw⟩⟩
        have h := congrArg ((inlMatrix τ β)ᴴ *ᵥ ·) hw
        simp only [mulVecLin_apply, mulVec_mulVec, conjTranspose_inlMatrix_mul_inlMatrix,
          conjTranspose_inlMatrix_mul_inrMatrix, zero_mulVec, one_mulVec] at h
        simp only [mulVecLin_apply, ← h, mulVec_zero]
      have hVmap : finrank ℂ ↥(V.map (inlMatrix τ β).mulVecLin) = finrank ℂ V :=
        (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _
          (injective_mulVec_inlMatrix τ β) V)).symm
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq (V.map (inlMatrix τ β).mulVecLin)
        (LinearMap.range (inrMatrix τ β).mulVecLin)
      rw [hdisj, finrank_bot, add_zero, hVmap, finrank_range_inrMatrix] at hsup
      have hle := Submodule.finrank_mono (sup_le hV (hBW u' hu' hne'))
      have h0 : ν + finrank ℂ U₀ ≤ Fintype.card σ + finrank ℂ V := hν U₀
      omega
    · push Not at hB
      have hbot : U = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro u hu
        have e := inlMatrix_mulVec_add σ α u
        rw [hA u hu, hB u hu, mulVec_zero, mulVec_zero, add_zero] at e
        exact e.symm
      rw [hbot, finrank_bot]
      exact Nat.zero_le _

end Extension

end B0120
