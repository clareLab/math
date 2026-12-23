module

public import HNS.Prune
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Tactic.Push

/-!
# Completing the generators to permutations of a core

A permutation `τ` of the ambient set restricts, after an arbitrary completion, to
a permutation of a finite subset `K` that agrees with `τ` wherever `τ` stays in
`K`.  If `K` expands using only its internal edges, then the completed family
expands in the two-sided form `h · min(|A|, |K| - |A|) ≤ bdry A`.
-/

@[expose] public section

namespace HNS

open Finset

variable {W ι : Type*} [Fintype ι] [DecidableEq W]

/-- A permutation of `W` restricts, after completion, to a permutation of a finite
subset `K` agreeing with it wherever it stays inside `K`. -/
theorem exists_completion (τ : Equiv.Perm W) (K : Finset W) :
    ∃ ρ : Equiv.Perm ↥K, ∀ x : ↥K, τ x ∈ K → (ρ x : W) = τ x := by
  classical
  let p : ↥K → Prop := fun x ↦ τ x ∈ K
  let q : ↥K → Prop := fun y ↦ τ.symm y ∈ K
  let e : {x : ↥K // p x} ≃ {y : ↥K // q y} :=
    { toFun := fun x ↦ ⟨⟨τ x.1, x.2⟩, by
        show τ.symm (τ (x.1 : W)) ∈ K
        rw [Equiv.symm_apply_apply]
        exact x.1.2⟩
      invFun := fun y ↦ ⟨⟨τ.symm y.1, y.2⟩, by
        show τ (τ.symm (y.1 : W)) ∈ K
        rw [Equiv.apply_symm_apply]
        exact y.1.2⟩
      left_inv := fun x ↦ Subtype.ext (Subtype.ext (τ.symm_apply_apply _))
      right_inv := fun y ↦ Subtype.ext (Subtype.ext (τ.apply_symm_apply _)) }
  refine ⟨e.extendSubtype, ?_⟩
  intro x hx
  rw [Equiv.extendSubtype_apply_of_mem e x hx]
  rfl

omit [Fintype ι] in
/-- The same for a family of permutations. -/
theorem exists_completed_family (σ : ι → Equiv.Perm W) (K : Finset W) :
    ∃ ρ : ι → Equiv.Perm ↥K, ∀ i (x : ↥K), σ i x ∈ K → (ρ i x : W) = σ i x := by
  choose ρ hρ using fun i ↦ exists_completion (σ i) K
  exact ⟨ρ, hρ⟩

section Compl

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem card_filter_apply_mem (τ : Equiv.Perm V) (A : Finset V) :
    (univ.filter fun x ↦ τ x ∈ A).card = A.card := by
  have h : (univ.filter fun x ↦ τ x ∈ A) = A.map τ.symm.toEmbedding := by
    ext x
    rw [Finset.mem_filter, Finset.mem_map]
    constructor
    · rintro ⟨-, hx⟩
      exact ⟨τ x, hx, τ.symm_apply_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨Finset.mem_univ _, ?_⟩
      change τ (τ.symm y) ∈ A
      rw [Equiv.apply_symm_apply]
      exact hy
  rw [h, Finset.card_map]

/-- For one permutation of a finite set, as many points leave `A` as enter it. -/
theorem card_leave_eq_card_enter (τ : Equiv.Perm V) (A : Finset V) :
    (Aᶜ.filter fun x ↦ τ x ∉ Aᶜ).card = (A.filter fun x ↦ τ x ∉ A).card := by
  have h1 : (A.filter fun x ↦ τ x ∈ A).card + (A.filter fun x ↦ τ x ∉ A).card = A.card :=
    Finset.card_filter_add_card_filter_not (s := A) (fun x ↦ τ x ∈ A)
  have h2 : (A.filter fun x ↦ τ x ∈ A).card + (Aᶜ.filter fun x ↦ τ x ∈ A).card = A.card := by
    rw [← card_filter_apply_mem τ A]
    have hdisj : Disjoint (A.filter fun x ↦ τ x ∈ A) (Aᶜ.filter fun x ↦ τ x ∈ A) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      exact (Finset.mem_compl.mp (Finset.mem_filter.mp hx').1) (Finset.mem_filter.mp hx).1
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext x
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter,
      Finset.mem_compl]
    constructor
    · rintro (h | h)
      · exact ⟨Finset.mem_univ _, h.2⟩
      · exact ⟨Finset.mem_univ _, h.2⟩
    · rintro ⟨-, h⟩
      by_cases hx : x ∈ A
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
  have h3 : (Aᶜ.filter fun x ↦ τ x ∉ Aᶜ) = (Aᶜ.filter fun x ↦ τ x ∈ A) := by
    ext x
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_compl, Finset.mem_compl, not_not]
  rw [h3]
  omega

/-- The boundary of a set equals the boundary of its complement. -/
theorem bdry_compl (ρ : ι → Equiv.Perm V) (A : Finset V) : bdry ρ Aᶜ = bdry ρ A := by
  unfold bdry
  apply Finset.sum_congr rfl
  intro i _
  exact card_leave_eq_card_enter (ρ i) A

end Compl

/-- Internal edges of the core are boundary edges of the completed family. -/
theorem outEdges_map_le_bdry (σ : ι → Equiv.Perm W) (K : Finset W)
    (ρ : ι → Equiv.Perm ↥K) (hρ : ∀ i (x : ↥K), σ i x ∈ K → (ρ i x : W) = σ i x)
    (A : Finset ↥K) :
    outEdges σ (A.map (Function.Embedding.subtype _)) K ≤ bdry ρ A := by
  unfold outEdges bdry
  apply Finset.sum_le_sum
  intro i _
  have hsub : ((A.map (Function.Embedding.subtype _)).filter fun x ↦
      σ i x ∈ K ∧ σ i x ∉ A.map (Function.Embedding.subtype _)) ⊆
      (A.filter fun a ↦ ρ i a ∉ A).map (Function.Embedding.subtype _) := by
    intro x hx
    rw [Finset.mem_filter, Finset.mem_map] at hx
    obtain ⟨⟨a, ha, rfl⟩, hK, hn⟩ := hx
    rw [Finset.mem_map]
    refine ⟨a, ?_, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨ha, ?_⟩
    intro hmem
    apply hn
    rw [Finset.mem_map]
    exact ⟨ρ i a, hmem, hρ i a hK⟩
  calc ((A.map (Function.Embedding.subtype _)).filter fun x ↦
        σ i x ∈ K ∧ σ i x ∉ A.map (Function.Embedding.subtype _)).card
      ≤ ((A.filter fun a ↦ ρ i a ∉ A).map (Function.Embedding.subtype _)).card :=
        Finset.card_le_card hsub
    _ = (A.filter fun a ↦ ρ i a ∉ A).card := Finset.card_map _

/-- **Expansion of the completed core.**  If the core `K` expands at rate `γ / 4`
through its internal edges for subsets of at most half its size, then every
completed family expands in the two-sided form. -/
theorem completed_expansion (σ : ι → Equiv.Perm W) (K : Finset W) {γ : ℝ} (hγ : 0 < γ)
    (hclean : ∀ U : Finset W, U ⊆ K → 2 * U.card ≤ K.card →
      γ * U.card ≤ 4 * (outEdges σ U K : ℝ))
    (ρ : ι → Equiv.Perm ↥K) (hρ : ∀ i (x : ↥K), σ i x ∈ K → (ρ i x : W) = σ i x)
    (A : Finset ↥K) :
    γ / 4 * min (A.card : ℝ) ((Fintype.card ↥K : ℝ) - A.card) ≤ (bdry ρ A : ℝ) := by
  have hcardK : Fintype.card ↥K = K.card := Fintype.card_coe K
  have key : ∀ B : Finset ↥K, 2 * B.card ≤ K.card → γ / 4 * (B.card : ℝ) ≤ (bdry ρ B : ℝ) := by
    intro B hB
    have hsub : B.map (Function.Embedding.subtype _) ⊆ K := by
      intro x hx
      rw [Finset.mem_map] at hx
      obtain ⟨b, -, rfl⟩ := hx
      exact b.2
    have hc : (B.map (Function.Embedding.subtype _)).card = B.card := Finset.card_map _
    have h1 := hclean (B.map (Function.Embedding.subtype _)) hsub (by rw [hc]; exact hB)
    rw [hc] at h1
    have h2 : (outEdges σ (B.map (Function.Embedding.subtype _)) K : ℝ) ≤ bdry ρ B := by
      exact_mod_cast outEdges_map_le_bdry σ K ρ hρ B
    linarith
  have hA0 : (0 : ℝ) ≤ A.card := by positivity
  by_cases hA : 2 * A.card ≤ K.card
  · have h := key A hA
    have hmin : min (A.card : ℝ) ((Fintype.card ↥K : ℝ) - A.card) ≤ A.card := min_le_left _ _
    have : γ / 4 * min (A.card : ℝ) ((Fintype.card ↥K : ℝ) - A.card) ≤ γ / 4 * A.card :=
      mul_le_mul_of_nonneg_left hmin (by positivity)
    linarith
  · rw [not_le] at hA
    have hcompl : Aᶜ.card = K.card - A.card := by
      rw [Finset.card_compl, hcardK]
    have hle : A.card ≤ K.card := by
      rw [← hcardK]
      exact Finset.card_le_univ A
    have h := key Aᶜ (by omega)
    rw [bdry_compl] at h
    have hc' : (Aᶜ.card : ℝ) = (Fintype.card ↥K : ℝ) - A.card := by
      rw [hcompl, hcardK]
      push_cast [Nat.cast_sub hle]
      ring
    rw [hc'] at h
    have hmin : min (A.card : ℝ) ((Fintype.card ↥K : ℝ) - A.card) ≤
        (Fintype.card ↥K : ℝ) - A.card := min_le_right _ _
    have : γ / 4 * min (A.card : ℝ) ((Fintype.card ↥K : ℝ) - A.card) ≤
        γ / 4 * ((Fintype.card ↥K : ℝ) - A.card) :=
      mul_le_mul_of_nonneg_left hmin (by positivity)
    linarith

end HNS
