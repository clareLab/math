module

public import B0175.Chains.DepthChain
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.GroupTheory.FreeGroup.Reduce

@[expose] public section

namespace B0175

open Filter Lueck Pointwise

variable (S : Lueck.Setting) (δ : FreeGroup (Fin 2) → ℕ∞)

theorem eventually_notMem_sup_depthChain (s : FreeGroup (Fin 2)) {g : ExtendedGroup S}
    (hg : g ∉ (positionEmbedding S s).range) :
    ∀ᶠ j in atTop, g ∉ (positionEmbedding S s).range ⊔ depthChain S δ j := by
  by_contra h
  rw [not_eventually] at h
  apply hg
  refine mem_range_of_forall_mem_mul S δ s fun j => ?_
  obtain ⟨j', hj', hmem⟩ := Filter.frequently_atTop.1 h j
  have hmem' : g ∈ (positionEmbedding S s).range ⊔ depthChain S δ j :=
    sup_le_sup_left (depthChain_antitone S δ hj') _ (not_not.1 hmem)
  have h2 : g ∈ ((positionEmbedding S s).range : Set (ExtendedGroup S)) *
      (depthChain S δ j : Set (ExtendedGroup S)) := by
    rw [← Subgroup.mul_normal]
    exact hmem'
  obtain ⟨y, hy, z, hz, e⟩ := Set.mem_mul.1 h2
  obtain ⟨a, rfl⟩ := MonoidHom.mem_range.1 hy
  exact ⟨a, z, hz, e.symm⟩

instance infinite_quotient_range_positionEmbedding (s : FreeGroup (Fin 2)) :
    Infinite (ExtendedGroup S ⧸ (positionEmbedding S s).range) := by
  refine Infinite.of_injective (fun k : ℕ =>
    ((Monoid.Coprod.inr (FreeGroup.of (1 : Fin 2) ^ (k : ℤ)) : ExtendedGroup S) :
      ExtendedGroup S ⧸ (positionEmbedding S s).range)) fun k l h => ?_
  rw [QuotientGroup.eq] at h
  obtain ⟨a, ha⟩ := MonoidHom.mem_range.1 h
  have h1 := congrArg Monoid.Coprod.snd ha
  rw [snd_positionEmbedding, ← map_inv, ← map_mul, Monoid.Coprod.snd_apply_inr, ← zpow_neg,
    ← zpow_add] at h1
  have h2 := congrArg FreeGroup.norm h1
  rw [FreeGroup.norm_of_zpow] at h2
  simp at h2
  omega

end B0175
