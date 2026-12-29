module

public import B0182.Nilspace.Profinite
public import B0182.Range.OpenSubgroup
public import B0058.Homogeneity.Torsion

@[expose] public section

namespace B0182

open B0058 B0058.Nilspace

universe u

variable {p : ℕ} [NeZero p]

theorem totallyDisconnectedSpace_of_isWeaklyHomogeneous (k : ℕ) :
    ∀ (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] (N : Nilspace X),
      HasClosedCubes N → N.IsStep k → N.IsWeaklyHomogeneous p → TotallyDisconnectedSpace X := by
  induction k with
  | zero =>
    intro X _ _ _ N _ hk _
    have := subsingleton_of_isStep_zero hk
    exact ⟨fun _ _ _ _ _ _ _ => Subsingleton.elim _ _⟩
  | succ m ih =>
    intro X _ _ _ N h hk hw
    have := t2Space_factor h hk
    have := ih (N.Factor m) (N.factor m) (hasClosedCubes_factor h hk) (factor_isStep m)
      (fun n => (hw n).factor m)
    have := compactSpace_structureGroup (hk := hk) h
    have := t2Space_structureGroup (hk := hk)
    have := isTopologicalAddGroup_structureGroup (hk := hk) h
    have ht := totallyDisconnectedSpace_of_nsmul_eq_zero
      (nsmul_eq_zero_of_isWeaklyHomogeneousInDimension hk (hw (m + 1)))
    constructor
    intro S _ hs
    have hsub := (hs.image _ (continuous_factorMap (N := N) m).continuousOn).subsingleton
    intro x hx y hy
    let f := fun τ : N.StructureGroup m hk => τ.1 x
    have hf : Continuous f := continuous_structureGroup_eval x
    have hi : Function.Injective f := fun _ _ he => StructureGroup.eq_of_apply_eq he
    have hd := (hf.isClosedEmbedding hi).isEmbedding.isTotallyDisconnected_range.2 ht
    have hS : S ⊆ Set.range f := by
      intro z hz
      have e : N.factorMap m x = N.factorMap m z :=
        hsub (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hz)
      exact StructureGroup.exists_eq (hk := hk) (factorMap_eq_iff.1 e)
    exact hd S hS hs hx hy

end B0182
