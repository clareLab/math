module

public import B0194.Rank.Submodular

@[expose] public noncomputable section

namespace B0194

open Module Submodule
open scoped Classical

variable {ι κ D Q : Type*} [DivisionRing D]
  (M : Matrix (ι × Q) (κ × Q) D)

def rowsOn (S : Finset Q) : Submodule D (κ × Q → D) :=
  span D {v | ∃ i x, x ∈ S ∧ M (i, x) = v}

theorem rowsOn_empty : rowsOn M ∅ = ⊥ := by simp [rowsOn]

theorem rowsOn_univ [Fintype Q] :
    rowsOn M Finset.univ = span D (Set.range M) := by
  simp [rowsOn, Set.range, Prod.exists]

theorem rowsOn_union (S T : Finset Q) :
    rowsOn M (S ∪ T) = rowsOn M S ⊔ rowsOn M T := by
  unfold rowsOn
  rw [← span_union]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, Finset.mem_union, Set.mem_union]
  grind

theorem rowsOn_mono {S T : Finset Q} (h : S ⊆ T) : rowsOn M S ≤ rowsOn M T := by
  apply span_mono
  rintro v ⟨i, x, hx, rfl⟩
  exact ⟨i, x, h hx, rfl⟩

def rowsSupported (S : Finset Q) : Submodule D (κ × Q → D) where
  carrier := {v | v ∈ span D (Set.range M) ∧ ∀ j y, y ∉ S → v (j, y) = 0}
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨add_mem ha hb, fun j y hy => by simp [ha' j y hy, hb' j y hy]⟩
  zero_mem' := ⟨zero_mem _, fun _ _ _ => rfl⟩
  smul_mem' := by
    rintro c a ⟨ha, ha'⟩
    exact ⟨Submodule.smul_mem _ _ ha, fun j y hy => by simp [ha' j y hy]⟩

theorem rowsSupported_empty : rowsSupported M ∅ = ⊥ := by
  refine eq_bot_iff.mpr fun v hv => show v = 0 from ?_
  exact funext fun ⟨j, y⟩ => hv.2 j y (Finset.notMem_empty _)

theorem rowsSupported_univ [Fintype Q] :
    rowsSupported M Finset.univ = span D (Set.range M) :=
  le_antisymm (fun _ hv => hv.1) fun _ hv => ⟨hv, by simp⟩

theorem rowsSupported_inter (S T : Finset Q) :
    rowsSupported M (S ∩ T) = rowsSupported M S ⊓ rowsSupported M T := by
  apply le_antisymm
  · intro v hv
    exact ⟨⟨hv.1, fun j y hy => hv.2 j y fun h => hy (Finset.mem_inter.mp h).1⟩,
      ⟨hv.1, fun j y hy => hv.2 j y fun h => hy (Finset.mem_inter.mp h).2⟩⟩
  · rintro v ⟨hs, ht⟩
    refine ⟨hs.1, fun j y hy => ?_⟩
    by_cases h : y ∈ S
    · exact ht.2 j y fun ht' => hy (Finset.mem_inter.mpr ⟨h, ht'⟩)
    · exact hs.2 j y h

theorem rowsSupported_mono {S T : Finset Q} (h : S ⊆ T) :
    rowsSupported M S ≤ rowsSupported M T :=
  fun _ hv => ⟨hv.1, fun j y hy => hv.2 j y fun h' => hy (h h')⟩

variable [Fintype κ] [Fintype Q]

theorem submodular_rowsOn (S T : Finset Q) :
    (finrank D (rowsOn M (S ∪ T)) : ℤ) + finrank D (rowsOn M (S ∩ T)) ≤
      finrank D (rowsOn M S) + (finrank D (rowsOn M T) : ℤ) := by
  rw [rowsOn_union]
  have h := Submodule.finrank_mono (show rowsOn M (S ∩ T) ≤ rowsOn M S ⊓ rowsOn M T from
    le_inf (rowsOn_mono M Finset.inter_subset_left) (rowsOn_mono M Finset.inter_subset_right))
  have he := Submodule.finrank_sup_add_finrank_inf_eq (rowsOn M S) (rowsOn M T)
  omega

theorem supermodular_rowsSupported (S T : Finset Q) :
    -(finrank D (rowsSupported M (S ∪ T)) : ℤ) + -(finrank D (rowsSupported M (S ∩ T)) : ℤ) ≤
      -(finrank D (rowsSupported M S) : ℤ) + -(finrank D (rowsSupported M T) : ℤ) := by
  rw [rowsSupported_inter]
  have h := Submodule.finrank_mono (show rowsSupported M S ⊔ rowsSupported M T ≤
    rowsSupported M (S ∪ T) from sup_le (rowsSupported_mono M Finset.subset_union_left)
      (rowsSupported_mono M Finset.subset_union_right))
  have he := Submodule.finrank_sup_add_finrank_inf_eq (rowsSupported M S) (rowsSupported M T)
  omega

end B0194
