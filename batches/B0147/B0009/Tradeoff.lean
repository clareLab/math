module

public import B0009.Substitution

@[expose] public section

open B0009.Statements

namespace B0009.Resolution

open Finset

variable {F Q : BlockCNF} {k r s c d l : Nat} {read : SubstFn} {B : Blocks}

theorem source_downloads {rule} (h : Refutes Q k s rule d l) : d ≤ l := by
  obtain ⟨_, path, _⟩ := h
  exact path.downloads_le

theorem Resolve.sound {G : BlockCNF} {C : Clause} (h : Resolve G C)
    (a : Assignment) (model : ∀ U ∈ G, Sat idSubst a U) : Sat idSubst a C := by
  cases h with
  | @pivot A B p left right _ _ _ =>
    obtain ⟨x, hx, on⟩ := model _ left
    obtain ⟨y, hy, yes⟩ := model _ right
    by_cases e : x = p
    · subst x
      have ne : y ≠ opposite p := by
        intro he
        subst y
        change idSubst p.1 a = !p.2 at yes
        rw [on] at yes
        simp at yes
      exact ⟨y, mem_union_right _ (mem_erase.mpr ⟨ne, hy⟩), yes⟩
    · exact ⟨x, mem_union_left _ (mem_erase.mpr ⟨e, hx⟩), on⟩

theorem space_and_downloads (hk : 0 < k) (pos : 0 < r)
    (disj : (blocks F : Set Nat).PairwiseDisjoint B)
    (size : ∀ i ∈ blocks F, (B i).card ≤ r)
    (free : NonAuthoritarian k (blocks F) B read) (origin : Origin F Q read)
    (refute : Refutes Q k s Semantic d l) :
    ∃ u v, Refutation F (2 * supportBound k r s) u v ∧ u ≤ d := by
  obtain ⟨u, v, h, le, _⟩ := substitution_transfer hk pos
    (c := F.sup Finset.card) (fun _ ha => Finset.le_sup (f := Finset.card) ha)
    disj size free origin refute
  exact ⟨u, v, h, le⟩

end B0009.Resolution
