module

public import B0006.Transfer
public import B0006.Statements.Pebbling

@[expose] public section

namespace B0006
open Finset Statements

variable {F Q : BlockCNF} {read : BlockFunction} {B : Blocks} {k r s d l : Nat}

theorem exclude_iff (V T : Finset Nat) (a : Assignment) :
    ¬ Hit idFunction a (exclude V T) ↔ ∀ i ∈ V, a i = pattern T i := by
  constructor
  · intro no i hi
    by_contra ne
    exact no ⟨(i, !pattern T i), mem_image_of_mem _ hi, Bool.eq_not_of_ne ne⟩
  · rintro same ⟨l, hl, on⟩
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hl
    simp [idFunction, same i hi] at on

theorem expansion_spec (free : NonAuthoritarian k (blocks F) B read) :
    Substitution F read (expansion B read) := by
  classical
  intro A ha a
  let V := bitSet B A
  have preserve (x y : Assignment) (eq : ∀ i ∈ V, x i = y i) :
      Hit read x A → Hit read y A := by
    rintro ⟨l, hl, on⟩
    have same := free.locality _ (mem_blocks ha hl) x y
      (fun i hi => eq i (mem_biUnion.mpr ⟨l, hl, hi⟩))
    exact ⟨l, hl, same.symm.trans on⟩
  constructor
  · intro hit U hu
    obtain ⟨T, ht, rfl⟩ := mem_image.mp hu
    by_contra fail
    exact (mem_filter.mp ht).2 (preserve _ _ ((exclude_iff V T a).mp fail) hit)
  · intro yes
    let T := V.filter (fun i => a i)
    have eq (i : Nat) (hi : i ∈ V) : a i = pattern T i := by simp [pattern, T, hi]
    by_contra fail
    have bad : ¬ Hit read (pattern T) A :=
      fun hit => fail (preserve _ _ (fun i hi => (eq i hi).symm) hit)
    have mem : exclude V T ∈ expansion B read A :=
      mem_image_of_mem _ (mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), bad⟩)
    exact (exclude_iff V T a).mpr eq (yes _ mem)

theorem downloads_le_length {rule} (h : Refutes Q k s rule d l) : d ≤ l := by
  obtain ⟨_, path, _⟩ := h
  exact path.downloads_le

theorem Statements.Resolve.sound {G : BlockCNF} {C : Clause} (h : Resolve G C)
    (a : Assignment) (model : ∀ U ∈ G, Hit idFunction a U) : Hit idFunction a C := by
  cases h with
  | @pivot A B p left right _ _ _ =>
    obtain ⟨x, hx, on⟩ := model _ left
    obtain ⟨y, hy, yes⟩ := model _ right
    by_cases e : x = p
    · subst x
      have ne : y ≠ opposite p := by
        rintro rfl
        simp_all [idFunction, opposite]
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

end B0006
