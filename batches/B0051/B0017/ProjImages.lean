module

public import B0017.ModelCount

@[expose] public section

namespace B0017.Z4Cube
open B0017.Statements
open Finset
noncomputable section

variable {E : Type} [AddCommGroup E]

def PlaneImages (H : Label → AddSubgroup (W × E)) :=
  ∀ i, (projImage (H i) : Set V) = plane i

def PairImages (H : Label → AddSubgroup (W × E)) :=
  ∀ i j, i ≠ j → normal (point i j) ∈ projImage (H i ⊓ H j)

open scoped Classical in
def dependentLines (H : Label → AddSubgroup (W × E)) (a : Label) :=
  decide (normal a ∈ projImage ((line a).inf H))

variable {H : Label → AddSubgroup (W × E)} {s : Finset Label} {i j : Label}

theorem projected (al : PlaneImages H) {u : V} (hu : u ∈ projImage (s.inf H))
    {k : Label} (hk : k ∈ s) : ortho k u := by
  obtain ⟨x, hx, rfl⟩ := hu
  have he : proj x ∈ (projImage (H k) : Set V) := ⟨x, (mem_meet H s x).mp hx k hk, rfl⟩
  rw [al k] at he
  exact he

theorem dependentLines_iff (al : PlaneImages H) (full : PairImages H)
    (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j) :
    normal (point i j) ∈ projImage (s.inf H) ↔ ∀ k ∈ s, InPairClosure (dependentLines H) i j k := by
  classical
  let a := point i j
  obtain ⟨li, lj⟩ := on_line i j ne
  have eq : dependentLines H a = true ↔ normal a ∈ projImage ((line a).inf H) := by
    simp [dependentLines]
  have line_mem (u : normal a ∈ projImage (s.inf H)) : s ⊆ line a :=
    fun k hk => mem_filter.mpr ⟨mem_univ _, projected al u hk⟩
  constructor
  · intro u k hk
    by_cases h : k = i
    · exact Or.inl h
    by_cases h' : k = j
    · exact Or.inr (Or.inl h')
    have on_ := line_mem u hk
    refine Or.inr (Or.inr ⟨on_, eq.mpr ?_⟩)
    have sub : line a ⊆ s := by
      rw [third ne (Ne.symm h) (Ne.symm h') li lj on_]
      exact insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hk))
    exact AddSubgroup.map_mono (Finset.inf_mono sub) u
  · intro valid
    by_cases picked : dependentLines H a = true
    · have sub : s ⊆ line a := by
        intro k hk
        rcases valid k hk with rfl | rfl | h
        · exact li
        · exact lj
        exact h.1
      exact AddSubgroup.map_mono (Finset.inf_mono sub) (eq.mp picked)
    have incl : H i ⊓ H j ≤ s.inf H := by
      apply Finset.le_inf
      intro k hk
      rcases valid k hk with rfl | rfl | h
      · exact inf_le_left
      · exact inf_le_right
      exact (picked h.2).elim
    exact AddSubgroup.map_mono incl (full i j ne)

theorem projImage_card (al : PlaneImages H) (full : PairImages H)
    (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j) :
    Nat.card ↥(projImage (s.inf H)) =
      if ∀ k ∈ s, InPairClosure (dependentLines H) i j k then 2 else 1 := by
  let v := normal (point i j)
  let L := projImage (s.inf H)
  have cases (u : V) (hu : u ∈ L) : u = 0 ∨ u = v :=
    on_both i j ne u (projected al hu hi) (projected al hu hj)
  split
  · next valid =>
    have hv : v ∈ L := (dependentLines_iff al full hi hj ne).mpr valid
    have eq : (L : Set V) = {0, v} := by
      ext u
      rw [Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨cases u, fun h => by rcases h with rfl | rfl; exact L.zero_mem; exact hv⟩
    change (L : Set V).ncard = 2
    rw [eq]
    exact Set.ncard_pair (normal_ne _).symm
  · next absent =>
    have zero (u : L) : u.val = 0 := (cases _ u.property).resolve_right (fun eq =>
      absent ((dependentLines_iff al full hi hj ne).mp (show v ∈ L from eq ▸ u.property)))
    exact Nat.card_eq_one_iff_unique.mpr
      ⟨⟨fun x y => Subtype.ext ((zero x).trans (zero y).symm)⟩, inferInstance⟩

end
end B0017.Z4Cube
