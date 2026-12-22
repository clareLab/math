module

public import B0017.SixSubgroups

@[expose] public section

namespace B0017.Z4Cube
open B0017.Statements
open Finset
noncomputable section

abbrev Label := Fin 7

def point (i j : Label) : Label :=
  ![![0, 3, 3, 1, 1, 5, 5], ![3, 0, 3, 0, 4, 0, 4], ![3, 3, 0, 2, 6, 6, 2], ![1, 0, 2, 0, 1, 0, 2],
    ![1, 4, 6, 1, 0, 6, 4], ![5, 0, 6, 0, 6, 0, 5], ![5, 4, 2, 2, 4, 5, 0]] i j

def line (a : Label) := univ.filter fun i => ortho i (normal a)

theorem normal_ne : ∀ a, normal a ≠ 0 := by decide +kernel

theorem on_line : ∀ i j, i ≠ j → i ∈ line (point i j) ∧ j ∈ line (point i j) := by
  decide +kernel

theorem line_size : ∀ i, (line i).card = 3 := by decide +kernel

theorem on_both : ∀ i j, i ≠ j → ∀ v, ortho i v → ortho j v →
    v = 0 ∨ v = normal (point i j) := by decide +kernel

theorem plane_size (i : Label) : Nat.card ↥(plane i) = 4 := by
  have count : ∀ j : Label, (univ.filter fun x => ortho j x).card = 4 := by decide +kernel
  change Nat.card {x // ortho i x} = 4
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, count]

theorem third {i j k v : Label} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hi : i ∈ line v) (hj : j ∈ line v) (hk : k ∈ line v) :
    line v = {i, j, k} := by
  apply Eq.symm
  apply eq_of_subset_of_card_le (insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hk)))
  rw [line_size]
  simp [ij, ik, jk]

def InPairClosure (keep : Label → Bool) (i j k : Label) : Prop :=
  k = i ∨ k = j ∨ (k ∈ line (point i j) ∧ keep (point i j))

instance (keep : Label → Bool) (i j k : Label) : Decidable (InPairClosure keep i j k) := by
  unfold InPairClosure
  infer_instance

theorem outside : ∀ i j : Label, i ≠ j → ∃ k, k ∉ line (point i j) := by
  decide +kernel

theorem exists_not_inPairClosure (keep : Label → Bool) {i j : Label} (ne : i ≠ j) :
    ∃ k, ¬ InPairClosure keep i j k := by
  obtain ⟨k, hk⟩ := outside i j ne
  obtain ⟨hi, hj⟩ := on_line i j ne
  refine ⟨k, fun h => ?_⟩
  rcases h with rfl | rfl | h
  · exact hk hi
  · exact hk hj
  · exact hk h.1

end
end B0017.Z4Cube
