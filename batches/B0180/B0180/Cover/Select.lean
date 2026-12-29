module

public import B0180.Center.Volume
import Mathlib.Tactic.Common

@[expose] public section

open B0041 B0041.Statements

namespace B0180

open Finset

variable {d : ℕ} [NeZero d] {X : Type*} [Fintype X] [DecidableEq X] (s : Fin d → Equiv.Perm X)

def Sep (T : Finset X) (l : ℕ) : Prop := ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ Reach s x y l

omit [NeZero d] [Fintype X] in
theorem exists_maxSep (S : Finset X) (l : ℕ) :
    ∃ T ⊆ S, Sep s T l ∧ ∀ x ∈ S, ∃ y ∈ T, Reach s x y l := by
  classical
  obtain ⟨T, hT, hmax⟩ := exists_max_image (S.powerset.filter fun T => Sep s T l) Finset.card
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset S, fun x hx => absurd hx (notMem_empty x)⟩⟩
  obtain ⟨hTS, hTsep⟩ := mem_filter.1 hT
  refine ⟨T, mem_powerset.1 hTS, hTsep, fun x hx => ?_⟩
  by_cases hxT : x ∈ T
  · exact ⟨x, hxT, reach_refl s x l⟩
  · by_contra hno
    push Not at hno
    have hsep' : Sep s (insert x T) l := by
      intro a ha b hb hab
      rcases mem_insert.1 ha with rfl | ha'
      · rcases mem_insert.1 hb with rfl | hb'
        · exact absurd rfl hab
        · exact hno b hb'
      · rcases mem_insert.1 hb with rfl | hb'
        · exact fun h => hno a ha' (Reach.symm s h)
        · exact hTsep a ha' b hb' hab
    have := hmax (insert x T)
      (mem_filter.2 ⟨mem_powerset.2 (insert_subset hx (mem_powerset.1 hTS)), hsep'⟩)
    rw [card_insert_of_notMem hxT] at this
    omega

variable [LinearOrder X]

noncomputable def inSep (S : Finset X) (l : ℕ) : X → Prop :=
  (wellFounded_lt (α := X)).fix fun x IH => x ∈ S ∧ ∀ y (hy : y < x), IH y hy → ¬ Reach s x y l

omit [NeZero d] [DecidableEq X] in
theorem inSep_iff (S : Finset X) (l : ℕ) (x : X) :
    inSep s S l x ↔ x ∈ S ∧ ∀ y < x, inSep s S l y → ¬ Reach s x y l := by
  unfold inSep
  exact Eq.to_iff (WellFounded.fix_eq _ _ _)

open Classical in
noncomputable def maxSep (S : Finset X) (l : ℕ) : Finset X := S.filter (inSep s S l)

omit [NeZero d] [DecidableEq X] in
theorem maxSep_spec (S : Finset X) (l : ℕ) :
    maxSep s S l ⊆ S ∧ Sep s (maxSep s S l) l ∧ ∀ x ∈ S, ∃ y ∈ maxSep s S l, Reach s x y l := by
  classical
  refine ⟨filter_subset _ _, fun x hx y hy hxy => ?_, fun x hxS => ?_⟩
  · have hx' := (mem_filter.1 hx).2
    have hy' := (mem_filter.1 hy).2
    rcases lt_or_gt_of_ne hxy with h | h
    · exact fun hn => ((inSep_iff s S l y).1 hy').2 x h hx' (Reach.symm s hn)
    · exact ((inSep_iff s S l x).1 hx').2 y h hy'
  · by_contra hno
    have hx : inSep s S l x := (inSep_iff s S l x).2 ⟨hxS, fun y _ hy hn =>
      hno ⟨y, mem_filter.2 ⟨((inSep_iff s S l y).1 hy).1, hy⟩, hn⟩⟩
    exact hno ⟨x, mem_filter.2 ⟨hxS, hx⟩, reach_refl s x l⟩

def scl (K j : ℕ) : ℕ := 2 ^ (K - j)

theorem one_le_scl (K j : ℕ) : 1 ≤ scl K j := Nat.one_le_two_pow

theorem scl_succ {K j : ℕ} (h : j + 1 ≤ K) : scl K j = 2 * scl K (j + 1) := by
  unfold scl
  rw [show K - j = K - (j + 1) + 1 by omega, pow_succ]
  ring

theorem scl_anti (K : ℕ) {j j' : ℕ} (h : j ≤ j') : scl K j' ≤ scl K j :=
  Nat.pow_le_pow_right (by norm_num) (by omega)

open Classical in
noncomputable def candOf (C : Finset X) (r : ℕ) : Finset X :=
  univ.filter fun x => DefectFree s x (aB d * r) ∧ x ∉ C

noncomputable def covS (K : ℕ) : ℕ → Finset X
  | 0 => ∅
  | j + 1 => covS K j ∪ (maxSep s (candOf s (covS K j) (scl K j)) (scl K j)).biUnion
      fun x => EC s x (scl K j)

noncomputable def cent (K j : ℕ) : Finset X := maxSep s (candOf s (covS s K j) (scl K j)) (scl K j)

theorem covS_succ (K j : ℕ) :
    covS s K (j + 1) = covS s K j ∪ (cent s K j).biUnion fun x => EC s x (scl K j) := rfl

variable {s}

theorem cent_spec {K j : ℕ} {x : X} (hx : x ∈ cent s K j) :
    DefectFree s x (aB d * scl K j) ∧ x ∉ covS s K j := by
  classical
  have := (maxSep_spec s _ _).1 hx
  unfold candOf at this
  exact (mem_filter.1 this).2

theorem cent_sep (K j : ℕ) : Sep s (cent s K j) (scl K j) := (maxSep_spec s _ _).2.1

theorem covS_mono (K : ℕ) {j j' : ℕ} (h : j ≤ j') : covS s K j ⊆ covS s K j' := by
  induction h with
  | refl => exact Subset.refl _
  | step _ ih => exact ih.trans (subset_union_left)

omit [Fintype X] [LinearOrder X] in
theorem mem_EC_self {x : X} {r : ℕ} (hx : DefectFree s x (aB d * r)) (hr : 1 ≤ r) : x ∈ EC s x r :=
  ball_subset_EC hx hr ((mem_ball s).2 (reach_refl s x r))

theorem defectFree_mem_covS (K j : ℕ) {x : X} (hx : DefectFree s x (aB d * scl K j)) :
    x ∈ covS s K (j + 1) := by
  classical
  rw [covS_succ]
  by_cases hc : x ∈ covS s K j
  · exact mem_union_left _ hc
  · refine mem_union_right _ ?_
    have hcand : x ∈ candOf s (covS s K j) (scl K j) := by
      unfold candOf
      exact mem_filter.2 ⟨mem_univ x, hx, hc⟩
    obtain ⟨y, hy, hxy⟩ := (maxSep_spec s _ _).2.2 x hcand
    refine mem_biUnion.2 ⟨y, hy, ?_⟩
    exact ball_subset_EC (cent_spec hy).1 (one_le_scl K j) ((mem_ball s).2 (Reach.symm s hxy))

theorem mem_covS {K j : ℕ} {p : X} :
    p ∈ covS s K j ↔ ∃ j' < j, ∃ y ∈ cent s K j', p ∈ EC s y (scl K j') := by
  induction j with
  | zero => simp [covS]
  | succ j ih =>
    rw [covS_succ, mem_union, ih, mem_biUnion]
    constructor
    · rintro (⟨j', hj', y, hy, hp⟩ | ⟨y, hy, hp⟩)
      · exact ⟨j', by omega, y, hy, hp⟩
      · exact ⟨j, by omega, y, hy, hp⟩
    · rintro ⟨j', hj', y, hy, hp⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h | rfl
      · exact Or.inl ⟨j', h, y, hy, hp⟩
      · exact Or.inr ⟨y, hy, hp⟩

theorem cent_not_defectFree {K j : ℕ} (hj : j + 1 ≤ K) {x : X} (hx : x ∈ cent s K (j + 1)) :
    ¬ DefectFree s x (aB d * (2 * scl K (j + 1))) := by
  intro hc
  rw [← scl_succ hj] at hc
  exact (cent_spec hx).2 (defectFree_mem_covS K j hc)

theorem cent_unique {K j j' : ℕ} {x : X} (hx : x ∈ cent s K j) (hx' : x ∈ cent s K j') :
    j = j' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have h1 : x ∈ covS s K (j + 1) := by
      rw [covS_succ]
      exact mem_union_right _ (mem_biUnion.2 ⟨x, hx, mem_EC_self (cent_spec hx).1 (one_le_scl K j)⟩)
    exact (cent_spec hx').2 (covS_mono K (by omega) h1)
  · have h1 : x ∈ covS s K (j' + 1) := by
      rw [covS_succ]
      exact mem_union_right _
        (mem_biUnion.2 ⟨x, hx', mem_EC_self (cent_spec hx').1 (one_le_scl K j')⟩)
    exact (cent_spec hx).2 (covS_mono K (by omega) h1)

end B0180
