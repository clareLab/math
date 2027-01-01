module

public import B0206.Defs.Forest

@[expose] public section

namespace B0206.Dual

open B0206

variable (S : ForestShape)

theorem ancestorAt_add (v : S.Node) (m n : ℕ) :
    S.ancestorAt v (m + n) = (S.ancestorAt v m).bind fun x => S.ancestorAt x n := by
  induction n with
  | zero => cases S.ancestorAt v m <;> simp [ForestShape.ancestorAt]
  | succ n ih =>
    rw [← Nat.add_assoc]
    simp only [ForestShape.ancestorAt, ih, Option.bind_assoc]

theorem ancestorAt_succ' (v : S.Node) (n : ℕ) :
    S.ancestorAt v (n + 1) = (S.parent v).bind fun w => S.ancestorAt w n := by
  rw [Nat.add_comm, ancestorAt_add]
  simp [ForestShape.ancestorAt]

theorem rank_add_le {u v : S.Node} {n : ℕ} (h : S.ancestorAt v n = some u) :
    S.rank u + n ≤ S.rank v := by
  induction n generalizing u with
  | zero =>
    simp only [ForestShape.ancestorAt, Option.some.injEq] at h
    subst h
    simp
  | succ n ih =>
    simp only [ForestShape.ancestorAt] at h
    cases hx : S.ancestorAt v n with
    | none => simp [hx] at h
    | some x =>
      simp only [hx, Option.bind_some] at h
      have h1 := S.rank_lt x u h
      have h2 := ih hx
      omega

theorem isAncestor_refl (v : S.Node) : S.IsAncestor v v := ⟨0, rfl⟩

theorem isAncestor_of_parent {v w : S.Node} (h : S.parent v = some w) : S.IsAncestor w v :=
  ⟨1, by simp [ForestShape.ancestorAt, h]⟩

theorem isAncestor_trans {u w v : S.Node} (h1 : S.IsAncestor u w) (h2 : S.IsAncestor w v) :
    S.IsAncestor u v := by
  obtain ⟨m, hm⟩ := h2
  obtain ⟨n, hn⟩ := h1
  exact ⟨m + n, by rw [ancestorAt_add, hm]; simpa using hn⟩

theorem rank_le_of_isAncestor {u v : S.Node} (h : S.IsAncestor u v) : S.rank u ≤ S.rank v := by
  obtain ⟨n, hn⟩ := h
  have := rank_add_le S hn
  omega

theorem rank_lt_of_isAncestor {u v : S.Node} (h : S.IsAncestor u v) (hne : u ≠ v) :
    S.rank u < S.rank v := by
  obtain ⟨n, hn⟩ := h
  cases n with
  | zero =>
    simp only [ForestShape.ancestorAt, Option.some.injEq] at hn
    exact absurd hn.symm hne
  | succ n =>
    have := rank_add_le S hn
    omega

theorem isAncestor_antisymm {u v : S.Node} (h1 : S.IsAncestor u v) (h2 : S.IsAncestor v u) :
    u = v := by
  by_contra hne
  have := rank_lt_of_isAncestor S h1 hne
  have := rank_le_of_isAncestor S h2
  omega

theorem exists_parent_of_isAncestor {u v : S.Node} (h : S.IsAncestor u v) (hne : u ≠ v) :
    ∃ w, S.parent v = some w ∧ S.IsAncestor u w := by
  obtain ⟨n, hn⟩ := h
  cases n with
  | zero =>
    simp only [ForestShape.ancestorAt, Option.some.injEq] at hn
    exact absurd hn.symm hne
  | succ n =>
    rw [ancestorAt_succ'] at hn
    cases hp : S.parent v with
    | none => simp [hp] at hn
    | some w =>
      simp only [hp, Option.bind_some] at hn
      exact ⟨w, rfl, n, hn⟩

theorem isAncestor_of_isAncestor_parent {u v w : S.Node} (hp : S.parent v = some w)
    (h : S.IsAncestor u v) (hne : u ≠ v) : S.IsAncestor u w := by
  obtain ⟨w', hw', hu⟩ := exists_parent_of_isAncestor S h hne
  rw [hp, Option.some.injEq] at hw'
  exact hw' ▸ hu

theorem eq_of_isAncestor_of_parent_eq_none {u v : S.Node} (hp : S.parent v = none)
    (h : S.IsAncestor u v) : u = v := by
  by_contra hne
  obtain ⟨w, hw, -⟩ := exists_parent_of_isAncestor S h hne
  simp [hp] at hw

theorem isAncestor_total {u w v : S.Node} (h1 : S.IsAncestor u v) (h2 : S.IsAncestor w v) :
    S.IsAncestor u w ∨ S.IsAncestor w u := by
  obtain ⟨m, hm⟩ := h1
  obtain ⟨n, hn⟩ := h2
  rcases le_total m n with hmn | hmn
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    right
    refine ⟨k, ?_⟩
    rw [ancestorAt_add, hm] at hn
    simpa using hn
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    left
    refine ⟨k, ?_⟩
    rw [ancestorAt_add, hn] at hm
    simpa using hm

theorem mem_segment {u v w : S.Node} :
    w ∈ S.segment u v ↔ S.IsAncestor u w ∧ S.IsAncestor w v := by
  simp [ForestShape.segment]

theorem segment_self (v : S.Node) : S.segment v v = {v} := by
  ext w
  rw [mem_segment, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    exact isAncestor_antisymm S h2 h1
  · rintro rfl
    exact ⟨isAncestor_refl S w, isAncestor_refl S w⟩

theorem exists_child_of_isAncestor (w v : S.Node) (h : S.IsAncestor w v) (hne : w ≠ v) :
    ∃ c, S.parent c = some w ∧ S.IsAncestor c v := by
  obtain ⟨p, hp, hwp⟩ := exists_parent_of_isAncestor S h hne
  by_cases hwp' : w = p
  · subst hwp'
    exact ⟨v, hp, isAncestor_refl S v⟩
  · obtain ⟨c, hc, hcp⟩ := exists_child_of_isAncestor w p hwp hwp'
    exact ⟨c, hc, isAncestor_trans S hcp (isAncestor_of_parent S hp)⟩
termination_by S.rank v
decreasing_by exact S.rank_lt v p hp

end B0206.Dual
