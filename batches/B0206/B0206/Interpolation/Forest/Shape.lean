module

public import B0206.Defs.Forest

@[expose] public section

noncomputable section

namespace B0206.Interpolation

open Finset

section Shape

variable (S : ForestShape)

theorem ancestorAt_succ (v : S.Node) (n : ℕ) :
    S.ancestorAt v (n + 1) = (S.parent v).bind fun w => S.ancestorAt w n := by
  induction n with
  | zero => simp [ForestShape.ancestorAt]
  | succ n ih =>
    rw [ForestShape.ancestorAt, ih, Option.bind_assoc]
    rfl

theorem ancestorAt_add (v : S.Node) (n m : ℕ) :
    S.ancestorAt v (n + m) = (S.ancestorAt v n).bind fun w => S.ancestorAt w m := by
  induction m with
  | zero => simp [ForestShape.ancestorAt]
  | succ m ih =>
    rw [← add_assoc, ForestShape.ancestorAt, ih, Option.bind_assoc]
    rfl

theorem rank_add_le_of_ancestorAt {u v : S.Node} {n : ℕ} (h : S.ancestorAt v n = some u) :
    S.rank u + n ≤ S.rank v := by
  induction n generalizing v with
  | zero =>
    simp only [ForestShape.ancestorAt, Option.some.injEq] at h
    subst h
    simp
  | succ n ih =>
    rw [ancestorAt_succ] at h
    rcases hp : S.parent v with _ | w
    · rw [hp] at h
      simp at h
    · rw [hp] at h
      have h1 := ih h
      have h2 := S.rank_lt v w hp
      omega

variable {S}

theorem isAncestor_refl (v : S.Node) : S.IsAncestor v v := ⟨0, rfl⟩

theorem isAncestor_trans {u w v : S.Node} (h₁ : S.IsAncestor u w) (h₂ : S.IsAncestor w v) :
    S.IsAncestor u v := by
  obtain ⟨m, hm⟩ := h₁
  obtain ⟨n, hn⟩ := h₂
  exact ⟨n + m, by rw [ancestorAt_add, hn]; exact hm⟩

theorem isAncestor_of_parent {v w : S.Node} (h : S.parent v = some w) : S.IsAncestor w v :=
  ⟨1, by rw [ancestorAt_succ, h]; rfl⟩

theorem rank_le_of_isAncestor {u v : S.Node} (h : S.IsAncestor u v) : S.rank u ≤ S.rank v := by
  obtain ⟨n, hn⟩ := h
  have := rank_add_le_of_ancestorAt S hn
  omega

theorem eq_of_isAncestor_of_rank_le {u v : S.Node} (h : S.IsAncestor u v)
    (hr : S.rank v ≤ S.rank u) : u = v := by
  obtain ⟨n, hn⟩ := h
  have := rank_add_le_of_ancestorAt S hn
  have hn0 : n = 0 := by omega
  subst hn0
  simpa [ForestShape.ancestorAt] using hn.symm

theorem isAncestor_antisymm {u v : S.Node} (h₁ : S.IsAncestor u v) (h₂ : S.IsAncestor v u) :
    u = v :=
  eq_of_isAncestor_of_rank_le h₁ (rank_le_of_isAncestor h₂)

theorem isAncestor_iff {u v : S.Node} :
    S.IsAncestor u v ↔ u = v ∨ ∃ w, S.parent v = some w ∧ S.IsAncestor u w := by
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero =>
      left
      simpa [ForestShape.ancestorAt] using hn.symm
    | succ n =>
      right
      rw [ancestorAt_succ] at hn
      rcases hp : S.parent v with _ | w
      · rw [hp] at hn
        simp at hn
      · rw [hp] at hn
        exact ⟨w, rfl, n, hn⟩
  · rintro (rfl | ⟨w, hw, huw⟩)
    · exact isAncestor_refl u
    · exact isAncestor_trans huw (isAncestor_of_parent hw)

theorem isAncestor_of_parent_iff {u v w : S.Node} (hv : S.parent v = some w) :
    S.IsAncestor u v ↔ u = v ∨ S.IsAncestor u w := by
  rw [isAncestor_iff]
  constructor
  · rintro (h | ⟨w', hw', h⟩)
    · exact Or.inl h
    · rw [hv] at hw'
      cases hw'
      exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨w, hv, h⟩

theorem isAncestor_of_root_iff {u v : S.Node} (hv : S.parent v = none) :
    S.IsAncestor u v ↔ u = v := by
  rw [isAncestor_iff]
  constructor
  · rintro (h | ⟨w, hw, _⟩)
    · exact h
    · rw [hv] at hw
      cases hw
  · exact Or.inl

theorem isAncestor_total {u u' w : S.Node} (h : S.IsAncestor u w) (h' : S.IsAncestor u' w) :
    S.IsAncestor u u' ∨ S.IsAncestor u' u := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := h'
  rcases le_total n m with hnm | hnm
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    rw [ancestorAt_add, hn] at hm
    exact Or.inr ⟨k, hm⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    rw [ancestorAt_add, hm] at hn
    exact Or.inl ⟨k, hn⟩

theorem isAncestor_of_rank_le {u u' w : S.Node} (h : S.IsAncestor u w) (h' : S.IsAncestor u' w)
    (hr : S.rank u ≤ S.rank u') : S.IsAncestor u u' := by
  rcases isAncestor_total h h' with h1 | h1
  · exact h1
  · rw [eq_of_isAncestor_of_rank_le h1 hr]
    exact isAncestor_refl u

theorem exists_root (v : S.Node) : ∃ ρ, S.parent ρ = none ∧ S.IsAncestor ρ v := by
  induction hk : S.rank v using Nat.strong_induction_on generalizing v with
  | _ k ih =>
    rcases hp : S.parent v with _ | w
    · exact ⟨v, hp, isAncestor_refl v⟩
    · obtain ⟨ρ, hρ, hρw⟩ := ih (S.rank w) (hk ▸ S.rank_lt v w hp) w rfl
      exact ⟨ρ, hρ, isAncestor_trans hρw (isAncestor_of_parent hp)⟩

theorem mem_segment {u v w : S.Node} :
    w ∈ S.segment u v ↔ S.IsAncestor u w ∧ S.IsAncestor w v := by
  simp [ForestShape.segment]

theorem segment_self (v : S.Node) : S.segment v v = {v} := by
  ext w
  rw [mem_segment, mem_singleton]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact (isAncestor_antisymm h₁ h₂).symm
  · rintro rfl
    exact ⟨isAncestor_refl w, isAncestor_refl w⟩

theorem mem_segment_of_parent {a v w x : S.Node} (hv : S.parent v = some w)
    (hx : x ∈ S.segment a v) : x = v ∨ x ∈ S.segment a w := by
  rw [mem_segment] at hx ⊢
  rcases (isAncestor_of_parent_iff hv).1 hx.2 with h | h
  · exact Or.inl h
  · exact Or.inr ⟨hx.1, h⟩

theorem segment_of_parent {a v w : S.Node} (hv : S.parent v = some w) (ha : S.IsAncestor a w) :
    S.segment a v = insert v (S.segment a w) := by
  ext x
  rw [mem_insert]
  constructor
  · exact mem_segment_of_parent hv
  · rintro (rfl | hx)
    · exact mem_segment.2 ⟨isAncestor_trans ha (isAncestor_of_parent hv), isAncestor_refl x⟩
    · rw [mem_segment] at hx ⊢
      exact ⟨hx.1, isAncestor_trans hx.2 (isAncestor_of_parent hv)⟩

theorem not_mem_segment_of_parent {a v w : S.Node} (hv : S.parent v = some w) :
    v ∉ S.segment a w := by
  intro h
  have h1 := rank_le_of_isAncestor (mem_segment.1 h).2
  have h2 := S.rank_lt v w hv
  omega

end Shape

end B0206.Interpolation
