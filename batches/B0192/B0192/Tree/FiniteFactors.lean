module

public import B0192.Tree.PushoutQuotient

public section

namespace B0192

universe u

open Monoid.Coprod

variable {A B : Type u} [Group A] [Group B]

theorem coprodMap_range_mono {U U' : Subgroup A} {V V' : Subgroup B}
    (hu : U ≤ U') (hv : V ≤ V') :
    (coprodMap U.subtype V.subtype).range ≤ (coprodMap U'.subtype V'.subtype).range := by
  rintro _ ⟨x, rfl⟩
  induction x using Monoid.Coprod.induction_on with
  | inl a => exact ⟨inl (Subgroup.inclusion hu a), rfl⟩
  | inr b => exact ⟨inr (Subgroup.inclusion hv b), rfl⟩
  | mul x y hx hy =>
    rw [map_mul]
    exact Subgroup.mul_mem _ hx hy

theorem exists_fg_factors (x : Monoid.Coprod A B) :
    ∃ (U : Subgroup A) (V : Subgroup B), U.FG ∧ V.FG ∧
      x ∈ (coprodMap U.subtype V.subtype).range := by
  induction x using Monoid.Coprod.induction_on with
  | inl a =>
    exact ⟨Subgroup.closure {a}, Subgroup.closure ∅,
      (Subgroup.fg_iff _).mpr ⟨_, rfl, Set.finite_singleton _⟩,
      (Subgroup.fg_iff _).mpr ⟨_, rfl, Set.finite_empty⟩,
      inl ⟨a, Subgroup.subset_closure (Set.mem_singleton _)⟩, rfl⟩
  | inr b =>
    exact ⟨Subgroup.closure ∅, Subgroup.closure {b},
      (Subgroup.fg_iff _).mpr ⟨_, rfl, Set.finite_empty⟩,
      (Subgroup.fg_iff _).mpr ⟨_, rfl, Set.finite_singleton _⟩,
      inr ⟨b, Subgroup.subset_closure (Set.mem_singleton _)⟩, rfl⟩
  | mul x y hx hy =>
    obtain ⟨U, V, hu, hv, hx⟩ := hx
    obtain ⟨W, Z, hw, hz, hy⟩ := hy
    exact ⟨U ⊔ W, V ⊔ Z, hu.sup hw, hv.sup hz, Subgroup.mul_mem _
      (coprodMap_range_mono le_sup_left le_sup_left hx)
      (coprodMap_range_mono le_sup_right le_sup_right hy)⟩

theorem exists_fg_factors_of_finite (s : Finset (Monoid.Coprod A B)) :
    ∃ (U : Subgroup A) (V : Subgroup B), U.FG ∧ V.FG ∧
      ∀ x ∈ s, x ∈ (coprodMap U.subtype V.subtype).range := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨U, V, hu, hv, _⟩ := exists_fg_factors (1 : Monoid.Coprod A B)
    exact ⟨U, V, hu, hv, by simp⟩
  | @insert x s _ ih =>
    obtain ⟨U, V, hu, hv, hx⟩ := exists_fg_factors x
    obtain ⟨W, Z, hw, hz, hy⟩ := ih
    refine ⟨U ⊔ W, V ⊔ Z, hu.sup hw, hv.sup hz, fun y h => ?_⟩
    rcases Finset.mem_insert.mp h with rfl | h
    · exact coprodMap_range_mono le_sup_left le_sup_left hx
    exact coprodMap_range_mono le_sup_right le_sup_right (hy y h)

theorem exists_fg_factors_of_quotient (w : Monoid.Coprod A B)
    (L : Subgroup (Monoid.Coprod A B ⧸ Subgroup.normalClosure {w})) (hl : L.FG) :
    let q := QuotientGroup.mk' (Subgroup.normalClosure {w})
    ∃ (U : Subgroup A) (V : Subgroup B) (v : Monoid.Coprod U V), U.FG ∧ V.FG ∧
      coprodMap U.subtype V.subtype v = w ∧
      L ≤ (q.comp (coprodMap U.subtype V.subtype)).range := by
  classical
  intro q
  obtain ⟨s, hs, hf⟩ := (Subgroup.fg_iff L).mp hl
  let t := hf.toFinset
  have ht : Subgroup.closure (t : Set _) = L := by simpa [t] using hs
  choose b hb using fun x : t => QuotientGroup.mk_surjective x.val
  obtain ⟨U, V, hu, hv, he⟩ := exists_fg_factors_of_finite (insert w (Finset.univ.image b))
  obtain ⟨v, h⟩ := he w (Finset.mem_insert_self _ _)
  refine ⟨U, V, v, hu, hv, h, ?_⟩
  rw [← ht, Subgroup.closure_le]
  intro x hx
  let z : t := ⟨x, hx⟩
  obtain ⟨y, hy⟩ := he (b z) (Finset.mem_insert.mpr (.inr (Finset.mem_image.mpr
    ⟨z, Finset.mem_univ _, rfl⟩)))
  exact ⟨y, (congrArg q hy).trans (hb z)⟩

end B0192
