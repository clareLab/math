module

public import B0194.Lemmas
public import Mathlib.GroupTheory.FiniteAbelian.Basic

@[expose] public noncomputable section

namespace B0194

universe u

open Filter

theorem abelianization_map_surjective {G H : Type*} [Group G] [Group H] (f : G →* H)
    (hf : Function.Surjective f) : Function.Surjective (Group.Abelianization.map f) := by
  intro y
  obtain ⟨h, rfl⟩ := Group.Abelianization.surjective_of H y
  obtain ⟨g, rfl⟩ := hf h
  exact ⟨Group.Abelianization.of g, Group.Abelianization.map_of f g⟩

theorem exists_surjective_int_of_infinite (A : Type*) [CommGroup A] [Group.FG A] [Infinite A] :
    ∃ f : A →* Multiplicative ℤ, Function.Surjective f := by
  obtain ⟨ι, j, _, _, p, hp, e, ⟨φ⟩⟩ := CommGroup.equiv_free_prod_prod_multiplicative_zmod A
  rcases isEmpty_or_nonempty j with hj | hj
  · exfalso
    have : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
    have : Finite A := Finite.of_equiv _ φ.symm.toEquiv
    exact not_finite A
  · obtain ⟨j₀⟩ := hj
    refine ⟨((Pi.evalMonoidHom (fun _ : j => Multiplicative ℤ) j₀).comp
      (MonoidHom.fst _ _)).comp φ.toMonoidHom, fun z => ⟨φ.symm (fun _ => z, 1), ?_⟩⟩
    simp

theorem exists_surjective_int_of_infinite_abelianization {G : Type*} [Group G] [Group.FG G]
    (hG : Infinite (Group.Abelianization G)) :
    ∃ f : G →* Multiplicative ℤ, Function.Surjective f := by
  have : Group.FG (Group.Abelianization G) :=
    Group.fg_of_surjective (Group.Abelianization.surjective_of G)
  obtain ⟨f, hf⟩ := exists_surjective_int_of_infinite (Group.Abelianization G)
  exact ⟨f.comp Group.Abelianization.of, hf.comp (Group.Abelianization.surjective_of G)⟩

theorem FiniteQuotientFamily.locallyIndicable {G I : Type u} [Group G]
    (P : FiniteQuotientFamily G I) {l : Filter I} [l.NeBot] (hP : P.Growing l) :
    LocallyIndicable G := by
  intro H hH hfg
  have : Group.FG H := (Group.fg_iff_subgroup_fg H).2 hfg
  apply exists_surjective_int_of_infinite_abelianization
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  have hb : ∀ i, Nat.card (Group.Abelianization (H.map (P.π i))) ≤
      Nat.card (Group.Abelianization H) := fun i =>
    Nat.card_le_card_of_surjective _
      (abelianization_map_surjective _ ((P.π i).subgroupMap_surjective H))
  obtain ⟨i, hi⟩ :=
    ((hP H hH hfg).eventually_gt_atTop (Nat.card (Group.Abelianization H))).exists
  exact absurd (hb i) (not_le.2 hi)

end B0194
