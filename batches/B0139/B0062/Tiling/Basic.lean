module

public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Complement
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace B0062

noncomputable section

def bdry {G : Type*} [Group G] [DecidableEq G] (E T : Finset G) : Finset G :=
  T.filter fun x => ∃ e ∈ E, e * x ∉ T

def Invariant {G : Type*} [Group G] [DecidableEq G] (E : Finset G) (δ : ℝ) (T : Finset G) :
    Prop :=
  T.Nonempty ∧ ((bdry E T).card : ℝ) ≤ δ * T.card

def IsTiling {G : Type*} [Group G] (T : Finset G) (C : Set G) : Prop :=
  ∀ g : G, ∃! p : G × G, p.1 ∈ T ∧ p.2 ∈ C ∧ p.1 * p.2 = g

def HasFolnerTilings (G : Type*) [Group G] [DecidableEq G] : Prop :=
  ∀ (E : Finset G) (δ : ℝ), 0 < δ → ∃ (T : Finset G) (C : Set G), IsTiling T C ∧ Invariant E δ T

section

variable {G : Type*} [Group G] [DecidableEq G]

theorem mem_bdry {E T : Finset G} {x : G} : x ∈ bdry E T ↔ x ∈ T ∧ ∃ e ∈ E, e * x ∉ T := by
  rw [bdry, Finset.mem_filter]

theorem bdry_mono {E E' : Finset G} (h : E ⊆ E') (T : Finset G) : bdry E T ⊆ bdry E' T := by
  intro x hx
  rw [mem_bdry] at hx ⊢
  obtain ⟨hxT, e, he, hex⟩ := hx
  exact ⟨hxT, e, h he, hex⟩

theorem card_bdry_mono {E E' : Finset G} (h : E ⊆ E') (T : Finset G) :
    (bdry E T).card ≤ (bdry E' T).card :=
  Finset.card_le_card (bdry_mono h T)

omit [DecidableEq G] in
theorem isTiling_of_isComplement {T : Finset G} {C : Set G}
    (h : Subgroup.IsComplement (T : Set G) C) : IsTiling T C := by
  intro g
  obtain ⟨⟨⟨t, ht⟩, ⟨c, hc⟩⟩, hp, hu⟩ := h.existsUnique g
  refine ⟨(t, c), ⟨ht, hc, hp⟩, ?_⟩
  rintro ⟨t', c'⟩ ⟨ht', hc', hp'⟩
  have h1 := hu (⟨t', ht'⟩, ⟨c', hc'⟩) hp'
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at h1
  rw [h1.1, h1.2]

omit [DecidableEq G] in
theorem IsTiling.image {G' : Type*} [Group G'] [DecidableEq G'] {T : Finset G} {C : Set G}
    (h : IsTiling T C) (e : G ≃* G') : IsTiling (T.image e) (e '' C) := by
  intro g
  obtain ⟨⟨t, c⟩, ⟨ht, hc, htc⟩, hu⟩ := h (e.symm g)
  change t ∈ T at ht
  change c ∈ C at hc
  change t * c = e.symm g at htc
  refine ⟨(e t, e c), ⟨Finset.mem_image_of_mem _ ht, ⟨c, hc, rfl⟩, ?_⟩, ?_⟩
  · show e t * e c = g
    rw [← map_mul, htc, MulEquiv.apply_symm_apply]
  · rintro ⟨t', c'⟩ ⟨ht', hc', htc'⟩
    change t' ∈ T.image e at ht'
    change c' ∈ e '' C at hc'
    change t' * c' = g at htc'
    obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp ht'
    obtain ⟨c₁, hc₁, rfl⟩ := hc'
    have h2 : t₁ * c₁ = e.symm g := by
      apply e.injective
      rw [map_mul, MulEquiv.apply_symm_apply]
      exact htc'
    have h3 := hu (t₁, c₁) ⟨ht₁, hc₁, h2⟩
    simp only [Prod.mk.injEq] at h3
    rw [h3.1, h3.2]

theorem HasFolnerTilings.of_mulEquiv {G' : Type*} [Group G'] [DecidableEq G'] (e : G ≃* G')
    (h : HasFolnerTilings G) : HasFolnerTilings G' := by
  intro E δ hδ
  obtain ⟨T, C, hTC, hne, hT⟩ := h (E.image e.symm) δ hδ
  refine ⟨T.image e, e '' C, hTC.image e, ?_, ?_⟩
  · obtain ⟨t, ht⟩ := hne
    exact ⟨e t, Finset.mem_image_of_mem _ ht⟩
  · have hsub : bdry E (T.image e) ⊆ (bdry (E.image e.symm) T).image e := by
      intro x hx
      rw [mem_bdry] at hx
      obtain ⟨hxT, a, ha, hax⟩ := hx
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hxT
      refine Finset.mem_image.mpr ⟨t, ?_, rfl⟩
      rw [mem_bdry]
      refine ⟨ht, e.symm a, Finset.mem_image_of_mem _ ha, fun hin => hax ?_⟩
      exact Finset.mem_image.mpr ⟨e.symm a * t, hin, by rw [map_mul, MulEquiv.apply_symm_apply]⟩
    have h1 : ((bdry E (T.image e)).card : ℝ) ≤ (bdry (E.image e.symm) T).card := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_image_of_injective _ e.injective]
    linarith [hT]

end

end

end B0062
