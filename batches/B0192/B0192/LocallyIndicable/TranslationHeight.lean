module

public import B0192.Propositions
public import Mathlib.GroupTheory.Finiteness

public section

namespace B0192

variable {G : Type*} [Group G]

theorem IsLocallyIndicable.exists_translation_height (hg : IsLocallyIndicable G)
    (F : Finset G) (b : G) (hn : ∃ a ∈ F, a ≠ b) (u : G) :
    ∀ U : Set G, b * u ∈ U → (∀ a ∈ F, ∀ x, a * x ∈ U ↔ b * x ∈ U) →
    ∃ (D : Set G) (d f : G → ℤ), b * u ∈ D ∧ D ⊆ U ∧ (∃ a ∈ F, f a ≠ f b) ∧
      ∀ a ∈ F, ∀ x, (a * x ∈ D ↔ b * x ∈ D) ∧
        (a * x ∈ D → d (a * x) = f a + d (b * x)) := by
  classical
  intro U hu hiU
  let T := (fun y => y * b⁻¹) '' (F : Set G)
  let L := Subgroup.closure T
  have hm (a) (ha : a ∈ F) : a * b⁻¹ ∈ L := Subgroup.subset_closure ⟨a, ha, rfl⟩
  have hl : L ≠ ⊥ := by
    obtain ⟨a, ha, h⟩ := hn
    intro he
    have hh := hm a ha
    rw [he, Subgroup.mem_bot, mul_inv_eq_one] at hh
    exact h hh
  obtain ⟨χ, hχ⟩ := hg L hl ((Subgroup.fg_iff L).mpr ⟨T, rfl, F.finite_toSet.image _⟩)
  let p (g : G) : ℤ := if h : g ∈ L then (χ ⟨g, h⟩).toAdd else 0
  have hp (g h : G) (hg : g ∈ L) (hh : h ∈ L) : p (g * h) = p g + p h := by
    simp only [p, dite_eq_left hg, dite_eq_left hh, dite_eq_left (L.mul_mem hg hh)]
    exact congrArg Multiplicative.toAdd (map_mul χ ⟨g, hg⟩ ⟨h, hh⟩)
  let f (a : G) := p (a * b⁻¹)
  have he : f b = 0 := by
    simp [f, p]
    exact map_one χ
  have hs : ∃ a ∈ F, f a ≠ f b := by
    by_contra! h
    have ht : L ≤ χ.ker.map L.subtype := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨a, ha, rfl⟩
      refine ⟨⟨_, hm a ha⟩, MonoidHom.mem_ker.mpr ?_, rfl⟩
      have h0 := (h a ha).trans he
      simp only [f, p, dite_eq_left (hm a ha)] at h0
      exact (ofAdd_toAdd _).symm.trans (congrArg Multiplicative.ofAdd h0)
    obtain ⟨z, hz⟩ := hχ (Multiplicative.ofAdd 1)
    obtain ⟨w, hw, hwz⟩ := ht z.2
    have h1 : χ z = 1 := (show w = z from Subtype.ext hwz) ▸ MonoidHom.mem_ker.mp hw
    exact one_ne_zero (ofAdd_eq_one.mp (hz.symm.trans h1))
  let v (x : G) := x * (b * u)⁻¹
  have hmU (g : G) (hg : g ∈ L) : ∀ x, g * x ∈ U ↔ x ∈ U := by
    induction hg using Subgroup.closure_induction with
    | mem g h =>
      obtain ⟨a, ha, rfl⟩ := h
      intro x
      rw [mul_assoc, hiU a ha, mul_inv_cancel_left]
    | one => simp
    | mul a b _ _ ha hb => intro x; rw [mul_assoc, ha, hb]
    | inv a _ ha => intro x; simpa using (ha (a⁻¹ * x)).symm
  refine ⟨{x | v x ∈ L}, fun x => p (v x), f, by simp [v], ?_, hs, ?_⟩
  · intro x hx
    simpa only [v, inv_mul_cancel_right] using (hmU (v x) hx (b * u)).mpr hu
  intro a ha x
  have hv : v (a * x) = a * b⁻¹ * v (b * x) := by simp [v, mul_assoc]
  have hi : v (a * x) ∈ L ↔ v (b * x) ∈ L := by
    rw [hv]
    refine ⟨fun h => ?_, L.mul_mem (hm a ha)⟩
    simpa only [inv_mul_cancel_left] using L.mul_mem (L.inv_mem (hm a ha)) h
  refine ⟨hi, fun h => ?_⟩
  change p (v (a * x)) = _
  rw [hv]
  exact hp _ _ (hm a ha) (hi.mp h)

end B0192
