module

public import B0189.Incidence.Gram

@[expose] public section

namespace B0189.Length

open CategoryTheory CategoryTheory.Limits

variable {C : Type} [SmallCategory C] [Abelian C] {W K D : C} (l : Length C)

theorem column_form (z r e : K ⟶ D) (p : D ⟶ K) (P v : K ⟶ K)
    (hP : P ≫ P = P) (hs : z = v ≫ r + (z ≫ p) ≫ e)
    (hz : v ≫ P + (z ≫ p) ≫ (𝟙 K - P) = 0) :
    z = (v + z ≫ p) ≫ ((𝟙 K - P) ≫ r + P ≫ e) := by
  have hv := congrArg (fun t => t ≫ P) hz
  rw [Preadditive.add_comp, Category.assoc, hP, Category.assoc (z ≫ p),
    Preadditive.sub_comp, Category.id_comp, hP, sub_self, comp_zero, add_zero, zero_comp] at hv
  rw [hv, zero_add] at hz
  have he : (z ≫ p) ≫ P = z ≫ p := by
    rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero] at hz
    exact hz.symm
  rw [Preadditive.comp_add, ← Category.assoc _ (𝟙 K - P), ← Category.assoc _ P,
    Preadditive.add_comp, Preadditive.add_comp _ _ _ _ _ P, hv, he, hz, zero_add, add_zero,
    Preadditive.comp_sub, Category.comp_id, hv, sub_zero, ← hs]

theorem row_form (u w p : D ⟶ K) (e : K ⟶ D) (P v : K ⟶ K)
    (hP : P ≫ P = P) (hs : u = w ≫ v + p ≫ e ≫ u)
    (hz : P ≫ v + (𝟙 K - P) ≫ e ≫ u = 0) :
    u = (w ≫ (𝟙 K - P) + p ≫ P) ≫ (v + e ≫ u) := by
  have hv := congrArg (fun t => P ≫ t) hz
  rw [Preadditive.comp_add, ← Category.assoc, hP, ← Category.assoc P (𝟙 K - P),
    Preadditive.comp_sub, Category.comp_id, hP, sub_self, zero_comp, add_zero, comp_zero] at hv
  rw [hv, zero_add] at hz
  have he : P ≫ e ≫ u = e ≫ u := by
    rw [Preadditive.sub_comp, Category.id_comp, sub_eq_zero] at hz
    exact hz.symm
  rw [Preadditive.add_comp, Category.assoc, Category.assoc p, Preadditive.comp_add (f := P),
    Preadditive.comp_add _ _ _ (𝟙 K - P), hv, he, hz, zero_add, add_zero,
    Preadditive.sub_comp, Category.id_comp, hv, sub_zero, ← hs]

include l

theorem column_transfer (z r e : K ⟶ D) (p : D ⟶ K) (P v : K ⟶ K) (b : D ⟶ W)
    [Mono z] (hP : P ≫ P = P) (hs : z = v ≫ r + (z ≫ p) ≫ e)
    (hz : v ≫ P + (z ≫ p) ≫ (𝟙 K - P) = 0) (hb : z ≫ b = 0) :
    ((𝟙 K - P) ≫ r + P ≫ e) ≫ b = 0 := by
  have hf := column_form z r e p P v hP hs hz
  have := mono_of_mono_fac hf.symm
  have := l.iso_of_mono (v + z ≫ p) le_rfl
  apply (cancel_epi (v + z ≫ p)).mp
  rw [← Category.assoc, ← hf, hb, comp_zero]

theorem row_transfer (u w p : D ⟶ K) (e : K ⟶ D) (P v : K ⟶ K) (a : W ⟶ D)
    [Epi u] (hP : P ≫ P = P) (hs : u = w ≫ v + p ≫ e ≫ u)
    (hz : P ≫ v + (𝟙 K - P) ≫ e ≫ u = 0) (ha : a ≫ u = 0) :
    a ≫ (w ≫ (𝟙 K - P) + p ≫ P) = 0 := by
  have hf := row_form u w p e P v hP hs hz
  have := epi_of_epi_fac hf.symm
  have := l.iso_of_epi (v + e ≫ u) le_rfl
  apply (cancel_mono (v + e ≫ u)).mp
  rw [Category.assoc, ← hf, ha, zero_comp]

end B0189.Length
