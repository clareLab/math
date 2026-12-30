module

public import B0192.Tree.HNN

public section

namespace B0192

universe u

variable {ι G : Type u} [Group G] (g : ι → G) (s : Set ι) (t : ι)

theorem adjoin_generator_induction (A B : Subgroup G) (hab : A ≤ B)
    (ha : ∀ i ∈ s, g i ∈ A) (ht : g t ∈ B) (hb : B = Subgroup.closure (g '' insert t s))
    (S : B → Prop) (h1 : S 1)
    (hl : ∀ p x, S p → S (p * Subgroup.inclusion hab x))
    (hp : ∀ p, S p → S (p * ⟨g t, ht⟩)) (hn : ∀ p, S p → S (p * (⟨g t, ht⟩ : B)⁻¹)) :
    ∀ x, S x := by
  let L : Subgroup G :=
    { carrier := {x | ∃ hx : x ∈ B, ∀ p : B, S (p * ⟨x, hx⟩) ↔ S p}
      one_mem' := ⟨B.one_mem, fun p => by change S (p * 1) ↔ _; rw [mul_one]⟩
      mul_mem' := by
        rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
        refine ⟨B.mul_mem hx hy, fun p => ?_⟩
        change S (p * ((⟨x, hx⟩ : B) * ⟨y, hy⟩)) ↔ S p
        rw [← mul_assoc, hy', hx']
      inv_mem' := by
        rintro x ⟨hx, hx'⟩
        refine ⟨B.inv_mem hx, fun p => ?_⟩
        have hh := hx' (p * (⟨x, hx⟩ : B)⁻¹)
        rw [inv_mul_cancel_right] at hh
        exact hh.symm }
  have hle : B ≤ L := by
    rw [hb, Subgroup.closure_le]
    rintro _ ⟨i, hi, rfl⟩
    rcases hi with rfl | hi
    · refine ⟨ht, fun p => ⟨fun h => ?_, hp p⟩⟩
      simpa using hn _ h
    let x : A := ⟨g i, ha i hi⟩
    refine ⟨hab (ha i hi), fun p => ⟨fun h => ?_, hl p x⟩⟩
    have hh := hl (p * Subgroup.inclusion hab x) x⁻¹ h
    rwa [map_inv, mul_inv_cancel_right] at hh
  intro x
  obtain ⟨_, hx⟩ := hle x.2
  have hh := (hx 1).mpr h1
  rwa [one_mul] at hh

theorem hom_eq_on_generated_subgroup {D : Type u} [Group D]
    (p : Subgroup.closure (g '' s) →* D) (f : G →* D)
    (h : ∀ i, ∀ hi : i ∈ s, f (g i) = p ⟨g i, Subgroup.subset_closure ⟨i, hi, rfl⟩⟩) :
    ∀ x : Subgroup.closure (g '' s), f x.val = p x := by
  rintro ⟨x, hx⟩
  change f x = p ⟨x, hx⟩
  induction hx using Subgroup.closure_induction with
  | mem y hy => obtain ⟨i, hi, rfl⟩ := hy; exact h i hi
  | one => exact (map_one f).trans (map_one p).symm
  | mul x y hx hy ih jh =>
    rw [map_mul, ih, jh]
    exact (map_mul p ⟨x, hx⟩ ⟨y, hy⟩).symm
  | inv x hx ih =>
    rw [map_inv, ih]
    exact (map_inv p ⟨x, hx⟩).symm

end B0192
