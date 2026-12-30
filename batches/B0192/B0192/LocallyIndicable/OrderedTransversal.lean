module

public import B0192.LocallyIndicable.OrderedRelators

@[expose] public section

namespace B0192

variable {P : Type*} [Group P]

def StrictlyOrderedTranslates (H : Subgroup P) (A S : Finset P) (d : P → ℕ) : Prop :=
  (∀ a ∈ A, ∀ b ∈ A, ∀ x ∈ S, ∀ y ∈ S,
    d (a * x) = d (b * y) ↔ a * x * (b * y)⁻¹ ∈ H) ∧
  ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
    (∀ x ∈ S, d (a * x) < d (b * x)) ∨ ∀ x ∈ S, d (b * x) < d (a * x)

theorem exists_ordered_transversal (H : Subgroup P) (A S : Finset P) (hs : S.Nonempty)
    (d : P → ℕ) (hd : ∀ a ∈ A, ∀ b ∈ A, ∀ x ∈ S, ∀ y ∈ S,
      (d (a * x) = d (b * y) ↔ a * x * (b * y)⁻¹ ∈ H) ∧
      (d (a * x) < d (b * x) ↔ d (a * y) < d (b * y))) :
    ∃ B : Finset P, B ⊆ A ∧ StrictlyOrderedTranslates H B S d ∧
      ∀ a ∈ A, ∃ b ∈ B, a * b⁻¹ ∈ H := by
  classical
  obtain ⟨s, hs⟩ := hs
  let f (a : P) := d (a * s)
  let U := A.image f
  choose v hv he using fun i : U => Finset.mem_image.mp i.2
  let B := Finset.univ.image v
  have hb : B ⊆ A := by
    intro b h
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    exact hv i
  have hi (a) (ha : a ∈ B) (b) (hb : b ∈ B) (h : f a = f b) : a = b := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    exact congrArg v (Subtype.ext ((he i).symm.trans (h.trans (he j))))
  refine ⟨B, hb, ⟨fun a ha b h x hx y hy => (hd a (hb ha) b (hb h) x hx y hy).1, ?_⟩, ?_⟩
  · intro a ha b h hn
    rcases lt_or_gt_of_ne (mt (hi a ha b h) hn) with hl | hl
    · exact Or.inl fun x hx => (hd a (hb ha) b (hb h) s hs x hx).2.mp hl
    exact Or.inr fun x hx => (hd b (hb h) a (hb ha) s hs x hx).2.mp hl
  intro a ha
  let i : U := ⟨f a, Finset.mem_image_of_mem f ha⟩
  refine ⟨v i, Finset.mem_image_of_mem v (Finset.mem_univ _), ?_⟩
  have hh := (hd a ha (v i) (hv i) s hs s hs).1.mp (he i).symm
  rwa [mul_inv_rev, ← mul_assoc, mul_inv_cancel_right] at hh

theorem StrictlyOrderedTranslates.exists_extrema {H : Subgroup P} {A S : Finset P}
    {d : P → ℕ} (h : StrictlyOrderedTranslates H A S d) (ha : A.Nonempty) (hs : S.Nonempty) :
    ∃ a ∈ A, ∃ x ∈ S, ∃ y ∈ S,
      (∀ z ∈ S, d (a * x) ≤ d (a * z) ∧ d (a * z) ≤ d (a * y)) ∧
      ∀ b ∈ A, b ≠ a → d (b * x) < d (a * x) ∧ ∀ z ∈ S, d (b * z) < d (a * y) := by
  obtain ⟨s, ht⟩ := hs
  have hs : S.Nonempty := ⟨s, ht⟩
  obtain ⟨a, ha, hm⟩ := Finset.exists_max_image A (fun b => d (b * s)) ha
  obtain ⟨x, hx, hl⟩ := Finset.exists_min_image S (fun z => d (a * z)) hs
  obtain ⟨y, hy, hu⟩ := Finset.exists_max_image S (fun z => d (a * z)) hs
  refine ⟨a, ha, x, hx, y, hy, fun z hz => ⟨hl z hz, hu z hz⟩, ?_⟩
  intro b hb hn
  have hh := (h.2 b hb a ha hn).resolve_right (fun hk => (hm b hb).not_gt (hk s ht))
  exact ⟨hh x hx, fun z hz => (hh z hz).trans_le (hu z hz)⟩

end B0192
