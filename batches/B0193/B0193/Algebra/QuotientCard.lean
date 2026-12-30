module

public import B0193.Statements.Main

public section

namespace B0193

open Submodule

variable {R S M Y : Type} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup Y] [Module S Y]

theorem quotient_card_of_cover (p a : ℕ) (V : Submodule R M) (W : Submodule S Y)
    (f : M →+ Y) (hf : ∀ x ∈ V, f x ∈ W)
    (hz : ∃ z : Fin (p ^ a) → Y, ∀ y : Y, ∃ i x u, y = z i + f x + p • u)
    [Finite (M ⧸ (V ⊔ multiples p R M))] :
    Finite (Y ⧸ (W ⊔ multiples p S Y)) ∧ Nat.card (Y ⧸ (W ⊔ multiples p S Y)) ≤
      p ^ a * Nat.card (M ⧸ (V ⊔ multiples p R M)) := by
  let A := V ⊔ multiples p R M
  let B := W ⊔ multiples p S Y
  have hp (y : Y) : B.mkQ (p • y) = 0 := by
    apply (Submodule.Quotient.mk_eq_zero B).mpr
    apply mem_sup_right
    rw [← Nat.cast_smul_eq_nsmul S]
    exact smul_mem_smul (Ideal.mem_span_singleton_self _) mem_top
  have h (x : M) (hx : x ∈ A) : B.mkQ (f x) = 0 := by
    obtain ⟨v, hv, w, hw, rfl⟩ := mem_sup.mp hx
    unfold multiples at hw
    rw [ideal_span_singleton_smul, mem_smul_pointwise_iff_exists] at hw
    obtain ⟨u, _, rfl⟩ := hw
    rw [map_add, Nat.cast_smul_eq_nsmul, map_nsmul, map_add, hp, add_zero]
    exact (Submodule.Quotient.mk_eq_zero B).mpr (mem_sup_left (hf v hv))
  obtain ⟨z, hz⟩ := hz
  choose b hb using A.mkQ_surjective
  let g : Fin (p ^ a) × (M ⧸ A) → Y ⧸ B := fun w => B.mkQ (z w.1 + f (b w.2))
  have hg : Function.Surjective g := by
    intro w
    obtain ⟨y, rfl⟩ := B.mkQ_surjective w
    obtain ⟨i, x, u, rfl⟩ := hz y
    refine ⟨(i, A.mkQ x), ?_⟩
    have he := h (b (A.mkQ x) - x) (by
      apply (Submodule.Quotient.mk_eq_zero A).mp
      change A.mkQ _ = 0
      rw [map_sub, hb, sub_self])
    rw [map_sub, map_sub, sub_eq_zero] at he
    change B.mkQ (z i + f (b (A.mkQ x))) = _
    rw [map_add, he, map_add B.mkQ, hp, add_zero, map_add]
  have hc := Nat.card_le_card_of_surjective g hg
  rw [Nat.card_prod, Nat.card_fin] at hc
  exact ⟨Finite.of_surjective g hg, hc⟩

theorem quotient_card_of_annihilation (S : Type) [CommRing S] [Module S Y]
    (p : ℕ) (t : R) (f : M →+ Y)
    (hf : Function.Surjective f) (ht : ∀ x, f (t • x) = 0)
    [Finite (M ⧸ (Ideal.span {(p : R), t} • (⊤ : Submodule R M)))] :
    Finite (Y ⧸ multiples p S Y) ∧ Nat.card (Y ⧸ multiples p S Y) ≤
      Nat.card (M ⧸ (Ideal.span {(p : R), t} • (⊤ : Submodule R M))) := by
  let A := Ideal.span {(p : R), t} • (⊤ : Submodule R M)
  let B := multiples p S Y
  choose b hb using A.mkQ_surjective
  let g : (M ⧸ A) → Y ⧸ B := fun x => B.mkQ (f (b x))
  have hg : Function.Surjective g := by
    intro w
    obtain ⟨y, rfl⟩ := B.mkQ_surjective w
    obtain ⟨x, rfl⟩ := hf y
    refine ⟨A.mkQ x, ?_⟩
    have aux (z : M) (hz : z ∈ A) : f z ∈ B := by
      unfold A at hz
      rw [Ideal.span_insert, Submodule.sup_smul] at hz
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_sup.mp hz
      rw [ideal_span_singleton_smul, mem_smul_pointwise_iff_exists] at hu hv
      obtain ⟨a, _, rfl⟩ := hu
      obtain ⟨d, _, rfl⟩ := hv
      rw [map_add, ht, add_zero, Nat.cast_smul_eq_nsmul, map_nsmul,
        ← Nat.cast_smul_eq_nsmul S]
      exact smul_mem_smul (Ideal.mem_span_singleton_self _) mem_top
    change B.mkQ (f (b (A.mkQ x))) = B.mkQ (f x)
    rw [← sub_eq_zero, ← map_sub, ← map_sub]
    apply (Submodule.Quotient.mk_eq_zero B).mpr
    apply aux
    apply (Submodule.Quotient.mk_eq_zero A).mp
    change A.mkQ _ = 0
    rw [map_sub, hb, sub_self]
  exact ⟨Finite.of_surjective g hg, Nat.card_le_card_of_surjective g hg⟩

end B0193
