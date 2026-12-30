module

public import B0190.Pictures.Tables
public import B0190.Pictures.Levels
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace B0190

noncomputable section

open Statements.Diagram

variable {ι X Y Z W : Type*}

def matchingEquiv [Finite X] [Finite Y] (h : Nat.card X = Nat.card Y) : X ≃ Y := by
  letI := Fintype.ofFinite X
  letI := Fintype.ofFinite Y
  exact Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using h)

def disjointUnionEmbedding (A : ι → Set X) (Z : Type*)
    (ha : ∀ i j x, x ∈ A i → x ∈ A j → i = j) :
    (Σ i, A i × Z) ↪ X × Z where
  toFun p := (p.2.1.val, p.2.2)
  inj' := by
    rintro ⟨i, ⟨x, hx⟩, z⟩ ⟨j, ⟨y, hy⟩, w⟩ he
    change (x, z) = (y, w) at he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    obtain rfl := ha _ _ _ hx hy
    rfl

theorem exists_block_equiv [Finite X] [Finite Y] [Finite Z] [Finite W]
    (A : ι → Set X) (B : ι → Set Y)
    (ha : ∀ i j x, x ∈ A i → x ∈ A j → i = j)
    (hb : ∀ i j y, y ∈ B i → y ∈ B j → i = j)
    (h : Nat.card X * Nat.card Z = Nat.card Y * Nat.card W)
    (he : ∀ i, Nat.card (A i) * Nat.card Z = Nat.card (B i) * Nat.card W) :
    ∃ e : X × Z ≃ Y × W, ∀ i p, (e p).1 ∈ B i ↔ p.1 ∈ A i := by
  let f := disjointUnionEmbedding A Z ha
  let g := disjointUnionEmbedding B W hb
  let d (i : ι) : A i × Z ≃ B i × W := matchingEquiv (by rw [Nat.card_prod, Nat.card_prod, he])
  let D := Equiv.sigmaCongrRight d
  let e₀ : X × Z ≃ Y × W := matchingEquiv (by rw [Nat.card_prod, Nat.card_prod, h])
  obtain ⟨e, ht⟩ := exists_equiv_of_injective e₀ f (g ∘ D) f.injective
    (g.injective.comp D.injective)
  refine ⟨e, fun i p => ⟨fun hp => ?_, fun hp => ?_⟩⟩
  · let q : B i × W := (⟨(e p).1, hp⟩, (e p).2)
    have heq : f ⟨i, (d i).symm q⟩ = p := by
      apply e.injective
      rw [ht]
      change g ⟨i, d i ((d i).symm q)⟩ = e p
      rw [Equiv.apply_symm_apply]
      rfl
    rw [← heq]
    exact ((d i).symm q).1.property
  · let q : A i × Z := (⟨p.1, hp⟩, p.2)
    have heq : e p = g ⟨i, d i q⟩ := ht ⟨i, q⟩
    rw [heq]
    exact (d i q).1.property

theorem exists_level_equiv [Finite X] [Finite Y] (A : ι → Set X) (B : ι → Set Y)
    (ha : ∀ i j x, x ∈ A i → x ∈ A j → i = j)
    (hb : ∀ i j y, y ∈ B i → y ∈ B j → i = j)
    (hy : 0 < Nat.card Y)
    (he : ∀ i, Nat.card (A i) * Nat.card Y = Nat.card (B i) * Nat.card X)
    {M j : ℕ} (hj : j < M) :
    ∃ e : X × Fin (levelDimension (Nat.card X) (Nat.card Y) M j) ≃
        Y × Fin (levelDimension (Nat.card X) (Nat.card Y) M (j + 1)),
      ∀ i p, (e p).1 ∈ B i ↔ p.1 ∈ A i := by
  apply exists_block_equiv A B ha hb
  · simp only [Nat.card_fin]
    exact levelDimension_balance _ _ hj
  · intro i
    simp only [Nat.card_fin]
    apply Nat.eq_of_mul_eq_mul_left hy
    calc
      _ = Nat.card (A i) * Nat.card Y *
          levelDimension (Nat.card X) (Nat.card Y) M j := by ring
      _ = Nat.card (B i) * (Nat.card X *
          levelDimension (Nat.card X) (Nat.card Y) M j) := by rw [he, mul_assoc]
      _ = _ := by rw [levelDimension_balance _ _ hj]; ring

end

end B0190
