module

public import B0057.Construction
public import B0057.ProductDegree

@[expose] public section

namespace B0057

open Finset Statements
open scoped BigOperators

def degreeSubgroup {V G : Type*} [AddCommGroup V] [AddCommGroup G] (ι : G →+ UnitAddCircle)
    (d : ℕ) : AddSubgroup (V → G) where
  carrier := {Q | IsNonclassicalPoly d (fun x => ι (Q x))}
  zero_mem' := by
    show IsNonclassicalPoly d (fun _ : V => ι 0)
    exact isNonclassicalPoly_const d _
  add_mem' := fun {Q Q'} hQ hQ' => by
    show IsNonclassicalPoly d (fun x => ι (Q x + Q' x))
    simpa only [map_add] using IsNonclassicalPoly.add hQ hQ'
  neg_mem' := fun {Q} hQ => by
    show IsNonclassicalPoly d (fun x => ι (-Q x))
    simpa only [map_neg, neg_one_zsmul] using IsNonclassicalPoly.zsmul hQ (-1)

theorem mem_degreeSubgroup {V G : Type*} [AddCommGroup V] [AddCommGroup G]
    {ι : G →+ UnitAddCircle} {d : ℕ} {Q : V → G} :
    Q ∈ degreeSubgroup ι d ↔ IsNonclassicalPoly d (fun x => ι (Q x)) := Iff.rfl

theorem degreeSubgroup_comp {V V' G : Type*} [AddCommGroup V] [AddCommGroup V'] [AddCommGroup G]
    {ι : G →+ UnitAddCircle} {d : ℕ} {Q : V' → G} (hQ : Q ∈ degreeSubgroup ι d) (L : V →+ V')
    (c : V') : (fun x => Q (L x + c)) ∈ degreeSubgroup ι d :=
  IsNonclassicalPoly.comp_add hQ L c

def tripleFamily {p q : ℕ} (R₁ : ∀ r, AddSubgroup ((Fin r → ZMod q) → ZMod (p ^ 2)))
    (R₂ : ∀ r, AddSubgroup ((Fin r → ZMod q) → ZMod p))
    (R₃ : ∀ r, AddSubgroup ((Fin r → ZMod q) → ZMod (p ^ 2)))
    (h₁ : ∀ {r r' : ℕ} (φ : (Fin r → ZMod q) →+ (Fin r' → ZMod q)) (c : Fin r' → ZMod q)
      {Q : (Fin r' → ZMod q) → ZMod (p ^ 2)}, Q ∈ R₁ r' → (fun t => Q (φ t + c)) ∈ R₁ r)
    (h₂ : ∀ {r r' : ℕ} (φ : (Fin r → ZMod q) →+ (Fin r' → ZMod q)) (c : Fin r' → ZMod q)
      {Q : (Fin r' → ZMod q) → ZMod p}, Q ∈ R₂ r' → (fun t => Q (φ t + c)) ∈ R₂ r)
    (h₃ : ∀ {r r' : ℕ} (φ : (Fin r → ZMod q) →+ (Fin r' → ZMod q)) (c : Fin r' → ZMod q)
      {Q : (Fin r' → ZMod q) → ZMod (p ^ 2)}, Q ∈ R₃ r' → (fun t => Q (φ t + c)) ∈ R₃ r) :
    AffineInvariantFamily q (ResidueTriple p) where
  carrier r :=
    { carrier := {V | (fun t => (V t).1) ∈ R₁ r ∧ (fun t => (V t).2.1) ∈ R₂ r ∧
        (fun t => (V t).2.2) ∈ R₃ r}
      zero_mem' := And.intro (R₁ r).zero_mem (And.intro (R₂ r).zero_mem (R₃ r).zero_mem)
      add_mem' := fun ha hb => ⟨(R₁ r).add_mem ha.1 hb.1, (R₂ r).add_mem ha.2.1 hb.2.1,
        (R₃ r).add_mem ha.2.2 hb.2.2⟩
      neg_mem' := fun ha => ⟨(R₁ r).neg_mem ha.1, (R₂ r).neg_mem ha.2.1,
        (R₃ r).neg_mem ha.2.2⟩ }
  comp_mem := fun {_ _} φ c {_} hQ =>
    And.intro (h₁ φ c hQ.1) (And.intro (h₂ φ c hQ.2.1) (h₃ φ c hQ.2.2))

theorem unitDerivative_comp_hom {q M j : ℕ} {E E' : Type} [AddCommGroup E] [AddCommGroup E']
    (φ : E →+ E') (Q : (Fin (M + j) → ZMod q) → E) (t : Fin M → ZMod q) :
    AffineInvariantFamily.unitDerivative (fun w => φ (Q w)) t =
      φ (AffineInvariantFamily.unitDerivative Q t) := by
  simp only [AffineInvariantFamily.unitDerivative, cubeDiff_eq_mixedDiff]
  exact mixedDiff_comp_hom φ _ _ _ _

section Components

variable {p q : ℕ} {R₁ : ∀ r, AddSubgroup ((Fin r → ZMod q) → ZMod (p ^ 2))}
  {R₂ : ∀ r, AddSubgroup ((Fin r → ZMod q) → ZMod p)}
  {R₃ : ∀ r, AddSubgroup ((Fin r → ZMod q) → ZMod (p ^ 2))}
  {h₁ : ∀ {r r' : ℕ} (φ : (Fin r → ZMod q) →+ (Fin r' → ZMod q)) (c : Fin r' → ZMod q)
      {Q : (Fin r' → ZMod q) → ZMod (p ^ 2)}, Q ∈ R₁ r' → (fun t => Q (φ t + c)) ∈ R₁ r}
  {h₂ : ∀ {r r' : ℕ} (φ : (Fin r → ZMod q) →+ (Fin r' → ZMod q)) (c : Fin r' → ZMod q)
      {Q : (Fin r' → ZMod q) → ZMod p}, Q ∈ R₂ r' → (fun t => Q (φ t + c)) ∈ R₂ r}
  {h₃ : ∀ {r r' : ℕ} (φ : (Fin r → ZMod q) →+ (Fin r' → ZMod q)) (c : Fin r' → ZMod q)
      {Q : (Fin r' → ZMod q) → ZMod (p ^ 2)}, Q ∈ R₃ r' → (fun t => Q (φ t + c)) ∈ R₃ r}

theorem mem_tripleFamily {r : ℕ} {V : (Fin r → ZMod q) → ResidueTriple p} :
    V ∈ (tripleFamily R₁ R₂ R₃ h₁ h₂ h₃).carrier r ↔
      (fun t => (V t).1) ∈ R₁ r ∧ (fun t => (V t).2.1) ∈ R₂ r ∧ (fun t => (V t).2.2) ∈ R₃ r :=
  Iff.rfl

theorem fst_mem_derivSubgroup {M j : ℕ} {Q : (Fin (M + j) → ZMod q) → ZMod (p ^ 2)}
    (hQ : Q ∈ R₁ (M + j)) :
    (fun t => ((AffineInvariantFamily.unitDerivative Q t, 0, 0) : ResidueTriple p)) ∈
      (tripleFamily R₁ R₂ R₃ h₁ h₂ h₃).derivSubgroup M j := by
  refine ⟨fun w => AddMonoidHom.inl (ZMod (p ^ 2)) (ZMod p × ZMod (p ^ 2)) (Q w),
    ⟨hQ, (R₂ _).zero_mem, (R₃ _).zero_mem⟩, ?_⟩
  funext t
  exact (unitDerivative_comp_hom (AddMonoidHom.inl (ZMod (p ^ 2)) (ZMod p × ZMod (p ^ 2))) Q t :)

theorem snd_mem_derivSubgroup {M j : ℕ} {Q : (Fin (M + j) → ZMod q) → ZMod p}
    (hQ : Q ∈ R₂ (M + j)) :
    (fun t => ((0, AffineInvariantFamily.unitDerivative Q t, 0) : ResidueTriple p)) ∈
      (tripleFamily R₁ R₂ R₃ h₁ h₂ h₃).derivSubgroup M j := by
  refine ⟨fun w => AddMonoidHom.inr (ZMod (p ^ 2)) (ZMod p × ZMod (p ^ 2))
      (AddMonoidHom.inl (ZMod p) (ZMod (p ^ 2)) (Q w)),
    ⟨(R₁ _).zero_mem, hQ, (R₃ _).zero_mem⟩, ?_⟩
  funext t
  exact unitDerivative_comp_hom ((AddMonoidHom.inr (ZMod (p ^ 2)) (ZMod p × ZMod (p ^ 2))).comp
    (AddMonoidHom.inl (ZMod p) (ZMod (p ^ 2)))) Q t

theorem thd_mem_derivSubgroup {M j : ℕ} {Q : (Fin (M + j) → ZMod q) → ZMod (p ^ 2)}
    (hQ : Q ∈ R₃ (M + j)) :
    (fun t => ((0, 0, AffineInvariantFamily.unitDerivative Q t) : ResidueTriple p)) ∈
      (tripleFamily R₁ R₂ R₃ h₁ h₂ h₃).derivSubgroup M j := by
  refine ⟨fun w => AddMonoidHom.inr (ZMod (p ^ 2)) (ZMod p × ZMod (p ^ 2))
      (AddMonoidHom.inr (ZMod p) (ZMod (p ^ 2)) (Q w)),
    ⟨(R₁ _).zero_mem, (R₂ _).zero_mem, hQ⟩, ?_⟩
  funext t
  exact unitDerivative_comp_hom ((AddMonoidHom.inr (ZMod (p ^ 2)) (ZMod p × ZMod (p ^ 2))).comp
    (AddMonoidHom.inr (ZMod p) (ZMod (p ^ 2)))) Q t

end Components

theorem unitDerivative_prod {q M j : ℕ} {A : Type} [CommRing A] (f : Fin j → ZMod q → A)
    (t : Fin M → ZMod q) :
    AffineInvariantFamily.unitDerivative
        (fun w : Fin (M + j) → ZMod q => ∏ i, f i (w (Fin.natAdd M i))) t =
      ∏ i, (f i 1 - f i 0) := by
  rw [AffineInvariantFamily.unitDerivative]
  simp only [Fin.append_right]
  exact cubeDiff_prod_unit f

end B0057
