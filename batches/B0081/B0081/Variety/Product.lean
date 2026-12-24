module

public import B0081.Variety.Affine
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Data.Fintype.Option

@[expose] public noncomputable section

namespace B0081

universe u

variable {k : Type u} [Field k]

variable (k) in
def piOptionAlgEquiv {ι : Type u} (A : Option ι → Type u) [∀ i, CommRing (A i)]
    [∀ i, Algebra k (A i)] : (∀ i, A i) ≃ₐ[k] A none × ∀ i, A (some i) where
  toFun f := (f none, fun i ↦ f (some i))
  invFun x i := Option.rec x.1 x.2 i
  left_inv f := by
    funext i
    cases i <;> rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

instance finiteType_pi {ι : Type u} [Fintype ι] (A : ι → Type u) [∀ i, CommRing (A i)]
    [∀ i, Algebra k (A i)] [∀ i, Algebra.FiniteType k (A i)] :
    Algebra.FiniteType k (∀ i, A i) := by
  revert A
  refine Fintype.induction_empty_option (P := fun ι _ ↦ ∀ (A : ι → Type u)
    [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)] [∀ i, Algebra.FiniteType k (A i)],
    Algebra.FiniteType k (∀ i, A i)) ?_ ?_ ?_ ι
  · intro α β _ e h A _ _ _
    have := h (fun a ↦ A (e a))
    exact Algebra.FiniteType.equiv this (AlgEquiv.piCongrLeft k A e)
  · intro A _ _ _
    refine Algebra.FiniteType.of_surjective (Algebra.ofId k _) fun x ↦ ⟨0, ?_⟩
    funext i
    exact isEmptyElim i
  · intro α _ h A _ _ _
    have := h (fun a ↦ A (some a))
    exact Algebra.FiniteType.equiv inferInstance (piOptionAlgEquiv k A).symm

theorem specClass_pi {ι : Type u} [Fintype ι] (A : ι → Type u) [∀ i, CommRing (A i)]
    [∀ i, Algebra k (A i)] [∀ i, Algebra.FiniteType k (A i)] :
    specClass k (∀ i, A i) = ∑ i, specClass k (A i) := by
  revert A
  refine Fintype.induction_empty_option (P := fun ι _ ↦ ∀ (A : ι → Type u)
    [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)] [∀ i, Algebra.FiniteType k (A i)],
    specClass k (∀ i, A i) = ∑ i, specClass k (A i)) ?_ ?_ ?_ ι
  · intro α β _ e h A _ _ _
    let : Fintype α := Fintype.ofEquiv β e.symm
    rw [← specClass_congr (AlgEquiv.piCongrLeft k A e), h (fun a ↦ A (e a))]
    exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
  · intro A _ _ _
    have : Subsingleton (∀ i : PEmpty, A i) := ⟨fun f g ↦ funext fun i ↦ isEmptyElim i⟩
    rw [specClass_eq_zero, Finset.univ_eq_empty, Finset.sum_empty]
  · intro α _ h A _ _ _
    rw [specClass_congr (piOptionAlgEquiv k A), specClass_prod, h (fun a ↦ A (some a)),
      Fintype.sum_option]

theorem specClass_quotient_eq_add {A : Type u} [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (I : Ideal A) (g : A) :
    specClass k (A ⧸ I) = specClass k (A ⧸ (I ⊔ Ideal.span {g})) +
      specClass k (Localization.Away (Ideal.Quotient.mk I g)) := by
  rw [specClass_basicOpen (Ideal.Quotient.mk I g)]
  congr 1
  have h1 : Ideal.span {Ideal.Quotient.mk I g} = (Ideal.span {g}).map
      (Ideal.Quotient.mkₐ k I) := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.Quotient.mkₐ_eq_mk]
  rw [specClass_congr (Ideal.quotientEquivAlgOfEq k h1),
    specClass_congr (DoubleQuot.quotQuotEquivQuotSupₐ k _ _)]

end B0081
