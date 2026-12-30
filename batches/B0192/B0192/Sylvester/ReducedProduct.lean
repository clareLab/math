module

public import B0192.Sylvester.InnerRank
public import Mathlib.Order.Filter.AtTopBot.Finite
public import Mathlib.RingTheory.Congruence.Hom

@[expose] public section

namespace B0192

open Filter

variable {I : Type*} (l : Filter I) (S : I → Type*) [∀ i, Ring (S i)]

def eventualCongruence : RingCon (∀ i, S i) where
  r x y := ∀ᶠ i in l, x i = y i
  iseqv := ⟨fun _ => Eventually.of_forall fun _ => rfl,
    fun h => h.mono fun _ he => he.symm,
    fun h h' => (h.and h').mono fun _ he => he.1.trans he.2⟩
  add' h h' := (h.and h').mono fun _ he => congrArg₂ (· + ·) he.1 he.2
  mul' h h' := (h.and h').mono fun _ he => congrArg₂ (· * ·) he.1 he.2

abbrev ReducedProduct := (eventualCongruence l S).Quotient

abbrev reducedMap := (eventualCongruence l S).mk'

theorem reducedMap_eq {x y : ∀ i, S i} :
    reducedMap l S x = reducedMap l S y ↔ ∀ᶠ i in l, x i = y i := by
  change RingCon.ker (eventualCongruence l S).mk' x y ↔ eventualCongruence l S x y
  rw [RingCon.ker_mk'_eq]

theorem reducedMap_surjective : Function.Surjective (reducedMap l S) :=
  (eventualCongruence l S).mk'_surjective

variable {R : Type*} [Ring R]

def reducedDiagonal : R →+* ReducedProduct l (fun _ => R) :=
  (reducedMap l (fun _ => R)).comp (RingHom.pi fun _ => RingHom.id R)

def reducedProductMap (p : ∀ i, S i →+* R) :
    ReducedProduct l S →+* ReducedProduct l (fun _ => R) :=
  (eventualCongruence l S).lift ((reducedMap l (fun _ => R)).comp
    (RingHom.pi fun i => (p i).comp (Pi.evalRingHom S i))) (by
      intro x y h
      exact (reducedMap_eq l _).mpr (Filter.Eventually.mono h fun i he => congrArg (p i) he))

theorem reducedProductMap_eq (p : ∀ i, S i →+* R) (x : ∀ i, S i) (a : R) :
    reducedProductMap l S p (reducedMap l S x) = reducedDiagonal (R := R) l a ↔
      ∀ᶠ i in l, p i (x i) = a :=
  reducedMap_eq l (fun _ => R) (x := fun i => p i (x i)) (y := fun _ => a)

noncomputable def partialMap (A : I → Subring R)
    (q : ∀ i, A i →+* S i) (x : R) (i : I) : S i := by
  classical
  exact if h : x ∈ A i then q i ⟨x, h⟩ else 0

theorem partialMap_apply (A : I → Subring R) (q : ∀ i, A i →+* S i) (x : R) (i : I)
    (h : x ∈ A i) : partialMap S A q x i = q i ⟨x, h⟩ := by
  simp [partialMap, h]

noncomputable def reducedHom (A : I → Subring R) (q : ∀ i, A i →+* S i)
    (h : ∀ x, ∀ᶠ i in l, x ∈ A i) : R →+* ReducedProduct l S where
  toFun x := reducedMap l S (partialMap S A q x)
  map_zero' := by
    rw [← map_zero (reducedMap l S), reducedMap_eq]
    exact Eventually.of_forall fun i => (partialMap_apply S A q 0 i (zero_mem _)).trans
      (map_zero (q i))
  map_one' := by
    rw [← map_one (reducedMap l S), reducedMap_eq]
    exact Eventually.of_forall fun i => (partialMap_apply S A q 1 i (one_mem _)).trans
      (map_one (q i))
  map_add' x y := by
    rw [← map_add, reducedMap_eq]
    filter_upwards [h x, h y] with i hx hy
    rw [Pi.add_apply, partialMap_apply S A q _ i (add_mem hx hy),
      partialMap_apply S A q x i hx, partialMap_apply S A q y i hy]
    exact map_add (q i) ⟨x, hx⟩ ⟨y, hy⟩
  map_mul' x y := by
    rw [← map_mul, reducedMap_eq]
    filter_upwards [h x, h y] with i hx hy
    rw [Pi.mul_apply, partialMap_apply S A q _ i (mul_mem hx hy),
      partialMap_apply S A q x i hx, partialMap_apply S A q y i hy]
    exact map_mul (q i) ⟨x, hx⟩ ⟨y, hy⟩

end B0192
