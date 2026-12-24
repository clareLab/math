module

public import B0081.Torus.AffineSpace
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.RingTheory.Adjoin.Basic
public import Mathlib.Algebra.Group.Action.Pointwise.Finset

@[expose] public noncomputable section

namespace B0081

universe u

open Module IntermediateField MvPolynomial

open scoped Classical Pointwise

variable {k D : Type u} [Field k] [Field D] [Algebra k D] {S : Type u}
  [MulAction (D ≃ₐ[k] D) S]

abbrev MvLaurentPolynomial (S R : Type u) [CommRing R] : Type u := AddMonoidAlgebra R (S →₀ ℤ)

variable (k D S) in
def latticeAction (g : D ≃ₐ[k] D) : (S →₀ ℤ) ≃+ (S →₀ ℤ) :=
  Finsupp.domCongr (MulAction.toPerm g)

theorem latticeAction_apply (g : D ≃ₐ[k] D) (l : S →₀ ℤ) (s : S) :
    latticeAction k D S g l s = l (g⁻¹ • s) := by
  simp [latticeAction, Finsupp.equivMapDomain_apply]

theorem latticeAction_single (g : D ≃ₐ[k] D) (s : S) (n : ℤ) :
    latticeAction k D S g (Finsupp.single s n) = Finsupp.single (g • s) n := by
  simp [latticeAction, Finsupp.equivMapDomain_single]

theorem latticeAction_mul (g h : D ≃ₐ[k] D) (l : S →₀ ℤ) :
    latticeAction k D S (g * h) l = latticeAction k D S g (latticeAction k D S h l) := by
  ext s
  simp only [latticeAction_apply, mul_inv_rev, mul_smul]

theorem latticeAction_one (l : S →₀ ℤ) : latticeAction k D S 1 l = l := by
  ext s
  simp only [latticeAction_apply, inv_one, one_smul]

variable (k D S) in
def laurentRingHom (g : D ≃ₐ[k] D) : MvLaurentPolynomial S D →+* MvLaurentPolynomial S D :=
  (AddMonoidAlgebra.mapRingHom (S →₀ ℤ) (g : D →+* D)).comp
    (AddMonoidAlgebra.mapDomainRingEquiv D (latticeAction k D S g)).toRingHom

theorem laurentRingHom_single (g : D ≃ₐ[k] D) (l : S →₀ ℤ) (c : D) :
    laurentRingHom k D S g (AddMonoidAlgebra.single l c) =
      AddMonoidAlgebra.single (latticeAction k D S g l) (g c) := by
  simp [laurentRingHom, AddMonoidAlgebra.mapDomainRingEquiv_single,
    AddMonoidAlgebra.mapRingHom_single]

theorem laurentRingHom_mul (g h : D ≃ₐ[k] D) (f : MvLaurentPolynomial S D) :
    laurentRingHom k D S (g * h) f = laurentRingHom k D S g (laurentRingHom k D S h f) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | single l c => rw [laurentRingHom_single, laurentRingHom_single, laurentRingHom_single,
      latticeAction_mul, AlgEquiv.mul_apply]

theorem laurentRingHom_one (f : MvLaurentPolynomial S D) : laurentRingHom k D S 1 f = f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy]
  | single l c => rw [laurentRingHom_single, latticeAction_one, AlgEquiv.one_apply]

theorem laurentRingHom_algebraMap (g : D ≃ₐ[k] D) (c : D) :
    laurentRingHom k D S g (algebraMap D (MvLaurentPolynomial S D) c) =
      algebraMap D (MvLaurentPolynomial S D) (g c) := by
  rw [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, Function.comp_apply,
    laurentRingHom_single, map_zero]
  rfl

theorem laurentRingHom_smul (g : D ≃ₐ[k] D) (c : D) (f : MvLaurentPolynomial S D) :
    laurentRingHom k D S g (c • f) = g c • laurentRingHom k D S g f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  | single l d => rw [AddMonoidAlgebra.smul_single, laurentRingHom_single,
      laurentRingHom_single, AddMonoidAlgebra.smul_single, smul_eq_mul, smul_eq_mul, map_mul]

variable (D) in
def laurentVariable (s : S) : MvLaurentPolynomial S D :=
  AddMonoidAlgebra.single (Finsupp.single s 1) 1

variable (D) in
def laurentVariableInv (s : S) : MvLaurentPolynomial S D :=
  AddMonoidAlgebra.single (Finsupp.single s (-1)) 1

theorem laurentVariable_mul_inv (s : S) :
    laurentVariable D s * laurentVariableInv D s = 1 := by
  rw [laurentVariable, laurentVariableInv, AddMonoidAlgebra.single_mul_single,
    ← Finsupp.single_add, add_neg_cancel, Finsupp.single_zero, mul_one]
  rfl

theorem laurentRingHom_laurentVariable (g : D ≃ₐ[k] D) (s : S) :
    laurentRingHom k D S g (laurentVariable D s) = laurentVariable D (g • s) := by
  rw [laurentVariable, laurentRingHom_single, latticeAction_single, map_one, laurentVariable]

theorem laurentRingHom_laurentVariableInv (g : D ≃ₐ[k] D) (s : S) :
    laurentRingHom k D S g (laurentVariableInv D s) = laurentVariableInv D (g • s) := by
  rw [laurentVariableInv, laurentRingHom_single, latticeAction_single, map_one,
    laurentVariableInv]

variable (D S) in
def toLaurent : MvPolynomial S D →ₐ[D] MvLaurentPolynomial S D :=
  AddMonoidAlgebra.mapDomainAlgHom D D (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ))

theorem toLaurent_injective : Function.Injective (toLaurent D S) :=
  AddMonoidAlgebra.mapDomain_injective
    (Finsupp.mapRange_injective _ Nat.cast_zero Nat.cast_injective)

theorem toLaurent_X (s : S) : toLaurent D S (X s) = laurentVariable D s := by
  rw [X, ← single_eq_monomial]
  change AddMonoidAlgebra.mapDomain _ _ = _
  rw [AddMonoidAlgebra.mapDomain_single]
  simp [laurentVariable]

variable [Fintype S]

variable (D) in
def laurentSupported (W : Finset S) : Subalgebra D (MvLaurentPolynomial S D) :=
  Algebra.adjoin D (laurentVariable D '' (↑Wᶜ : Set S) ∪ laurentVariableInv D '' (↑Wᶜ : Set S))

theorem laurentVariable_mem_laurentSupported {W : Finset S} {s : S} (hs : s ∉ W) :
    laurentVariable D s ∈ laurentSupported D W :=
  Algebra.subset_adjoin (Or.inl ⟨s, by simpa using hs, rfl⟩)

theorem laurentVariableInv_mem_laurentSupported {W : Finset S} {s : S} (hs : s ∉ W) :
    laurentVariableInv D s ∈ laurentSupported D W :=
  Algebra.subset_adjoin (Or.inr ⟨s, by simpa using hs, rfl⟩)

theorem laurentRingHom_mem_laurentSupported (g : D ≃ₐ[k] D) {W : Finset S}
    {f : MvLaurentPolynomial S D} (hf : f ∈ laurentSupported D W) :
    laurentRingHom k D S g f ∈ laurentSupported D (g • W) := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · rw [laurentRingHom_laurentVariable]
      refine laurentVariable_mem_laurentSupported ?_
      rw [Finset.smul_mem_smul_finset_iff]
      simpa using hs
    · rw [laurentRingHom_laurentVariableInv]
      refine laurentVariableInv_mem_laurentSupported ?_
      rw [Finset.smul_mem_smul_finset_iff]
      simpa using hs
  | algebraMap c =>
    rw [laurentRingHom_algebraMap]
    exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact Subalgebra.mul_mem _ hx hy

variable (k) in
def torusInvariants (L : Subgroup (D ≃ₐ[k] D)) (W : Finset S) :
    Subalgebra k (MvLaurentPolynomial S D) where
  carrier := {f | f ∈ laurentSupported D W ∧ ∀ g ∈ L, laurentRingHom k D S g f = f}
  mul_mem' {f h} hf hh := ⟨Subalgebra.mul_mem _ hf.1 hh.1, fun g hg ↦ by
    rw [map_mul, hf.2 g hg, hh.2 g hg]⟩
  add_mem' {f h} hf hh := ⟨Subalgebra.add_mem _ hf.1 hh.1, fun g hg ↦ by
    rw [map_add, hf.2 g hg, hh.2 g hg]⟩
  algebraMap_mem' c := ⟨Subalgebra.algebraMap_mem _ (algebraMap k D c), fun g _ ↦ by
    rw [IsScalarTower.algebraMap_apply k D, laurentRingHom_algebraMap, AlgEquiv.commutes]⟩

end B0081
