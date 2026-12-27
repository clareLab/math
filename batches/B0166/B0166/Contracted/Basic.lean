module

public import B0166.Product.Ring
public import Mathlib.Algebra.Module.Submodule.Bilinear
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section

noncomputable section

namespace B0166

open Module

variable {K : Type*} [CommRing K] {S : Type*} [SemigroupWithZero S]

theorem contractedOf_zero : contractedOf K (0 : S) = 0 := by
  simp [contractedOf]

theorem contractedOf_of_ne {x : S} (hx : x ≠ 0) :
    contractedOf K x = Finsupp.single ⟨x, hx⟩ 1 := by
  simp [contractedOf, hx]

theorem contractedOf_val (s : {s : S // s ≠ 0}) :
    contractedOf K s.val = Finsupp.single s 1 :=
  contractedOf_of_ne s.2

theorem single_eq_smul_contractedOf (s : {s : S // s ≠ 0}) (c : K) :
    Finsupp.single s c = c • contractedOf K s.val := by
  rw [contractedOf_val, Finsupp.smul_single, smul_eq_mul, mul_one]

variable (K S) in
def contractedProduct : BilinearProduct K (ContractedSemigroupAlgebra K S) :=
  Finsupp.linearCombination K fun x : {s : S // s ≠ 0} =>
    Finsupp.linearCombination K fun y : {s : S // s ≠ 0} => contractedOf K (x.val * y.val)

theorem contractedProduct_eq (f g : ContractedSemigroupAlgebra K S) :
    contractedProduct K S f g = contractedMul f g := by
  simp only [contractedProduct, contractedMul, Finsupp.linearCombination_apply]
  rw [Finsupp.sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [LinearMap.smul_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finset.smul_sum,
    smul_smul]

theorem binaryProduct_contracted :
    binaryProduct (contractedProduct K S) = contractedMul := by
  funext f g
  exact contractedProduct_eq f g

theorem contractedPow_eq (n : ℕ) (f : ContractedSemigroupAlgebra K S) :
    contractedPow n f = power (contractedProduct K S) n f := by
  rw [contractedPow, power, binaryProduct_contracted]

theorem contractedProduct_of (x y : S) :
    contractedProduct K S (contractedOf K x) (contractedOf K y) = contractedOf K (x * y) := by
  by_cases hx : x = 0
  · subst hx
    simp [contractedOf_zero]
  by_cases hy : y = 0
  · subst hy
    simp [contractedOf_zero]
  rw [contractedOf_of_ne hx, contractedOf_of_ne hy, contractedProduct,
    Finsupp.linearCombination_single, one_smul, Finsupp.linearCombination_single, one_smul]

theorem contracted_ext {M : Type*} [AddCommGroup M] [Module K M]
    {φ ψ : ContractedSemigroupAlgebra K S →ₗ[K] M}
    (h : ∀ s : S, s ≠ 0 → φ (contractedOf K s) = ψ (contractedOf K s)) : φ = ψ := by
  refine Finsupp.lhom_ext fun s c => ?_
  rw [single_eq_smul_contractedOf, map_smul, map_smul, h s.val s.2]

theorem contracted_induction {P : ContractedSemigroupAlgebra K S → Prop}
    (f : ContractedSemigroupAlgebra K S) (h0 : P 0) (hadd : ∀ f g, P f → P g → P (f + g))
    (hsmul : ∀ (c : K) (s : S), s ≠ 0 → P (c • contractedOf K s)) : P f := by
  induction f using Finsupp.induction_linear with
  | zero => exact h0
  | add f g hf hg => exact hadd f g hf hg
  | single s c =>
    rw [single_eq_smul_contractedOf]
    exact hsmul c s.val s.2

theorem contractedProduct_comm [IsMulCommutative S] (f g : ContractedSemigroupAlgebra K S) :
    contractedProduct K S f g = contractedProduct K S g f := by
  have : contractedProduct K S = (contractedProduct K S).flip := by
    refine contracted_ext fun x _ => contracted_ext fun y _ => ?_
    rw [LinearMap.flip_apply, contractedProduct_of, contractedProduct_of, mul_comm']
  exact congrFun (congrArg DFunLike.coe (LinearMap.congr_fun this f)) g

theorem contractedProduct_assoc (f g h : ContractedSemigroupAlgebra K S) :
    contractedProduct K S (contractedProduct K S f g) h =
      contractedProduct K S f (contractedProduct K S g h) := by
  induction f using contracted_induction with
  | h0 => simp
  | hadd f f' hf hf' => simp only [map_add, LinearMap.add_apply, hf, hf']
  | hsmul c x _ =>
    induction g using contracted_induction with
    | h0 => simp
    | hadd g g' hg hg' => simp only [map_add, LinearMap.add_apply, hg, hg']
    | hsmul d y _ =>
      induction h using contracted_induction with
      | h0 => simp
      | hadd h h' hh hh' => simp only [map_add, hh, hh']
      | hsmul e z _ =>
        simp only [map_smul, LinearMap.smul_apply, contractedProduct_of, mul_assoc]

theorem contractedProduct_commAssoc [IsMulCommutative S] :
    IsCommAssocProduct (contractedProduct K S) :=
  ⟨contractedProduct_assoc, contractedProduct_comm⟩

theorem contractedOf_power (n : ℕ) (x : S) :
    contractedOf K (semigroupPower n x) = power (contractedProduct K S) n (contractedOf K x) :=
  positivePower_map _ _ (contractedOf K) (fun x y => (contractedProduct_of x y).symm) n x

theorem span_contractedOf : Submodule.span K (Set.range (contractedOf K (S := S))) = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun f => ?_
  induction f using contracted_induction with
  | h0 => exact Submodule.zero_mem _
  | hadd f g hf hg => exact Submodule.add_mem _ hf hg
  | hsmul c s _ => exact Submodule.smul_mem _ c (Submodule.subset_span ⟨s, rfl⟩)

def foldrValues (S : Type*) [SemigroupWithZero S] (l : ℕ) : Set S :=
  {t | ∃ (ys : List S) (w : S), ys.length = l ∧ ys.foldr (fun x y => x * y) w = t}

theorem foldr_mem_span (xs : List (ContractedSemigroupAlgebra K S))
    (z : ContractedSemigroupAlgebra K S) :
    xs.foldr (binaryProduct (contractedProduct K S)) z ∈
      Submodule.span K (contractedOf K '' foldrValues S xs.length) := by
  induction xs with
  | nil =>
    have : Submodule.span K (contractedOf K '' foldrValues S 0) = ⊤ := by
      rw [eq_top_iff, ← span_contractedOf]
      refine Submodule.span_mono ?_
      rintro _ ⟨s, rfl⟩
      exact ⟨s, ⟨[], s, rfl, rfl⟩, rfl⟩
    simp [this]
  | cons x xs ih =>
    have hx : x ∈ Submodule.span K (Set.range (contractedOf K (S := S))) := by
      rw [span_contractedOf]; trivial
    have hmem := Submodule.apply_mem_map₂ (contractedProduct K S) hx ih
    rw [Submodule.map₂_span_span] at hmem
    refine Submodule.span_mono ?_ hmem
    rintro _ ⟨_, ⟨s, rfl⟩, _, ⟨t, ⟨ys, w, hys, rfl⟩, rfl⟩, rfl⟩
    exact ⟨s * ys.foldr (fun x y => x * y) w, ⟨s :: ys, w, by simp [hys], rfl⟩,
      (contractedProduct_of _ _).symm⟩

theorem contracted_productsVanish {k : ℕ} (h : ProductsVanish (fun x y : S => x * y) k) :
    ProductsVanish (binaryProduct (contractedProduct K S)) k := by
  refine ⟨h.1, fun xs z hlen => ?_⟩
  have hmem := foldr_mem_span xs z
  have : contractedOf K '' foldrValues S xs.length ⊆ {0} := by
    rintro _ ⟨t, ⟨ys, w, hys, rfl⟩, rfl⟩
    rw [h.2 ys w (by omega), contractedOf_zero]
    rfl
  have := Submodule.span_mono this hmem
  simpa using this

theorem contracted_nilpotent (h : IsNilpotentProduct (fun x y : S => x * y)) :
    IsNilpotentProduct (binaryProduct (contractedProduct K S)) :=
  let ⟨k, hk⟩ := h
  ⟨k, contracted_productsVanish hk⟩

instance contracted_finite [Finite S] : Module.Finite K (ContractedSemigroupAlgebra K S) := by
  have : Fintype {s : S // s ≠ 0} := Fintype.ofFinite _
  infer_instance

theorem contracted_finrank [Nontrivial K] [Finite S] :
    finrank K (ContractedSemigroupAlgebra K S) = Nat.card {s : S // s ≠ 0} := by
  have : Fintype {s : S // s ≠ 0} := Fintype.ofFinite _
  rw [Module.finrank_finsupp_self, Nat.card_eq_fintype_card]

section Map

variable {L : Type*} [CommRing L] (φ : K →+* L)

def mapContracted (f : ContractedSemigroupAlgebra K S) : ContractedSemigroupAlgebra L S :=
  Finsupp.mapRange φ φ.map_zero f

theorem mapContracted_add (f g : ContractedSemigroupAlgebra K S) :
    mapContracted φ (f + g) = mapContracted φ f + mapContracted φ g :=
  Finsupp.mapRange_add (fun _ _ => φ.map_add _ _) f g

theorem mapContracted_zero : mapContracted φ (0 : ContractedSemigroupAlgebra K S) = 0 :=
  Finsupp.mapRange_zero

theorem mapContracted_smul (c : K) (f : ContractedSemigroupAlgebra K S) :
    mapContracted φ (c • f) = φ c • mapContracted φ f := by
  ext s
  simp [mapContracted]

theorem mapContracted_of (x : S) : mapContracted φ (contractedOf K x) = contractedOf L x := by
  by_cases hx : x = 0
  · subst hx
    simp [contractedOf_zero, mapContracted]
  · rw [contractedOf_of_ne hx, contractedOf_of_ne hx, mapContracted, Finsupp.mapRange_single,
      map_one]

theorem mapContracted_sum {ι : Type*} (s : Finset ι) (f : ι → ContractedSemigroupAlgebra K S) :
    mapContracted φ (∑ i ∈ s, f i) = ∑ i ∈ s, mapContracted φ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mapContracted_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mapContracted_add, ih]

theorem mapContracted_product (f g : ContractedSemigroupAlgebra K S) :
    mapContracted φ (contractedProduct K S f g) =
      contractedProduct L S (mapContracted φ f) (mapContracted φ g) := by
  induction f using contracted_induction with
  | h0 => simp [mapContracted_zero]
  | hadd f f' hf hf' => simp only [map_add, LinearMap.add_apply, mapContracted_add, hf, hf']
  | hsmul c x _ =>
    induction g using contracted_induction with
    | h0 => simp [mapContracted_zero]
    | hadd g g' hg hg' => simp only [map_add, mapContracted_add, hg, hg']
    | hsmul d y _ =>
      simp only [map_smul, LinearMap.smul_apply, mapContracted_smul, contractedProduct_of,
        mapContracted_of]

theorem mapContracted_power (n : ℕ) (f : ContractedSemigroupAlgebra K S) :
    mapContracted φ (power (contractedProduct K S) n f) =
      power (contractedProduct L S) n (mapContracted φ f) :=
  positivePower_map _ _ (mapContracted φ) (mapContracted_product φ) n f

theorem mapContracted_injective (hφ : Function.Injective φ) :
    Function.Injective (mapContracted φ (S := S)) :=
  Finsupp.mapRange_injective φ φ.map_zero hφ

end Map

end B0166
