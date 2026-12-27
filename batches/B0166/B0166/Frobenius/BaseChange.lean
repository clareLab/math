module

public import B0166.Frobenius.Closed
public import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
public import Mathlib.LinearAlgebra.Basis.Bilinear

@[expose] public section

noncomputable section

namespace B0166

open Module Finset

variable (F L A : Type) [Field F] [Field L] [Algebra F L] [AddCommGroup A] [Module F A]
  [FiniteDimensional F A]

def extendMap : A →ₗ[F] (Fin (finrank F A) → L) :=
  (LinearMap.pi fun k => (Algebra.linearMap F L) ∘ₗ LinearMap.proj k) ∘ₗ
    (Module.finBasis F A).equivFun.toLinearMap

variable {F A}

def extendProduct (μ : BilinearProduct F A) : BilinearProduct L (Fin (finrank F A) → L) :=
  LinearMap.mk₂ L (fun x y => ∑ i, ∑ j, (x i * y j) •
      extendMap F L A (μ (Module.finBasis F A i) (Module.finBasis F A j)))
    (fun x x' y => by simp [add_mul, add_smul, sum_add_distrib])
    (fun c x y => by simp [mul_assoc, smul_smul, smul_sum])
    (fun x y y' => by simp [mul_add, add_smul, sum_add_distrib])
    (fun c x y => by simp [smul_sum, smul_smul, mul_left_comm])

variable {L}

theorem extendMap_apply (a : A) (k : Fin (finrank F A)) :
    extendMap F L A a k = algebraMap F L ((Module.finBasis F A).equivFun a k) := rfl

theorem extendMap_basis (i : Fin (finrank F A)) :
    extendMap F L A (Module.finBasis F A i) = Pi.basisFun L (Fin (finrank F A)) i := by
  funext k
  rw [extendMap_apply, Basis.equivFun_self, Pi.basisFun_apply]
  by_cases h : k = i
  · subst h
    simp
  · simp [h, Ne.symm h]

variable (μ : BilinearProduct F A)

theorem extendProduct_apply (x y : Fin (finrank F A) → L) :
    extendProduct L μ x y = ∑ i, ∑ j, (x i * y j) •
      extendMap F L A (μ (Module.finBasis F A i) (Module.finBasis F A j)) := rfl

theorem bilinear_expand (a a' : A) :
    μ a a' = ∑ i, ∑ j, ((Module.finBasis F A).equivFun a i *
      (Module.finBasis F A).equivFun a' j) • μ (Module.finBasis F A i) (Module.finBasis F A j) := by
  conv_lhs => rw [← (Module.finBasis F A).sum_equivFun a, ← (Module.finBasis F A).sum_equivFun a']
  rw [LinearMap.map_sum₂]
  refine sum_congr rfl fun i _ => ?_
  rw [LinearMap.map_smul₂, map_sum, smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_smul]

theorem extendMap_mul (a a' : A) :
    extendMap F L A (μ a a') = extendProduct L μ (extendMap F L A a) (extendMap F L A a') := by
  rw [bilinear_expand μ a a', extendProduct_apply, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul, extendMap_apply, extendMap_apply, ← map_mul, algebraMap_smul]

theorem extendMap_power (m : ℕ) (a : A) :
    extendMap F L A (power μ m a) = power (extendProduct L μ) m (extendMap F L A a) :=
  positivePower_map _ _ (extendMap F L A) (extendMap_mul μ) m a

theorem extendProduct_basis (i j : Fin (finrank F A)) :
    extendProduct L μ (Pi.basisFun L _ i) (Pi.basisFun L _ j) =
      extendMap F L A (μ (Module.finBasis F A i) (Module.finBasis F A j)) := by
  rw [← extendMap_basis, ← extendMap_basis, extendMap_mul]

theorem extendProduct_commAssoc (hμ : IsCommAssocProduct μ) :
    IsCommAssocProduct (extendProduct L μ) := by
  let e := Pi.basisFun L (Fin (finrank F A))
  have hc : extendProduct L μ = (extendProduct L μ).flip :=
    LinearMap.ext_basis e e fun i j => by
      rw [LinearMap.flip_apply, extendProduct_basis, extendProduct_basis, hμ.2]
  have ha : (extendProduct L μ).compr₂ (extendProduct L μ) =
      (LinearMap.llcomp L _ _ _ ∘ₗ extendProduct L μ).compl₂ (extendProduct L μ) :=
    LinearMap.ext_basis e e fun i j => e.ext fun k => by
      simp only [LinearMap.compr₂_apply, LinearMap.compl₂_apply, LinearMap.coe_comp,
        Function.comp_apply, LinearMap.llcomp_apply]
      rw [extendProduct_basis, extendProduct_basis, ← extendMap_basis, ← extendMap_basis,
        ← extendMap_mul, ← extendMap_mul, hμ.1]
  refine ⟨fun x y z => ?_, fun x y => ?_⟩
  · have := congrArg (fun B => B x y z) ha
    simpa using this
  · have := congrArg (fun B => B x y) hc
    simpa using this

def foldrValuesProduct (l : ℕ) : Set A :=
  {t | ∃ (ys : List A) (w : A), ys.length = l ∧ ys.foldr (binaryProduct μ) w = t}

omit μ in
theorem span_extendMap : Submodule.span L (Set.range (extendMap F L A)) = ⊤ := by
  rw [eq_top_iff, ← (Pi.basisFun L (Fin (finrank F A))).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact Submodule.subset_span ⟨_, extendMap_basis i⟩

theorem foldr_mem_span_extend (xs : List (Fin (finrank F A) → L)) (z : Fin (finrank F A) → L) :
    xs.foldr (binaryProduct (extendProduct L μ)) z ∈
      Submodule.span L (extendMap F L A '' foldrValuesProduct μ xs.length) := by
  induction xs with
  | nil =>
    have : Submodule.span L (extendMap F L A '' foldrValuesProduct μ 0) = ⊤ := by
      rw [eq_top_iff, ← span_extendMap]
      refine Submodule.span_mono ?_
      rintro _ ⟨s, rfl⟩
      exact ⟨s, ⟨[], s, rfl, rfl⟩, rfl⟩
    simp [this]
  | cons x xs ih =>
    have hx : x ∈ Submodule.span L (Set.range (extendMap F L A)) := by
      rw [span_extendMap]; trivial
    have hmem := Submodule.apply_mem_map₂ (extendProduct L μ) hx ih
    rw [Submodule.map₂_span_span] at hmem
    refine Submodule.span_mono ?_ hmem
    rintro _ ⟨_, ⟨s, rfl⟩, _, ⟨t, ⟨ys, w, hys, rfl⟩, rfl⟩, rfl⟩
    exact ⟨μ s (ys.foldr (binaryProduct μ) w), ⟨s :: ys, w, by simp [hys], rfl⟩,
      (extendMap_mul μ _ _)⟩

theorem extendProduct_nilpotent (hnil : IsNilpotentProduct (binaryProduct μ)) :
    IsNilpotentProduct (binaryProduct (extendProduct L μ)) := by
  obtain ⟨k, hk⟩ := hnil
  refine ⟨k, hk.1, fun xs z hlen => ?_⟩
  have hmem := foldr_mem_span_extend μ xs z
  have : extendMap F L A '' foldrValuesProduct μ xs.length ⊆ {0} := by
    rintro _ ⟨t, ⟨ys, w, hys, rfl⟩, rfl⟩
    rw [hk.2 ys w (by omega), map_zero]
    rfl
  have := Submodule.span_mono this hmem
  simpa using this

omit μ in
theorem finrank_span_extendMap {ι : Type} [Fintype ι] (v : ι → A) :
    finrank L (Submodule.span L (Set.range fun i => extendMap F L A (v i))) =
      finrank F (Submodule.span F (Set.range v)) := by
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' F v
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hF : finrank F (Submodule.span F (Set.range v)) = Fintype.card κ := by
    rw [← hsp, finrank_span_eq_card hli]
  have hli' : LinearIndependent L (fun k => extendMap F L A (v (a k))) := by
    have h1 : LinearIndependent F (fun k => (Module.finBasis F A).equivFun (v (a k))) :=
      hli.map' _ (LinearEquiv.ker _)
    have := (linearIndependent_algebraMap_comp_iff (R := F) (S := L)).mpr h1
    convert this using 1
    funext k
    rfl
  have hspan : Submodule.span L (Set.range fun i => extendMap F L A (v i)) =
      Submodule.span L (Set.range fun k => extendMap F L A (v (a k))) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      show extendMap F L A (v i) ∈ _
      have hvi : v i ∈ Submodule.span F (Set.range (v ∘ a)) := by
        rw [hsp]
        exact Submodule.subset_span ⟨i, rfl⟩
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hvi
      rw [← hc, map_sum]
      refine Submodule.sum_mem _ fun k _ => ?_
      rw [map_smul, ← algebraMap_smul L (c k)]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    · exact Submodule.span_mono (Set.range_subset_iff.mpr fun k => ⟨a k, rfl⟩)
  rw [hspan, finrank_span_eq_card hli', hF]

end B0166
