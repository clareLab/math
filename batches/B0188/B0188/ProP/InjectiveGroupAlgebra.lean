module

public import B0183.ProP.QuotientEvaluation
public import Mathlib.Algebra.Module.Injective
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

open B0176 B0183

namespace B0188

open MonoidAlgebra

universe u v w

variable {k : Type u} [Field k] {C : Type v} [Group C] [Finite C]

local notation "B" => MonoidAlgebra k C

theorem exists_mul_coeff_one (l : B →ₗ[k] k) :
    ∃ a : B, ∀ x : B, (x * a).coeff 1 = l x := by
  classical
  let _ := Fintype.ofFinite C
  let a := ∑ g : C, single g (l (single g⁻¹ 1))
  have ha (g : C) : a.coeff g = l (single g⁻¹ 1) := by
    unfold a
    rw [coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single g]
    · simp [coeff_single]
    · intro h _ hne
      simp [coeff_single, hne]
    · simp
  refine ⟨a, fun x => ?_⟩
  rw [eq_sum_smul_single x, Finset.sum_mul, coeff_sum, Finsupp.finsetSum_apply, map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [smul_mul_assoc, coeff_smul_apply, coeff_single_mul_apply, mul_one, one_mul, ha,
    inv_inv, map_smul]

theorem baer_groupAlgebra : Module.Baer B B := by
  intro I f
  let l : I →ₗ[k] k :=
    { toFun := fun x => (f x).coeff 1
      map_add' := fun x y => by rw [map_add, coeff_add, Finsupp.add_apply]
      map_smul' := fun a x => by
        rw [← algebraMap_smul B a x, map_smul, algebraMap_smul, coeff_smul_apply]
        rfl }
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend (p := I.restrictScalars k) l
  obtain ⟨a, ha⟩ := exists_mul_coeff_one φ
  have he (y : I) : (y.val * a).coeff 1 = (f y).coeff 1 := by
    rw [ha]
    exact LinearMap.congr_fun hφ y
  refine ⟨LinearMap.mulRight B a, fun x hx => ?_⟩
  change x * a = f ⟨x, hx⟩
  apply coeff_injective
  ext g
  have h := he (single g⁻¹ (1 : k) • (⟨x, hx⟩ : I))
  rw [map_smul] at h
  change (single g⁻¹ 1 * x * a).coeff 1 = (single g⁻¹ 1 * f ⟨x, hx⟩).coeff 1 at h
  simpa only [mul_assoc, coeff_single_mul_apply, inv_inv, mul_one, one_mul] using h

theorem injective_groupAlgebra_pi (ι : Type w) : Module.Injective B (ι → B) := by
  apply Module.Baer.injective
  intro I f
  choose g hg using fun i : ι =>
    baer_groupAlgebra I ((LinearMap.proj i : (ι → B) →ₗ[B] B) ∘ₗ f)
  exact ⟨LinearMap.pi g, fun x hx => funext fun i => hg i x hx⟩

end B0188
