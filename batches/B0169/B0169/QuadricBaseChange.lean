module

public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import B0169.QuadricSequence

@[expose] public section

namespace B0169

open MvPolynomial Module RingTheory.Sequence
open scoped TensorProduct

variable {F K σ : Type*} [Field F] [Field K] [Algebra F K]

noncomputable def coefficientProjection (π : Dual F K) (g : MvPolynomial σ K) :
    MvPolynomial σ F :=
  ∑ u ∈ g.support, monomial u (π (g.coeff u))

theorem coeff_coefficientProjection (π : Dual F K) (g : MvPolynomial σ K) (u : σ →₀ ℕ) :
    (coefficientProjection π g).coeff u = π (g.coeff u) := by
  classical
  rw [coefficientProjection, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero]

theorem coefficientProjection_zero (π : Dual F K) :
    coefficientProjection π (0 : MvPolynomial σ K) = 0 := by
  ext u
  rw [coeff_coefficientProjection]
  simp

theorem coefficientProjection_add (π : Dual F K) (g g' : MvPolynomial σ K) :
    coefficientProjection π (g + g') = coefficientProjection π g + coefficientProjection π g' := by
  ext u
  simp [coeff_coefficientProjection]

theorem coefficientProjection_map_mul (π : Dual F K) (a : MvPolynomial σ F)
    (g : MvPolynomial σ K) :
    coefficientProjection π (map (algebraMap F K) a * g) = a * coefficientProjection π g := by
  classical
  ext u
  rw [coeff_coefficientProjection, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coeff_map, coeff_coefficientProjection, ← Algebra.smul_def, map_smul, smul_eq_mul]

theorem coefficientProjection_map (π : Dual F K) (hπ : π 1 = 1) (a : MvPolynomial σ F) :
    coefficientProjection π (map (algebraMap F K) a) = a := by
  classical
  have h1 : coefficientProjection π (1 : MvPolynomial σ K) = 1 := by
    ext u
    rw [coeff_coefficientProjection, coeff_one, coeff_one]
    split_ifs
    · exact hπ
    · exact map_zero π
  have h := coefficientProjection_map_mul π a 1
  rwa [mul_one, h1, mul_one] at h

theorem mem_of_map_mem_map {I : Ideal (MvPolynomial σ F)} {x : MvPolynomial σ F}
    (h : map (algebraMap F K) x ∈ I.map (map (algebraMap F K))) : x ∈ I := by
  obtain ⟨π, hπ⟩ := Projective.exists_dual_eq_one F (one_ne_zero (α := K))
  have key : ∀ y ∈ I.map (map (algebraMap F K)), ∀ r : MvPolynomial σ K,
      coefficientProjection π (r * y) ∈ I := by
    intro y hy
    refine Submodule.span_induction
      (p := fun y _ => ∀ r : MvPolynomial σ K, coefficientProjection π (r * y) ∈ I)
      ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨a, ha, rfl⟩ r
      rw [mul_comm, coefficientProjection_map_mul]
      exact I.mul_mem_right _ ha
    · intro r
      rw [mul_zero, coefficientProjection_zero]
      exact I.zero_mem
    · intro y z _ _ hy hz r
      rw [mul_add, coefficientProjection_add]
      exact I.add_mem (hy r) (hz r)
    · intro s y _ hy r
      rw [smul_eq_mul, ← mul_assoc]
      exact hy (r * s)
  have hx := key _ h 1
  rwa [one_mul, coefficientProjection_map π hπ] at hx

theorem isWeaklyRegular_of_map (rs : List (MvPolynomial σ F))
    (h : IsWeaklyRegular (MvPolynomial σ K) (rs.map (map (algebraMap F K)))) :
    IsWeaklyRegular (MvPolynomial σ F) rs := by
  rw [isWeaklyRegular_iff] at h ⊢
  intro i hi
  have hr := h i (by simpa using hi)
  rw [List.getElem_map, ← List.map_take, ← Ideal.map_ofList] at hr
  refine isSMulRegular_of_forall_mul_mem fun x hx => ?_
  apply mem_of_map_mem_map (K := K)
  apply mem_of_mul_mem_of_isSMulRegular hr
  rw [← map_mul]
  exact Ideal.mem_map_of_mem _ hx

variable {W ι : Type*} [AddCommGroup W] [Module F W] [Fintype ι]

theorem linearIndependent_baseChange {b : ℕ} {β : Fin b → LinearMap.BilinForm F W}
    (hβ : LinearIndependent F β) : LinearIndependent K fun i => (β i).baseChange K := by
  have hinj := linearIndependent_iff_injective_fintypeLinearCombination.1 hβ
  refine linearIndependent_iff_injective_fintypeLinearCombination.2
    ((injective_iff_map_eq_zero _).2 fun c hc => ?_)
  rw [Fintype.linearCombination_apply] at hc
  have hval : ∀ x y : W, ∑ j, (β j x y) • c j = 0 := by
    intro x y
    have h1 := congrArg (fun B : LinearMap.BilinForm K (K ⊗[F] W) => B (1 ⊗ₜ x) (1 ⊗ₜ y)) hc
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply,
      LinearMap.BilinForm.baseChange_tmul, mul_one, smul_eq_mul] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Algebra.smul_def, mul_one]
    ring
  funext i
  rw [Pi.zero_apply]
  by_contra hci
  obtain ⟨π, hπ⟩ := Projective.exists_dual_eq_one F hci
  have h2 : (fun j => π (c j)) = 0 := hinj (by
    rw [Fintype.linearCombination_apply, map_zero]
    ext x y
    have h3 := congrArg π (hval x y)
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at h3
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul]
    rw [← h3]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _)
  have h4 := congrFun h2 i
  rw [hπ, Pi.zero_apply] at h4
  exact one_ne_zero h4

theorem bilinearPolynomial_baseChange (e : Basis ι F W) (β : LinearMap.BilinForm F W)
    (a c : Fin 5) :
    bilinearPolynomial (e.baseChange K) (β.baseChange K) a c =
      map (algebraMap F K) (bilinearPolynomial e β a c) := by
  simp [bilinearPolynomial, Algebra.smul_def]

theorem ofFn_quadricSequence_baseChange (e : Basis ι F W) {b : ℕ}
    (β : Fin b → LinearMap.BilinForm F W) :
    List.ofFn (quadricSequence (e.baseChange K) fun i => (β i).baseChange K) =
      (List.ofFn (quadricSequence e β)).map (map (algebraMap F K)) := by
  rw [List.map_ofFn]
  congr 1
  funext t
  simp only [quadricSequence, Function.comp_apply, bilinearPolynomial_baseChange]

end B0169
