module

public import B0122.States.BasisState

@[expose] public section

namespace B0122

open B0077 hiding ampliation
open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def regionSplit (S : Finset ι) : (ι → Fin 2) ≃ ({i // i ∈ S} → Fin 2) × ({i // i ∉ S} → Fin 2) :=
  Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => Fin 2)

theorem qubitState_regionSplit_apply (ψ : (ι → Fin 2) → ℂ) (S : Finset ι)
    (x y : {i // i ∈ S} → Fin 2) :
    qubitState ψ S x y =
      ∑ z, ψ ((regionSplit S).symm (x, z)) * star (ψ ((regionSplit S).symm (y, z))) :=
  rfl

theorem operatorExtension_regionSplit_apply (S : Finset ι)
    (O : Matrix ({i // i ∈ S} → Fin 2) ({i // i ∈ S} → Fin 2) ℂ) (c c' : ι → Fin 2) :
    operatorExtension S O c c' =
      if (regionSplit S c).2 = (regionSplit S c').2 then
        O (regionSplit S c).1 (regionSplit S c').1 else 0 :=
  rfl

theorem operatorExtension_mulVec_regionSplit_symm (S : Finset ι)
    (O : Matrix ({i // i ∈ S} → Fin 2) ({i // i ∈ S} → Fin 2) ℂ) (v : (ι → Fin 2) → ℂ)
    (x : {i // i ∈ S} → Fin 2) (w : {i // i ∉ S} → Fin 2) :
    (operatorExtension S O *ᵥ v) ((regionSplit S).symm (x, w)) =
      ∑ y, O x y * v ((regionSplit S).symm (y, w)) := by
  simp only [mulVec, dotProduct]
  rw [← (regionSplit S).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single w]
  · rw [operatorExtension_regionSplit_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      ite_eq_left rfl]
  · intro w' _ hw'
    rw [operatorExtension_regionSplit_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      ite_eq_right (fun h => hw' h.symm), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

def splitProduct (S : Finset ι) (u : ({i // i ∈ S} → Fin 2) → ℂ)
    (w : ({i // i ∉ S} → Fin 2) → ℂ) : (ι → Fin 2) → ℂ :=
  fun c => u (fun j => c j.1) * w (fun j => c j.1)

omit [Fintype ι] in
theorem splitProduct_regionSplit_symm (S : Finset ι) (u : ({i // i ∈ S} → Fin 2) → ℂ)
    (w : ({i // i ∉ S} → Fin 2) → ℂ) (x : {i // i ∈ S} → Fin 2) (z : {i // i ∉ S} → Fin 2) :
    splitProduct S u w ((regionSplit S).symm (x, z)) = u x * w z := by
  have h1 : (fun j : {i // i ∈ S} => (regionSplit S).symm (x, z) j.1) = x := by
    funext j
    simp [regionSplit, j.2]
  have h2 : (fun j : {i // i ∉ S} => (regionSplit S).symm (x, z) j.1) = z := by
    funext j
    simp [regionSplit, j.2]
  simp only [splitProduct, h1, h2]

theorem sum_mul_star_self {α : Type*} [Fintype α] (f : α → ℂ) :
    ∑ z, f z * star (f z) = ((∑ z, ‖f z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [mul_comm, star_mul_self_eq]

theorem sum_star_mul_self {α : Type*} [Fintype α] (f : α → ℂ) :
    ∑ z, star (f z) * f z = ((∑ z, ‖f z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun z _ => star_mul_self_eq _

theorem qubitState_sum_splitProduct (S : Finset ι) {I : Type*} [Fintype I]
    (u : I → ({i // i ∈ S} → Fin 2) → ℂ) (w : I → ({i // i ∉ S} → Fin 2) → ℂ)
    (hw : ∀ i k, i ≠ k → ∑ z, w i z * star (w k z) = 0) (x y : {i // i ∈ S} → Fin 2) :
    qubitState (∑ i, splitProduct S (u i) (w i)) S x y =
      ∑ i, (∑ z, w i z * star (w i z)) * (u i x * star (u i y)) := by
  rw [qubitState_regionSplit_apply]
  simp only [Finset.sum_apply, splitProduct_regionSplit_symm, star_sum, star_mul',
    Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, Finset.sum_eq_single i]
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    ring
  · intro k _ hki
    calc ∑ z, u i x * w i z * (star (u k y) * star (w k z))
        = (u i x * star (u k y)) * ∑ z, w i z * star (w k z) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          ring
      _ = 0 := by rw [hw i k (Ne.symm hki), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem operatorExtension_qubitState_splitProduct (S : Finset ι) {I : Type*} [Fintype I]
    (u : I → ({i // i ∈ S} → Fin 2) → ℂ) (w : I → ({i // i ∉ S} → Fin 2) → ℂ)
    (hu : ∀ i k, i ≠ k → ∑ y, star (u i y) * u k y = 0)
    (hw : ∀ i k, i ≠ k → ∑ z, w i z * star (w k z) = 0) (j : I) :
    operatorExtension S (qubitState (∑ i, splitProduct S (u i) (w i)) S) *ᵥ
        splitProduct S (u j) (w j) =
      (((∑ z, ‖w j z‖ ^ 2) * ∑ y, ‖u j y‖ ^ 2 : ℝ) : ℂ) • splitProduct S (u j) (w j) := by
  funext c
  obtain ⟨⟨x, z₀⟩, rfl⟩ := (regionSplit S).symm.surjective c
  rw [operatorExtension_mulVec_regionSplit_symm]
  simp only [qubitState_sum_splitProduct S u w hw, splitProduct_regionSplit_symm, Pi.smul_apply,
    smul_eq_mul]
  have h : ∀ y, (∑ i, (∑ z, w i z * star (w i z)) * (u i x * star (u i y))) *
      (u j y * w j z₀) =
        ∑ i, (∑ z, w i z * star (w i z)) * (u i x * star (u i y)) * (u j y * w j z₀) :=
    fun y => Finset.sum_mul _ _ _
  rw [Finset.sum_congr rfl fun y _ => h y, Finset.sum_comm, Finset.sum_eq_single j]
  · calc ∑ y, (∑ z, w j z * star (w j z)) * (u j x * star (u j y)) * (u j y * w j z₀)
        = (∑ z, w j z * star (w j z)) * (∑ y, star (u j y) * u j y) * (u j x * w j z₀) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ => ?_
          ring
      _ = _ := by rw [sum_mul_star_self, sum_star_mul_self, Complex.ofReal_mul]
  · intro i _ hij
    calc ∑ y, (∑ z, w i z * star (w i z)) * (u i x * star (u i y)) * (u j y * w j z₀)
        = (∑ z, w i z * star (w i z)) * u i x * w j z₀ * ∑ y, star (u i y) * u j y := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          ring
      _ = 0 := by rw [hu i j hij, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ j) h

theorem star_splitProduct_dotProduct (S : Finset ι) (u u' : ({i // i ∈ S} → Fin 2) → ℂ)
    (w w' : ({i // i ∉ S} → Fin 2) → ℂ) :
    star (splitProduct S u w) ⬝ᵥ splitProduct S u' w' =
      (∑ y, star (u y) * u' y) * ∑ z, star (w z) * w' z := by
  simp only [dotProduct, Pi.star_apply]
  rw [← (regionSplit S).symm.sum_comp, Fintype.sum_prod_type]
  simp only [splitProduct_regionSplit_symm, star_mul', Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring

end B0122
