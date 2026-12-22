module

public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

@[expose] public section

namespace B0052

open Matrix

section Ring

variable {R : Type*} [CommRing R]

theorem cross_smul_left (t : R) (x y : Fin 3 → R) : (t • x) ⨯₃ y = t • (x ⨯₃ y) := by
  rw [map_smul, LinearMap.smul_apply]

theorem cross_smul_right (t : R) (x y : Fin 3 → R) : x ⨯₃ (t • y) = t • (x ⨯₃ y) :=
  map_smul _ t y

theorem cramer (x y z v : Fin 3 → R) :
    (x ⬝ᵥ y ⨯₃ z) • v = (v ⬝ᵥ y ⨯₃ z) • x + (x ⬝ᵥ v ⨯₃ z) • y + (x ⬝ᵥ y ⨯₃ v) • z := by
  simp_rw [cross_apply, vec3_dotProduct]
  ext i
  fin_cases i <;>
  · simp only [Fin.isValue, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.reduceFinMk, cons_val,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

theorem dual_cramer (x y z n : Fin 3 → R) :
    (x ⬝ᵥ y ⨯₃ z) • n =
      (x ⬝ᵥ n) • (y ⨯₃ z) + (y ⬝ᵥ n) • (z ⨯₃ x) + (z ⬝ᵥ n) • (x ⨯₃ y) := by
  simp_rw [cross_apply, vec3_dotProduct]
  ext i
  fin_cases i <;>
  · simp only [Fin.isValue, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.reduceFinMk, cons_val,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

end Ring

variable {K : Type*} [Field K]

theorem eq_smul_of_cross_eq_zero {x y : Fin 3 → K} (hx : x ≠ 0) (h : x ⨯₃ y = 0) :
    ∃ t : K, y = t • x := by
  by_contra hne
  push Not at hne
  exact crossProduct_ne_zero_iff_linearIndependent.mpr
    ((LinearIndependent.pair_iff' hx).mpr fun a ha => hne a ha.symm) h

theorem eq_smul_cross {u x y : Fin 3 → K} (hx : x ⬝ᵥ u = 0) (hy : y ⬝ᵥ u = 0)
    (h : x ⨯₃ y ≠ 0) : ∃ t : K, u = t • (x ⨯₃ y) := by
  apply eq_smul_of_cross_eq_zero h
  rw [cross_cross_eq_smul_sub_smul, hx, hy, zero_smul, zero_smul, sub_zero]

theorem cross_eq_zero_of_common {u v x y : Fin 3 → K} (hxu : x ⬝ᵥ u = 0) (hyu : y ⬝ᵥ u = 0)
    (hxv : x ⬝ᵥ v = 0) (hyv : y ⬝ᵥ v = 0) (h : x ⨯₃ y ≠ 0) : u ⨯₃ v = 0 := by
  obtain ⟨s, rfl⟩ := eq_smul_cross hxu hyu h
  obtain ⟨t, rfl⟩ := eq_smul_cross hxv hyv h
  rw [cross_smul_left, cross_smul_right, cross_self, smul_zero, smul_zero]

theorem dotProduct_eq_zero_of_cross {v w x : Fin 3 → K} (hv : v ≠ 0) (h : v ⨯₃ w = 0)
    (hx : x ⬝ᵥ v = 0) : x ⬝ᵥ w = 0 := by
  obtain ⟨t, rfl⟩ := eq_smul_of_cross_eq_zero hv h
  rw [dotProduct_smul, hx, smul_zero]

theorem cross_eq_zero_of_cross {v a b : Fin 3 → K} (hv : v ≠ 0) (ha : v ⨯₃ a = 0)
    (hb : v ⨯₃ b = 0) : a ⨯₃ b = 0 := by
  obtain ⟨s, rfl⟩ := eq_smul_of_cross_eq_zero hv ha
  obtain ⟨t, rfl⟩ := eq_smul_of_cross_eq_zero hv hb
  rw [cross_smul_left, cross_smul_right, cross_self, smul_zero, smul_zero]

theorem triple_eq_zero_of_orthogonal {u x y z : Fin 3 → K} (hu : u ≠ 0) (hx : x ⬝ᵥ u = 0)
    (hy : y ⬝ᵥ u = 0) (hz : z ⬝ᵥ u = 0) : x ⬝ᵥ y ⨯₃ z = 0 := by
  have h := dual_cramer x y z u
  rw [hx, hy, hz, zero_smul, zero_smul, zero_smul, add_zero, add_zero] at h
  exact (smul_eq_zero.mp h).resolve_right hu

theorem dotProduct_eq_zero_of_triple {u x y z : Fin 3 → K} (h : x ⨯₃ y ≠ 0)
    (hx : x ⬝ᵥ u = 0) (hy : y ⬝ᵥ u = 0) (hz : z ⬝ᵥ x ⨯₃ y = 0) : z ⬝ᵥ u = 0 := by
  obtain ⟨t, rfl⟩ := eq_smul_cross hx hy h
  rw [dotProduct_smul, hz, smul_zero]

theorem triple_single (x y : Fin 3 → K) (i : Fin 3) :
    x ⬝ᵥ y ⨯₃ Pi.single i 1 = (x ⨯₃ y) i := by
  rw [triple_product_permutation, triple_product_permutation, single_dotProduct, one_mul]

theorem exists_dotProduct_eq {u : Fin 3 → K} (hu : u ≠ 0) (a : K) : ∃ m, m ⬝ᵥ u = a := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  refine ⟨Pi.single i (a / u i), ?_⟩
  rw [single_dotProduct, div_mul_cancel₀ a hi]

theorem exists_dotProduct_eq_two {u v : Fin 3 → K} (h : u ⨯₃ v ≠ 0) (a b : K) :
    ∃ m, m ⬝ᵥ u = a ∧ m ⬝ᵥ v = b := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  have hD : u ⬝ᵥ v ⨯₃ Pi.single i 1 ≠ 0 := by
    rw [triple_single]
    exact hi
  refine ⟨(u ⬝ᵥ v ⨯₃ Pi.single i 1)⁻¹ •
    (a • (v ⨯₃ Pi.single i 1) + b • (Pi.single i 1 ⨯₃ u)), ?_, ?_⟩
  · rw [smul_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct,
      dotProduct_comm (v ⨯₃ _), dotProduct_comm (_ ⨯₃ u), dot_cross_self, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, mul_zero, add_zero, mul_comm a, ← mul_assoc, inv_mul_cancel₀ hD,
      one_mul]
  · rw [smul_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct,
      dotProduct_comm (v ⨯₃ _), dotProduct_comm (_ ⨯₃ u), dot_self_cross,
      ← triple_product_permutation u v, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_zero, zero_add,
      mul_comm b, ← mul_assoc, inv_mul_cancel₀ hD, one_mul]

theorem submodule_trichotomy (S : Submodule K (Fin 3 → K)) :
    S = ⊤ ∨ (∃ n : Fin 3 → K, n ≠ 0 ∧ ∀ v, v ∈ S ↔ n ⬝ᵥ v = 0) ∨
      ∃ r : Fin 3 → K, r ≠ 0 ∧ ∀ v ∈ S, ∃ t : K, v = t • r := by
  by_cases hrank2 : ∃ a ∈ S, ∃ b ∈ S, a ⨯₃ b ≠ 0
  · obtain ⟨a, ha, b, hb, hab⟩ := hrank2
    by_cases hspan : ∃ v ∈ S, v ⬝ᵥ a ⨯₃ b ≠ 0
    · left
      obtain ⟨v, hv, hD⟩ := hspan
      rw [← triple_product_permutation, ← triple_product_permutation] at hD
      rw [eq_top_iff]
      intro x _
      have hc : (a ⬝ᵥ b ⨯₃ v) • x ∈ S := by
        rw [cramer]
        exact S.add_mem (S.add_mem (S.smul_mem _ ha) (S.smul_mem _ hb)) (S.smul_mem _ hv)
      have hx := S.smul_mem (a ⬝ᵥ b ⨯₃ v)⁻¹ hc
      rwa [smul_smul, inv_mul_cancel₀ hD, one_smul] at hx
    · right
      left
      push Not at hspan
      refine ⟨a ⨯₃ b, hab, fun v => ⟨fun hv => ?_, fun hv => ?_⟩⟩
      · rw [dotProduct_comm]
        exact hspan v hv
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
      have hD : a ⬝ᵥ b ⨯₃ Pi.single i 1 ≠ 0 := by
        rw [triple_single]
        exact hi
      have h0 : a ⬝ᵥ b ⨯₃ v = 0 := by
        rw [triple_product_permutation, triple_product_permutation, dotProduct_comm]
        exact hv
      have hc : (a ⬝ᵥ b ⨯₃ Pi.single i 1) • v ∈ S := by
        rw [cramer, h0, zero_smul, add_zero]
        exact S.add_mem (S.smul_mem _ ha) (S.smul_mem _ hb)
      have hx := S.smul_mem (a ⬝ᵥ b ⨯₃ Pi.single i 1)⁻¹ hc
      rwa [smul_smul, inv_mul_cancel₀ hD, one_smul] at hx
  · right
    right
    push Not at hrank2
    by_cases hnz : ∃ r ∈ S, r ≠ 0
    · obtain ⟨r, hr, hr0⟩ := hnz
      exact ⟨r, hr0, fun v hv => eq_smul_of_cross_eq_zero hr0 (hrank2 r hr v hv)⟩
    · push Not at hnz
      refine ⟨Pi.single 0 1, by simp, fun v hv => ⟨0, ?_⟩⟩
      rw [zero_smul]
      exact hnz v hv

end B0052
