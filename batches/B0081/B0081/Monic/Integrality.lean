module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap

@[expose] public noncomputable section

namespace B0081

open Polynomial

variable {A : Type*} [CommRing A]

theorem aeval_restrict_apply {M : Submodule ℤ A} (L : A)
    (hM : ∀ x ∈ M, LinearMap.mulLeft ℤ L x ∈ M) (q : ℤ[X]) (x : M) :
    ((aeval ((LinearMap.mulLeft ℤ L).restrict hM) q x : M) : A) = aeval L q * x := by
  revert x
  induction q using Polynomial.induction_on with
  | C a =>
    intro x
    rw [aeval_C, aeval_C, algebraMap_int_eq, eq_intCast, eq_intCast, intCast_apply_eq_smul,
      Submodule.coe_smul, zsmul_eq_mul]
  | add p q hp hq =>
    intro x
    rw [map_add, map_add, LinearMap.add_apply, Submodule.coe_add, hp, hq, add_mul]
  | monomial n a h =>
    intro x
    have e1 : aeval ((LinearMap.mulLeft ℤ L).restrict hM) (C a * X ^ (n + 1)) =
        aeval ((LinearMap.mulLeft ℤ L).restrict hM) (C a * X ^ n) *
          (LinearMap.mulLeft ℤ L).restrict hM := by
      rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    have e2 : aeval L (C a * X ^ (n + 1)) = aeval L (C a * X ^ n) * L := by
      rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    rw [e1, e2, mul_apply_eq_comp, h]
    simp only [LinearMap.coe_restrict_apply, LinearMap.mulLeft_apply]
    ring

theorem mul_mem_of_mem_span (N : Submodule ℤ A) (c : A) (T : Set A) (hc : ∀ y ∈ T, c * y ∈ N)
    {x : A} (hx : x ∈ Submodule.span ℤ T) : c * x ∈ N := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact hc x hx
  | zero => rw [mul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hx

theorem exists_monic_of_forall_mem_span (L : A) (P : Submodule ℤ A) (hP : P.FG)
    (h : ∀ v ∈ P, ∃ n : ℕ, L ^ n * v ∈ Submodule.span ℤ {x | ∃ w ∈ P, ∃ j < n, x = L ^ j * w}) :
    ∃ p : ℤ[X], p.Monic ∧ ∀ v ∈ P, aeval L p * v = 0 := by
  classical
  obtain ⟨s, hs⟩ := hP
  have hsP : ∀ v ∈ s, v ∈ P := fun v hv ↦ hs ▸ Submodule.subset_span hv
  choose! n hn using fun v (hv : v ∈ s) ↦ h v (hsP v hv)
  set D := ∑ v ∈ s, n v + 1 with hD
  have hnD : ∀ v ∈ s, n v < D := fun v hv ↦ by
    have := Finset.single_le_sum (f := n) (fun _ _ ↦ Nat.zero_le _) hv
    omega
  let M : Submodule ℤ A := Submodule.span ℤ {x | ∃ w ∈ P, ∃ j < D, x = L ^ j * w}
  have hPN : ∀ (N : Submodule ℤ A) (c : A), (∀ v ∈ s, c * v ∈ N) → ∀ w ∈ P, c * w ∈ N := by
    intro N c hc w hw
    rw [← hs] at hw
    exact mul_mem_of_mem_span N c _ hc hw
  have hLD : ∀ w ∈ P, L ^ D * w ∈ M := by
    refine hPN M _ fun v hv ↦ ?_
    have h1 : L ^ D * v = L ^ (D - n v) * (L ^ n v * v) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (hnD v hv).le]
    rw [h1]
    refine mul_mem_of_mem_span M _ _ (fun y hy ↦ ?_) (hn v hv)
    obtain ⟨w, hw, j, hj, rfl⟩ := hy
    refine Submodule.subset_span ⟨w, hw, j + (D - n v), by have := hnD v hv; omega, ?_⟩
    rw [← mul_assoc, ← pow_add, add_comm]
  have hstab : ∀ x ∈ M, LinearMap.mulLeft ℤ L x ∈ M := by
    intro x hx
    refine mul_mem_of_mem_span M L _ (fun y hy ↦ ?_) hx
    obtain ⟨w, hw, j, hj, rfl⟩ := hy
    rw [← mul_assoc, ← pow_succ']
    by_cases hj' : j + 1 < D
    · exact Submodule.subset_span ⟨w, hw, j + 1, hj', rfl⟩
    · rw [show j + 1 = D by omega]
      exact hLD w hw
  have hfin : Module.Finite ℤ M := by
    let T : Set A := (fun p : A × ℕ ↦ L ^ p.2 * p.1) '' ((s : Set A) ×ˢ (Set.Iio D))
    have hT : T.Finite := ((s.finite_toSet).prod (Set.finite_Iio D)).image _
    have hMT : M = Submodule.span ℤ T := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨w, hw, j, hj, rfl⟩
        exact hPN (Submodule.span ℤ T) (L ^ j)
          (fun v hv ↦ Submodule.subset_span ⟨(v, j), ⟨hv, hj⟩, rfl⟩) w hw
      · rw [Submodule.span_le]
        rintro _ ⟨⟨v, j⟩, ⟨hv, hj⟩, rfl⟩
        exact Submodule.subset_span ⟨v, hsP v hv, j, hj, rfl⟩
    rw [hMT]
    exact Module.Finite.span_of_finite ℤ hT
  obtain ⟨p, hp, hpf⟩ :=
    LinearMap.exists_monic_and_aeval_eq_zero ℤ ((LinearMap.mulLeft ℤ L).restrict hstab)
  refine ⟨p, hp, fun v hv ↦ ?_⟩
  have hvM : v ∈ M := Submodule.subset_span ⟨v, hv, 0, by omega, by rw [pow_zero, one_mul]⟩
  have := aeval_restrict_apply L hstab p ⟨v, hvM⟩
  rw [hpf, LinearMap.zero_apply, Submodule.coe_zero] at this
  exact this.symm

end B0081
