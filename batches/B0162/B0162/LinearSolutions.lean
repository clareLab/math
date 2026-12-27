module

public import B0162.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

namespace B0162

open Finset Matrix Module

variable {m n : ℕ}

theorem rank_add_finrank_ker (M : Matrix (Fin m) (Fin n) (ZMod 2)) :
    M.rank + finrank (ZMod 2) (LinearMap.ker M.mulVecLin) = n := by
  have := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fin_fun] at this
  exact this

theorem finrank_add_minRank_le (A : PartialMatrix (ZMod 2) (Fin m) (Fin n))
    (L : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hL : ∀ x ∈ L, ∀ y ∈ L, x + y ∉ generatingSet A) :
    finrank (ZMod 2) L + minRank A ≤ n := by
  classical
  have hrow : ∀ i : Fin m, ∃ c : Fin n → ZMod 2, ∀ x ∈ L,
      (canonicalCompletion A *ᵥ x) i = ∑ j, (if A i j = none then c j else 0) * x j := by
    intro i
    let Lj : Fin n → (L →ₗ[ZMod 2] ZMod 2) := fun j =>
      if A i j = none then (LinearMap.proj j).comp L.subtype else 0
    let K : L →ₗ[ZMod 2] ZMod 2 :=
      (LinearMap.proj i).comp ((canonicalCompletion A).mulVecLin.comp L.subtype)
    have hker : ⨅ j, LinearMap.ker (Lj j) ≤ LinearMap.ker K := by
      intro x hx
      rw [Submodule.mem_iInf] at hx
      have hz : ∀ j, A i j = none → (x : Fin n → ZMod 2) j = 0 := by
        intro j hj
        have := hx j
        simpa [Lj, hj] using this
      have hnot := hL x x.2 0 L.zero_mem
      rw [add_zero] at hnot
      rw [LinearMap.mem_ker]
      by_contra hne
      exact hnot ⟨i, hz, zmod_two_eq_one_of_ne_zero hne⟩
    obtain ⟨c, hc⟩ :=
      (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).1 (mem_span_of_iInf_ker_le_ker hker)
    refine ⟨c, fun x hx => ?_⟩
    have h1 := LinearMap.congr_fun hc ⟨x, hx⟩
    rw [LinearMap.sum_apply] at h1
    refine Eq.trans h1.symm (sum_congr rfl fun j _ => ?_)
    by_cases hj : A i j = none <;> simp [Lj, hj]
  choose c hc using hrow
  let M' : Matrix (Fin m) (Fin n) (ZMod 2) := fun i j =>
    canonicalCompletion A i j + (if A i j = none then c i j else 0)
  have hM' : IsCompletion A M' := by
    intro i j a h
    simp [M', canonicalCompletion, h]
  have hker : L ≤ LinearMap.ker M'.mulVecLin := by
    intro x hx
    rw [LinearMap.mem_ker, mulVecLin_apply]
    funext i
    have := hc i x hx
    simp only [mulVec, dotProduct] at this
    simp only [M', mulVec, dotProduct, add_mul, sum_add_distrib, Pi.zero_apply]
    rw [this]
    exact CharTwo.add_self_eq_zero _
  have h1 := Submodule.finrank_mono hker
  have h2 := rank_add_finrank_ker M'
  have h3 := minRank_le hM'
  omega

theorem exists_independent_subspace (A : PartialMatrix (ZMod 2) (Fin m) (Fin n)) :
    ∃ L : Submodule (ZMod 2) (Fin n → ZMod 2), (∀ x ∈ L, ∀ y ∈ L, x + y ∉ generatingSet A) ∧
      finrank (ZMod 2) L + minRank A = n := by
  obtain ⟨M, hM, hr⟩ := exists_rank_eq_minRank A
  refine ⟨LinearMap.ker M.mulVecLin, fun x hx y hy ⟨i, hz, h1⟩ => ?_, by
    have := rank_add_finrank_ker M
    omega⟩
  rw [mulVec_apply_eq (isCompletion_canonicalCompletion A) hM i hz] at h1
  rw [LinearMap.mem_ker, mulVecLin_apply] at hx hy
  rw [mulVec_add, hx, hy, add_zero] at h1
  simp at h1

theorem minRank_le_of_isBroadcast (A : PartialMatrix (ZMod 2) (Fin m) (Fin n)) {k : ℕ}
    (w : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2)) (hw : IsBroadcast A w) :
    minRank A ≤ k := by
  have h := finrank_add_minRank_le A (LinearMap.ker w) (fun x hx y hy ⟨i, hz, h1⟩ => by
    rw [LinearMap.mem_ker] at hx hy
    have := hw i x y (hx.trans hy.symm) (fun j hj => zmod_two_eq_of_add_eq_zero (hz j hj))
    rw [mulVec_add, Pi.add_apply, this, CharTwo.add_self_eq_zero] at h1
    exact zero_ne_one h1)
  have h2 := LinearMap.finrank_range_add_finrank_ker w
  have h3 := Submodule.finrank_le (LinearMap.range w)
  rw [Module.finrank_fin_fun] at h2 h3
  omega

theorem exists_isBroadcast (A : PartialMatrix (ZMod 2) (Fin m) (Fin n)) :
    ∃ w : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (minRank A) → ZMod 2), IsBroadcast A w := by
  obtain ⟨M, hM, hr⟩ := exists_rank_eq_minRank A
  have hd : finrank (ZMod 2) (LinearMap.range M.mulVecLin) =
      finrank (ZMod 2) (Fin (minRank A) → ZMod 2) := by
    rw [Module.finrank_fin_fun]
    exact hr
  let e := LinearEquiv.ofFinrankEq _ _ hd
  refine ⟨e.toLinearMap.comp M.mulVecLin.rangeRestrict, fun i x y hxy hagree => ?_⟩
  have h0 : M.mulVecLin.rangeRestrict x = M.mulVecLin.rangeRestrict y :=
    e.injective (by simpa only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
      using hxy)
  have h1 : M *ᵥ x = M *ᵥ y := by simpa using congrArg Subtype.val h0
  have hz : ∀ j, A i j = none → (x + y) j = 0 := fun j hj => by
    simp [hagree j hj, CharTwo.add_self_eq_zero]
  have h2 := mulVec_apply_eq (isCompletion_canonicalCompletion A) hM i hz
  rw [mulVec_add, mulVec_add, Pi.add_apply, Pi.add_apply, h1, CharTwo.add_self_eq_zero] at h2
  exact zmod_two_eq_of_add_eq_zero h2

theorem linear_solutions : ∀ (m n : ℕ) (A : PartialMatrix (ZMod 2) (Fin m) (Fin n)),
    (∀ L : Submodule (ZMod 2) (Fin n → ZMod 2),
      (∀ x ∈ L, ∀ y ∈ L, ¬ (SimpleGraph.addCayley (generatingSet A)).Adj x y) →
        Module.finrank (ZMod 2) L + minRank A ≤ n) ∧
    (∃ L : Submodule (ZMod 2) (Fin n → ZMod 2),
      (∀ x ∈ L, ∀ y ∈ L, ¬ (SimpleGraph.addCayley (generatingSet A)).Adj x y) ∧
        Module.finrank (ZMod 2) L + minRank A = n) ∧
    (∀ (k : ℕ) (w : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2)), IsBroadcast A w →
      minRank A ≤ k) ∧
    ∃ w : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (minRank A) → ZMod 2), IsBroadcast A w := by
  intro m n A
  refine ⟨fun L hL => finrank_add_minRank_le A L fun x hx y hy h =>
    hL x hx y hy ((adj_iff A x y).2 h), ?_, fun k w hw => minRank_le_of_isBroadcast A w hw,
    exists_isBroadcast A⟩
  obtain ⟨L, hL, h⟩ := exists_independent_subspace A
  exact ⟨L, fun x hx y hy hadj => hL x hx y hy ((adj_iff A x y).1 hadj), h⟩

end B0162
