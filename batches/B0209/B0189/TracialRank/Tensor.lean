module

public import B0189.TracialRank.Corner
public import Mathlib.Algebra.Star.TensorProduct
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness
public import Mathlib.RingTheory.TensorProduct.Basic

@[expose] public section

noncomputable section

namespace B0189

open Statements TensorProduct Matrix
open scoped ComplexOrder InnerProductSpace

section Squares

variable {D : Type} [Ring D] [StarRing D] [Algebra ℂ D] [StarModule ℂ D]

def hermitianSquares (D : Type) [Ring D] [StarRing D] : AddSubmonoid D :=
  AddSubmonoid.closure (Set.range fun s : D => star s * s)

omit [Algebra ℂ D] [StarModule ℂ D] in
theorem star_mul_self_mem_hermitianSquares (s : D) : star s * s ∈ hermitianSquares D :=
  AddSubmonoid.subset_closure ⟨s, rfl⟩

omit [Algebra ℂ D] [StarModule ℂ D] in
theorem conj_mem_hermitianSquares {z : D} (hz : z ∈ hermitianSquares D) (y : D) :
    star y * z * y ∈ hermitianSquares D := by
  induction hz using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    have e : star y * (star s * s) * y = star (s * y) * (s * y) := by
      rw [star_mul]
      simp only [mul_assoc]
    rw [e]
    exact star_mul_self_mem_hermitianSquares _
  | zero => simp
  | add x z _ _ hx hz =>
    rw [mul_add, add_mul]
    exact (hermitianSquares D).add_mem hx hz

omit [StarModule ℂ D] in
theorem nonneg_of_mem_hermitianSquares (f : D →ₗ[ℂ] ℂ) (hf : ∀ a, 0 ≤ f (star a * a)) {z : D}
    (hz : z ∈ hermitianSquares D) : 0 ≤ f z := by
  induction hz using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    exact hf s
  | zero => simp
  | add x z _ _ hx hz =>
    rw [map_add]
    exact add_nonneg hx hz

omit [StarModule ℂ D] in
theorem re_le_of_mem_hermitianSquares (f : D →ₗ[ℂ] ℂ) (hf : ∀ a, 0 ≤ f (star a * a)) {x : D}
    {c : ℝ} (h : (c : ℂ) • (1 : D) - star x * x ∈ hermitianSquares D) (y : D) :
    (f (star (x * y) * (x * y))).re ≤ c * (f (star y * y)).re := by
  have h0 := nonneg_of_mem_hermitianSquares f hf (conj_mem_hermitianSquares h y)
  have e : star y * ((c : ℂ) • (1 : D) - star x * x) * y =
      (c : ℂ) • (star y * y) - star (x * y) * (x * y) := by
    rw [mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc, star_mul]
    simp only [mul_assoc]
  rw [e, map_sub, map_smul, smul_eq_mul] at h0
  have h1 := (Complex.le_def.1 h0).1
  rw [Complex.sub_re, Complex.re_ofReal_mul, Complex.zero_re] at h1
  linarith

omit [StarModule ℂ D] in
theorem re_add_le (f : D →ₗ[ℂ] ℂ) (hf : ∀ a, 0 ≤ f (star a * a)) (u v : D) :
    (f (star (u + v) * (u + v))).re ≤ 2 * (f (star u * u)).re + 2 * (f (star v * v)).re := by
  have h0 := (Complex.le_def.1 (hf (u - v))).1
  have e : star (u + v) * (u + v) + star (u - v) * (u - v) =
      (2 : ℂ) • (star u * u) + (2 : ℂ) • (star v * v) := by
    simp only [star_add, star_sub, add_mul, mul_add, sub_mul, mul_sub, two_smul]
    abel
  have h1 := congrArg (fun z => (f z).re) e
  simp only [map_add, map_smul, smul_eq_mul, Complex.add_re, Complex.mul_re,
    Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at h1
  rw [Complex.zero_re] at h0
  linarith

end Squares

section CStar

variable {A : Type} [CStarAlgebra A]

theorem norm_sq_smul_one_sub_mem (a : A) :
    ((‖a‖ ^ 2 : ℝ) : ℂ) • (1 : A) - star a * a ∈ hermitianSquares A := by
  let _ := CStarAlgebra.spectralOrder A
  let _ := CStarAlgebra.spectralOrderedRing A
  have h := sub_nonneg.2 (CStarAlgebra.star_mul_le_algebraMap_norm_sq a)
  rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul] at h
  exact StarOrderedRing.nonneg_iff.1 h

def Statements.TracialState.toTracialFunctional (τ : TracialState A) : TracialFunctional A where
  toLinearMap := τ.toLinearMap
  map_one := τ.map_one
  nonneg := τ.nonneg
  map_mul_comm := τ.map_mul_comm
  bounded a :=
    ⟨‖a‖ ^ 2, re_le_of_mem_hermitianSquares τ.toLinearMap τ.nonneg (norm_sq_smul_one_sub_mem a)⟩

end CStar

section Tensor

variable {A B : Type} [CStarAlgebra A] [CStarAlgebra B]

def tensorFunctional (τ : TracialState A) (σ : TracialState B) : A ⊗[ℂ] B →ₗ[ℂ] ℂ :=
  LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map τ.toLinearMap σ.toLinearMap

theorem tensorFunctional_tmul (τ : TracialState A) (σ : TracialState B) (a : A) (b : B) :
    tensorFunctional τ σ (a ⊗ₜ b) = τ.toLinearMap a * σ.toLinearMap b := by
  simp [tensorFunctional]

theorem tmul_mem_hermitianSquares {x : A} {y : B} (hx : x ∈ hermitianSquares A)
    (hy : y ∈ hermitianSquares B) : x ⊗ₜ[ℂ] y ∈ hermitianSquares (A ⊗[ℂ] B) := by
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    induction hy using AddSubmonoid.closure_induction with
    | mem y hy =>
      obtain ⟨t, rfl⟩ := hy
      rw [← Algebra.TensorProduct.tmul_mul_tmul, ← star_tmul]
      exact star_mul_self_mem_hermitianSquares _
    | zero => simp
    | add y y' _ _ hy hy' =>
      rw [tmul_add]
      exact (hermitianSquares (A ⊗[ℂ] B)).add_mem hy hy'
  | zero => simp
  | add x x' _ _ hx hx' =>
    rw [add_tmul]
    exact (hermitianSquares (A ⊗[ℂ] B)).add_mem hx hx'

theorem tensorFunctional_star_mul_self_nonneg (τ : TracialState A) (σ : TracialState B)
    (x : A ⊗[ℂ] B) : 0 ≤ tensorFunctional τ σ (star x * x) := by
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset x
  rw [← Finset.sum_coe_sort S (fun i => i.1 ⊗ₜ[ℂ] i.2)]
  have hsum : tensorFunctional τ σ
      (star (∑ i : S, i.1.1 ⊗ₜ[ℂ] i.1.2) * ∑ i : S, i.1.1 ⊗ₜ[ℂ] i.1.2) =
      ∑ i : S, ∑ j : S,
        τ.toLinearMap (star i.1.1 * j.1.1) * σ.toLinearMap (star i.1.2 * j.1.2) := by
    rw [star_sum, Finset.sum_mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [star_tmul, Algebra.TensorProduct.tmul_mul_tmul, tensorFunctional_tmul]
  rw [hsum]
  let φA := τ.toTracialFunctional
  let φB := σ.toTracialFunctional
  let M : Matrix S S ℂ := gram ℂ fun i : S => φA.toPreGNS i.1.1
  let N : Matrix S S ℂ := gram ℂ fun i : S => φB.toPreGNS i.1.2
  have hP := ((posSemidef_gram ℂ fun i : S => φA.toPreGNS i.1.1).hadamard
    (posSemidef_gram ℂ fun i : S => φB.toPreGNS i.1.2)).dotProduct_mulVec_nonneg fun _ => 1
  have e : star (fun _ : S => (1 : ℂ)) ⬝ᵥ ((M ⊙ N) *ᵥ fun _ => 1) =
      ∑ i : S, ∑ j : S,
        τ.toLinearMap (star i.1.1 * j.1.1) * σ.toLinearMap (star i.1.2 * j.1.2) := by
    simp only [dotProduct, mulVec, Pi.star_apply, star_one, one_mul, mul_one, hadamard_apply]
    rfl
  rw [← e]
  exact hP

def tensorTracialFunctional (τ : TracialState A) (σ : TracialState B) :
    TracialFunctional (A ⊗[ℂ] B) where
  toLinearMap := tensorFunctional τ σ
  map_one := by
    rw [Algebra.TensorProduct.one_def, tensorFunctional_tmul, τ.map_one, σ.map_one, one_mul]
  nonneg := tensorFunctional_star_mul_self_nonneg τ σ
  map_mul_comm x y := by
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      induction y using TensorProduct.inductionOn with
      | tmul a' b' =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          tensorFunctional_tmul, tensorFunctional_tmul, τ.map_mul_comm, σ.map_mul_comm]
      | add y y' hy hy' => rw [mul_add, add_mul, map_add, map_add, hy, hy']
    | add x x' hx hx' => rw [mul_add, add_mul, map_add, map_add, hx, hx']
  bounded x := by
    have hf := tensorFunctional_star_mul_self_nonneg τ σ
    suffices h : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, (tensorFunctional τ σ (star (x * y) * (x * y))).re ≤
        C * (tensorFunctional τ σ (star y * y)).re by
      obtain ⟨C, -, hC⟩ := h
      exact ⟨C, hC⟩
    have hmul : ∀ u w : A ⊗[ℂ] B, ∀ c d : ℝ, 0 ≤ c → 0 ≤ d →
        (∀ y, (tensorFunctional τ σ (star (u * y) * (u * y))).re ≤
          c * (tensorFunctional τ σ (star y * y)).re) →
        (∀ y, (tensorFunctional τ σ (star (w * y) * (w * y))).re ≤
          d * (tensorFunctional τ σ (star y * y)).re) →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ y, (tensorFunctional τ σ (star (u * w * y) * (u * w * y))).re ≤
          C * (tensorFunctional τ σ (star y * y)).re := by
      intro u w c d hc hd hu hw
      refine ⟨c * d, mul_nonneg hc hd, fun y => ?_⟩
      rw [mul_assoc u w y]
      calc _ ≤ c * (tensorFunctional τ σ (star (w * y) * (w * y))).re := hu (w * y)
        _ ≤ c * (d * (tensorFunctional τ σ (star y * y)).re) :=
          mul_le_mul_of_nonneg_left (hw y) hc
        _ = c * d * (tensorFunctional τ σ (star y * y)).re := by ring
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      have hab : a ⊗ₜ[ℂ] b = (a ⊗ₜ[ℂ] (1 : B)) * ((1 : A) ⊗ₜ[ℂ] b) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [hab]
      refine hmul _ _ (‖a‖ ^ 2) (‖b‖ ^ 2) (by positivity) (by positivity) ?_ ?_
      · refine re_le_of_mem_hermitianSquares _ hf ?_
        have hm := tmul_mem_hermitianSquares (norm_sq_smul_one_sub_mem a)
          (star_mul_self_mem_hermitianSquares (1 : B))
        convert hm using 1
        rw [star_tmul, Algebra.TensorProduct.tmul_mul_tmul, sub_tmul, ← smul_tmul',
          Algebra.TensorProduct.one_def, star_one, one_mul]
      · refine re_le_of_mem_hermitianSquares _ hf ?_
        have hm := tmul_mem_hermitianSquares (star_mul_self_mem_hermitianSquares (1 : A))
          (norm_sq_smul_one_sub_mem b)
        convert hm using 1
        rw [star_tmul, Algebra.TensorProduct.tmul_mul_tmul, tmul_sub, tmul_smul,
          Algebra.TensorProduct.one_def, star_one, one_mul]
    | add x x' hx hx' =>
      obtain ⟨c, hc, hcx⟩ := hx
      obtain ⟨d, hd, hdx⟩ := hx'
      refine ⟨2 * c + 2 * d, by positivity, fun y => ?_⟩
      rw [add_mul]
      calc _ ≤ 2 * (tensorFunctional τ σ (star (x * y) * (x * y))).re +
            2 * (tensorFunctional τ σ (star (x' * y) * (x' * y))).re := re_add_le _ hf _ _
        _ ≤ 2 * (c * (tensorFunctional τ σ (star y * y)).re) +
            2 * (d * (tensorFunctional τ σ (star y * y)).re) := by
          gcongr
          · exact hcx y
          · exact hdx y
        _ = (2 * c + 2 * d) * (tensorFunctional τ σ (star y * y)).re := by ring

end Tensor

end B0189

end
