module

public import B0206.Mixed.Marcinkiewicz
public import B0206.Mixed.Duality
public import B0206.Defs.Forest
public import Mathlib.Analysis.InnerProductSpace.Dual

@[expose] public section

namespace B0206.Mixed

open Finset Matrix

theorem lp_le_sum {ι : Type*} (s : Finset ι) {r : ℝ} (hr : 1 ≤ r) {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) : (∑ i ∈ s, x i ^ r) ^ (1 / r) ≤ ∑ i ∈ s, x i := by
  have hr0 : 0 < r := by linarith
  set S := ∑ i ∈ s, x i with hS
  have hS0 : 0 ≤ S := sum_nonneg fun i _ => hx i
  have h : ∑ i ∈ s, x i ^ r ≤ S ^ r := by
    calc ∑ i ∈ s, x i ^ r = ∑ i ∈ s, x i ^ (r - 1) * x i := by
          refine sum_congr rfl fun i _ => ?_
          rw [← Real.rpow_add_one' (hx i) (by linarith), sub_add_cancel]
      _ ≤ ∑ i ∈ s, S ^ (r - 1) * x i := by
          refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (hx i)
          exact Real.rpow_le_rpow (hx i) (single_le_sum (fun j _ => hx j) hi) (by linarith)
      _ = S ^ (r - 1) * S := (mul_sum _ _ _).symm
      _ = S ^ r := by rw [← Real.rpow_add_one' hS0 (by linarith), sub_add_cancel]
  calc (∑ i ∈ s, x i ^ r) ^ (1 / r) ≤ (S ^ r) ^ (1 / r) :=
        Real.rpow_le_rpow (sum_nonneg fun i _ => Real.rpow_nonneg (hx i) _) h (by positivity)
    _ = S := rpow_rpow_one_div hS0 hr0.ne'

def matrixTensorLin {R : Type*} [AddCommGroup R] [Module ℝ R] {m n : ℕ}
    (M : Matrix (Fin n) (Fin m) ℝ) : (Fin m → R) →ₗ[ℝ] (Fin n → R) where
  toFun F i := ∑ j, M i j • F j
  map_add' F G := by
    funext i
    simp [smul_add, sum_add_distrib]
  map_smul' c F := by
    funext i
    simp [smul_sum, smul_smul, mul_comm]

theorem matrixTensorLin_apply {R : Type*} [AddCommGroup R] [Module ℝ R] {m n : ℕ}
    (M : Matrix (Fin n) (Fin m) ℝ) (F : Fin m → R) (i : Fin n) :
    matrixTensorLin M F i = ∑ j, M i j • F j := rfl

theorem matrixNormLE_nonneg {r s c : ℝ} {m n : ℕ} (hm : 1 ≤ m)
    {M : Matrix (Fin n) (Fin m) ℝ} (hM : MatrixNormLE r s M c) : 0 ≤ c := by
  have h := hM (fun _ => 1)
  have h1 : 0 < lpNormFin r (fun _ : Fin m => (1 : ℝ)) := by
    unfold lpNormFin
    simp only [abs_one, Real.one_rpow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    have : (0 : ℝ) < m := by exact_mod_cast hm
    positivity
  have h2 : 0 ≤ lpNormFin s (M *ᵥ fun _ => (1 : ℝ)) :=
    Real.rpow_nonneg (sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _) _
  by_contra hneg
  nlinarith [mul_neg_of_neg_of_pos (not_le.mp hneg) h1]

theorem matrix_tensor_dual_euclidean {d m n : ℕ} {r s c : ℝ} (hr : 1 ≤ r) (hrs : r ≤ s)
    (M : Matrix (Fin n) (Fin m) ℝ) (hM : MatrixNormLE r s M c)
    (φ : Fin m → StrongDual ℝ (EuclideanSpace ℝ (Fin d))) :
    (∑ i, ‖∑ j, M i j • φ j‖ ^ s) ^ (1 / s) ≤ c * (∑ j, ‖φ j‖ ^ r) ^ (1 / r) := by
  set D := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) with hD
  set z : Fin m → EuclideanSpace ℝ (Fin d) := fun j => D.symm (φ j) with hz
  have e1 : ∀ i, ‖∑ j, M i j • φ j‖ = ‖∑ j, M i j • z j‖ := fun i => by
    rw [← D.norm_map (∑ j, M i j • z j)]
    congr 1
    simp [hz, map_sum]
  have e2 : ∀ j, ‖φ j‖ = ‖z j‖ := fun j => by simp [hz]
  simp_rw [e1, e2]
  exact matrix_tensor_euclidean hr hrs M hM z

theorem kNorm_map_le {E E' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E']
    [Module ℝ E'] {A B : E → ℝ} {A' B' : E' → ℝ} (hA : IsNormFun A) (hB : IsNormFun B)
    (hA' : IsNormFun A') (hB' : IsNormFun B') (L : E →ₗ[ℝ] E') {c p : ℝ} (hc : 0 ≤ c)
    (hp : 0 < p) (hLA : ∀ g, A' (L g) ≤ c * A g) (hLB : ∀ g, B' (L g) ≤ c * B g) (f : E)
    (hsum : Summable fun j : ℤ =>
      ((2 : ℝ) ^ (-(j : ℝ) * (1 - 1 / p)) * kFun A B ((2 : ℝ) ^ (j : ℝ)) f) ^ p) :
    kNorm A' B' p (L f) ≤ c * kNorm A B p f := by
  have hw : ∀ j : ℤ, 0 < (2 : ℝ) ^ (-(j : ℝ) * (1 - 1 / p)) := fun j => two_rpow_pos _
  have hK0 : ∀ j : ℤ, 0 ≤ (2 : ℝ) ^ (-(j : ℝ) * (1 - 1 / p)) * kFun A B ((2 : ℝ) ^ (j : ℝ)) f :=
    fun j => mul_nonneg (hw j).le (kFun_nonneg hA hB (two_rpow_pos _).le f)
  have hle : ∀ j : ℤ, (2 : ℝ) ^ (-(j : ℝ) * (1 - 1 / p)) * kFun A' B' ((2 : ℝ) ^ (j : ℝ)) (L f) ≤
      c * ((2 : ℝ) ^ (-(j : ℝ) * (1 - 1 / p)) * kFun A B ((2 : ℝ) ^ (j : ℝ)) f) := fun j => by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (kFun_map_le hA' hB' L hc (two_rpow_pos _).le hLA hLB f) (hw j).le
  have hsum' : Summable fun j : ℤ =>
      (c * ((2 : ℝ) ^ (-(j : ℝ) * (1 - 1 / p)) * kFun A B ((2 : ℝ) ^ (j : ℝ)) f)) ^ p := by
    simp_rw [Real.mul_rpow hc (hK0 _)]
    exact hsum.mul_left _
  calc kNorm A' B' p (L f)
      ≤ (∑' j : ℤ, (c * ((2 : ℝ) ^ (-(j : ℝ) * (1 - 1 / p)) *
          kFun A B ((2 : ℝ) ^ (j : ℝ)) f)) ^ p) ^ (1 / p) :=
        tsum_rpow_le_of_le hp (fun j => mul_nonneg (hw j).le
          (kFun_nonneg hA' hB' (two_rpow_pos _).le _)) hle hsum'
    _ = c * kNorm A B p f := by
        simp_rw [Real.mul_rpow hc (hK0 _)]
        rw [tsum_mul_left, Real.mul_rpow (Real.rpow_nonneg hc _)
          (tsum_nonneg fun j => Real.rpow_nonneg (hK0 j) _), rpow_rpow_one_div hc hp.ne']
        rfl

namespace Forest

variable (T : NormedForest)

theorem increment_of_none {v : T.Node} (h : T.parent v = none) (f : T.Family) :
    T.increment f v = f v := by
  unfold NormedForest.increment
  split
  · rfl
  · rename_i u h'
    rw [h] at h'
    exact absurd h' (by simp)

theorem increment_of_some {v u : T.Node} (h : T.parent v = some u) (f : T.Family) :
    T.increment f v = f v - T.edge v u h (f u) := by
  unfold NormedForest.increment
  split
  · rename_i h'
    rw [h] at h'
    exact absurd h' (by simp)
  · rename_i u' h'
    have e : u' = u := by
      rw [h] at h'
      exact (Option.some.inj h').symm
    subst e
    rfl

theorem increment_sum_smul {m : ℕ} (c : Fin m → ℝ) (F : Fin m → T.Family) (v : T.Node) :
    T.increment (∑ j, c j • F j) v = ∑ j, c j • T.increment (F j) v := by
  cases h : T.parent v with
  | none =>
    simp only [increment_of_none T h, Finset.sum_apply, Pi.smul_apply]
  | some u =>
    simp only [increment_of_some T h, Finset.sum_apply, Pi.smul_apply, map_sum, map_smul,
      smul_sub, Finset.sum_sub_distrib]

theorem phi_sum_smul {m : ℕ} (c : Fin m → ℝ) (M : Fin m → T.DualFamily) (u : T.Node) :
    T.phi (∑ j, c j • M j) u = ∑ j, c j • T.phi (M j) u := by
  ext x
  simp only [NormedForest.phi, Finset.sum_apply, Pi.smul_apply, FunLike.coe_sum,
    ContinuousLinearMap.coe_comp, FunLike.coe_smul, Function.comp_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_comm

theorem normB_nonneg (f : T.Family) : 0 ≤ T.normB f :=
  Real.iSup_nonneg fun _ => norm_nonneg _

theorem norm_le_normB (f : T.Family) (v : T.Node) : ‖f v‖ ≤ T.normB f := by
  unfold NormedForest.normB
  exact le_ciSup (f := fun v => ‖f v‖) (Set.finite_range _).bddAbove v

theorem dualB_nonneg (μ : T.DualFamily) : 0 ≤ T.dualB μ :=
  Real.iSup_nonneg fun _ => norm_nonneg _

theorem norm_phi_le_dualB (μ : T.DualFamily) (u : T.Node) : ‖T.phi μ u‖ ≤ T.dualB μ := by
  unfold NormedForest.dualB
  exact le_ciSup (f := fun u => ‖T.phi μ u‖) (Set.finite_range _).bddAbove u

theorem tensorB_le {r : ℝ} (hr : 0 < r) (n : ℕ) (F : Fin n → T.Family) :
    T.tensorB r n F ≤ (∑ i, T.normB (F i) ^ r) ^ (1 / r) := by
  unfold NormedForest.tensorB
  refine Real.iSup_le (fun v => ?_)
    (Real.rpow_nonneg (sum_nonneg fun i _ => Real.rpow_nonneg (normB_nonneg T _) _) _)
  have := lp_le_mul_lp univ hr zero_le_one (fun i => norm_nonneg (F i v))
    (fun i => normB_nonneg T (F i)) (fun i => by rw [one_mul]; exact norm_le_normB T (F i) v)
  rwa [one_mul] at this

theorem dualTensorB_le {r : ℝ} (hr : 0 < r) (n : ℕ) (M : Fin n → T.DualFamily) :
    T.dualTensorB r n M ≤ (∑ i, T.dualB (M i) ^ r) ^ (1 / r) := by
  unfold NormedForest.dualTensorB
  refine Real.iSup_le (fun u => ?_)
    (Real.rpow_nonneg (sum_nonneg fun i _ => Real.rpow_nonneg (dualB_nonneg T _) _) _)
  have := lp_le_mul_lp univ hr zero_le_one (fun i => norm_nonneg (T.phi (M i) u))
    (fun i => dualB_nonneg T (M i)) (fun i => by rw [one_mul]; exact norm_phi_le_dualB T (M i) u)
  rwa [one_mul] at this

theorem tensorA_le_sum {r : ℝ} (hr : 1 ≤ r) (n : ℕ) (F : Fin n → T.Family) :
    T.tensorA r n F ≤ ∑ i, T.normA (F i) := by
  unfold NormedForest.tensorA NormedForest.normA
  rw [Finset.sum_comm]
  exact sum_le_sum fun v _ => lp_le_sum univ hr fun i => norm_nonneg _

theorem dualTensorA_le_sum {r : ℝ} (hr : 1 ≤ r) (n : ℕ) (M : Fin n → T.DualFamily) :
    T.dualTensorA r n M ≤ ∑ i, T.dualA (M i) := by
  unfold NormedForest.dualTensorA NormedForest.dualA
  rw [Finset.sum_comm]
  exact sum_le_sum fun v _ => lp_le_sum univ hr fun i => norm_nonneg _

end Forest

namespace Hilbert

variable (T : HilbertForest)

theorem tensorA_matrix_le {r s c : ℝ} (hr : 1 ≤ r) (hrs : r ≤ s) {m n : ℕ}
    (M : Matrix (Fin n) (Fin m) ℝ) (hM : MatrixNormLE r s M c) (F : Fin m → T.toNormed.Family) :
    T.toNormed.tensorA s n (matrixTensorLin M F) ≤ c * T.toNormed.tensorA r m F := by
  unfold NormedForest.tensorA
  rw [mul_sum]
  refine sum_le_sum fun v _ => ?_
  simp only [matrixTensorLin_apply, Forest.increment_sum_smul]
  exact matrix_tensor_euclidean (d := T.dim v) hr hrs M hM
    (fun j => T.toNormed.increment (F j) v)

theorem tensorB_matrix_le {r s c : ℝ} (hr : 1 ≤ r) (hrs : r ≤ s) (hc : 0 ≤ c) {m n : ℕ}
    (M : Matrix (Fin n) (Fin m) ℝ) (hM : MatrixNormLE r s M c) (F : Fin m → T.toNormed.Family) :
    T.toNormed.tensorB s n (matrixTensorLin M F) ≤ c * T.toNormed.tensorB r m F := by
  unfold NormedForest.tensorB
  have hr0 : 0 < r := by linarith
  refine Real.iSup_le (fun v => ?_) (mul_nonneg hc (Real.iSup_nonneg fun v =>
    Real.rpow_nonneg (sum_nonneg fun j _ => Real.rpow_nonneg (norm_nonneg _) _) _))
  have h := matrix_tensor_euclidean (d := T.dim v) hr hrs M hM (fun j => F j v)
  simp only [matrixTensorLin_apply, Finset.sum_apply, Pi.smul_apply]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hc)
  exact le_ciSup (f := fun v => (∑ j, ‖F j v‖ ^ r) ^ (1 / r)) (Set.finite_range _).bddAbove v

theorem dualTensorA_matrix_le {r s c : ℝ} (hr : 1 ≤ r) (hrs : r ≤ s) {m n : ℕ}
    (M : Matrix (Fin n) (Fin m) ℝ) (hM : MatrixNormLE r s M c)
    (Φ : Fin m → T.toNormed.DualFamily) :
    T.toNormed.dualTensorA s n (matrixTensorLin M Φ) ≤ c * T.toNormed.dualTensorA r m Φ := by
  unfold NormedForest.dualTensorA
  rw [mul_sum]
  refine sum_le_sum fun v _ => ?_
  simp only [matrixTensorLin_apply, Finset.sum_apply, Pi.smul_apply]
  exact matrix_tensor_dual_euclidean (d := T.dim v) hr hrs M hM (fun j => Φ j v)

theorem dualTensorB_matrix_le {r s c : ℝ} (hr : 1 ≤ r) (hrs : r ≤ s) (hc : 0 ≤ c) {m n : ℕ}
    (M : Matrix (Fin n) (Fin m) ℝ) (hM : MatrixNormLE r s M c)
    (Φ : Fin m → T.toNormed.DualFamily) :
    T.toNormed.dualTensorB s n (matrixTensorLin M Φ) ≤ c * T.toNormed.dualTensorB r m Φ := by
  unfold NormedForest.dualTensorB
  have hr0 : 0 < r := by linarith
  refine Real.iSup_le (fun u => ?_) (mul_nonneg hc (Real.iSup_nonneg fun u =>
    Real.rpow_nonneg (sum_nonneg fun j _ => Real.rpow_nonneg (norm_nonneg _) _) _))
  have h := matrix_tensor_dual_euclidean (d := T.dim u) hr hrs M hM
    (fun j => T.toNormed.phi (Φ j) u)
  simp only [matrixTensorLin_apply, Forest.phi_sum_smul]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hc)
  exact le_ciSup (f := fun u => (∑ j, ‖T.toNormed.phi (Φ j) u‖ ^ r) ^ (1 / r))
    (Set.finite_range _).bddAbove u

end Hilbert

end B0206.Mixed
