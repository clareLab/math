module

public import B0126.LogRatio.Achievability.Transform

@[expose] public section

namespace B0126.LogRatio

open B0073

theorem sum_smul_sum_of_mul_eq_one {F W ι κ : Type*} [Field F] [AddCommGroup W] [Module F W]
    [Fintype ι] [Fintype κ] [DecidableEq ι] {A : Matrix ι κ F} {B : Matrix κ ι F}
    (h : A * B = 1) (b : ι → W) (i : ι) :
    ∑ c, A i c • ∑ i', B c i' • b i' = b i := by
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, ← Matrix.mul_apply, h, Matrix.one_apply, ite_smul, one_smul,
    zero_smul]
  simp

theorem factor_mem {F : Type*} [Field F] (c α β : F) (b : ℕ) :
    (fun y => c * (α + β * y) ^ b) ∈ polynomialMaps F F b :=
  Submodule.smul_mem _ c (affine_pow_mem α β b)

theorem factor_mem' {F : Type*} [Field F] (c α β : F) (b : ℕ) :
    (fun y => (α + β * y) ^ b * c) ∈ polynomialMaps F F b := by
  have := factor_mem c α β b
  convert this using 1
  funext y
  ring

namespace Construction

open Classical

noncomputable section

variable {p k : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem sum_snd_le (col : Column p k) : ∑ t, (col t).2.val ≤ degreeBound p k := by
  calc ∑ t, (col t).2.val ≤ ∑ _t : Fin (k - 1), (baseOrder p k - 1) :=
        Finset.sum_le_sum fun t _ => by have := (col t).2.isLt; omega
    _ = degreeBound p k := by simp [degreeBound]

omit [Fact p.Prime] in
theorem sum_fst_le (col : Column p k) : ∑ t, (col t).1.val ≤ degreeBound p k := by
  calc ∑ t, (col t).1.val ≤ ∑ _t : Fin (k - 1), (baseOrder p k - 1) :=
        Finset.sum_le_sum fun t _ => by have := (col t).1.isLt; omega
    _ = degreeBound p k := by simp [degreeBound]

theorem leftTransform_mem (i : Fin (fieldOrder p k)) (l : LeftFiber p k i) (col : Column p k) :
    (fun y => leftTransform p k i y l col) ∈
      polynomialMaps (codingField p k) (codingField p k) (degreeBound p k) := by
  refine polynomialMaps_mono (sum_snd_le col) ?_
  choose α β hαβ using fun t : Fin (k - 1) => rightNeighbor_affine (coordinate l.1.1) (t.val + 2)
  have : (fun y => leftTransform p k i y l col) = fun y => ∏ t,
      (coordinate l.1.1 (t.val + 2) ^ baseOrder p k) ^ (col t).1.val *
        (α t + β t * y) ^ (col t).2.val := by
    funext y
    simp only [leftTransform, Matrix.of_apply, edgeMonomial, hαβ]
  rw [this]
  exact prod_mem _ _ _ fun t _ => factor_mem _ _ _ _

theorem rightTransform_mem (j : Fin (fieldOrder p k)) (r : RightFiber p k j) (col : Column p k) :
    (fun ξ => rightTransform p k j ξ r col) ∈
      polynomialMaps (codingField p k) (codingField p k) (degreeBound p k) := by
  refine polynomialMaps_mono (sum_fst_le col) ?_
  choose α β hαβ using fun t : Fin (k - 1) =>
    leftNeighbor_frobenius_affine (frobeniusMap p k) frobeniusMap_frobeniusMap
      (coordinate r.1.1) (t.val + 2)
  have : (fun ξ => rightTransform p k j ξ r col) = fun ξ => ∏ t,
      (α t + β t * ξ) ^ (col t).1.val * coordinate r.1.1 (t.val + 2) ^ (col t).2.val := by
    funext ξ
    simp only [rightTransform, Matrix.of_apply, edgeMonomial, ← frobeniusMap_apply, hαβ]
  rw [this]
  exact prod_mem _ _ _ fun t _ => factor_mem' _ _ _ _

theorem leftInverse_mem (i : Fin (fieldOrder p k)) (col : Column p k) (l : LeftFiber p k i) :
    (fun y => leftInverse p k i y col l) ∈
      polynomialMaps (codingField p k) (codingField p k) (degreeBound p k) := by
  have : (fun y => leftInverse p k i y col l) = fun y => ∑ c,
      inversePairingMatrix (codingField p k) (baseOrder p k) (k - 1) col c •
        leftTransform p k i y l c := by
    funext y
    simp [leftInverse, Matrix.mul_apply]
  rw [this]
  exact sum_fun_mem _ _ fun c _ => Submodule.smul_mem _ _ (leftTransform_mem i l c)

theorem rightInverse_mem (j : Fin (fieldOrder p k)) (col : Column p k) (r : RightFiber p k j) :
    (fun ξ => rightInverse p k j ξ col r) ∈
      polynomialMaps (codingField p k) (codingField p k) (degreeBound p k) := by
  have : (fun ξ => rightInverse p k j ξ col r) = fun ξ => ∑ c,
      (inversePairingMatrix (codingField p k) (baseOrder p k) (k - 1)).submatrix
        (Equiv.piCongrRight fun _ => Equiv.prodComm _ _)
        (Equiv.piCongrRight fun _ => Equiv.prodComm _ _) col c •
        rightTransform p k j ξ r c := by
    funext ξ
    simp [rightInverse, Matrix.mul_apply]
  rw [this]
  exact sum_fun_mem _ _ fun c _ => Submodule.smul_mem _ _ (rightTransform_mem j r c)

theorem leftTransform_eq_rightTransform (hk : 2 ≤ k) (i j : Fin (fieldOrder p k))
    (l : LeftFiber p k i) (col : Column p k) :
    leftTransform p k i (label p k j) l col =
      rightTransform p k j (label p k i) (fiberEquiv hk i j l) col := by
  simp only [leftTransform, rightTransform, Matrix.of_apply, edgeMonomial]
  refine Finset.prod_congr rfl fun t _ => ?_
  have ht : t.val + 2 ≤ k := by omega
  have h1 : coordinate (fiberEquiv hk i j l).1.1 (t.val + 2) =
      rightNeighbor (coordinate l.1.1) (label p k j) (t.val + 2) :=
    coordinate_rightNeighborVertex _ _ ht
  have h2 := congrArg (fun x : LeftFiber p k i => coordinate x.1.1 (t.val + 2))
    ((fiberEquiv hk i j).symm_apply_apply l)
  change coordinate (leftNeighborVertex (fiberEquiv hk i j l).1.1
    (label p k i ^ baseOrder p k)).1 (t.val + 2) = coordinate l.1.1 (t.val + 2) at h2
  rw [coordinate_leftNeighborVertex hk _ _ ht] at h2
  rw [frobeniusMap_apply, h2, h1]

end

end Construction

end B0126.LogRatio
