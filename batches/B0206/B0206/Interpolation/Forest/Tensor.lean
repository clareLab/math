module

public import B0206.Interpolation.Forest.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp

@[expose] public section

noncomputable section

namespace B0206.Interpolation

open Finset

section NormComposition

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] {N : F → ℝ}

theorem isNormFun_comp (hN : IsNormFun N) (L : E → F) (hadd : ∀ x y, L (x + y) = L x + L y)
    (hsmul : ∀ (c : ℝ) x, L (c • x) = c • L x) (hinj : ∀ x, L x = 0 → x = 0) :
    IsNormFun fun x => N (L x) where
  nonneg x := hN.nonneg _
  add_le x y := by rw [hadd]; exact hN.add_le _ _
  smul c x := by rw [hsmul]; exact hN.smul _ _
  eq_zero x h := hinj x (hN.eq_zero _ h)

end NormComposition

section PiLpNorm

variable {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z]
  [NormedSpace ℝ Z]

theorem one_le_ofReal {r : ℝ} (hr : 1 ≤ r) : 1 ≤ ENNReal.ofReal r := by
  simpa using ENNReal.ofReal_le_ofReal hr

omit [NormedSpace ℝ Y] in
theorem norm_piLp_eq {r : ℝ} (hr : 1 ≤ r) [Fact (1 ≤ ENNReal.ofReal r)] {n : ℕ}
    (x : PiLp (ENNReal.ofReal r) fun _ : Fin n => Y) :
    ‖x‖ = (∑ i, ‖WithLp.ofLp x i‖ ^ r) ^ (1 / r) := by
  have h := PiLp.norm_eq_sum (p := ENNReal.ofReal r) (by
    rw [ENNReal.toReal_ofReal (by linarith)]
    linarith) x
  rw [ENNReal.toReal_ofReal (by linarith)] at h
  exact h

theorem finiteDimensional_piLp (q : ENNReal) (n : ℕ) [FiniteDimensional ℝ Y] :
    FiniteDimensional ℝ (PiLp q fun _ : Fin n => Y) :=
  LinearEquiv.finiteDimensional (WithLp.linearEquiv q ℝ (Fin n → Y)).symm

def tensorMap (q : ENNReal) [Fact (1 ≤ q)] (n : ℕ) [FiniteDimensional ℝ Y] (P : Y →L[ℝ] Z) :
    (PiLp q fun _ : Fin n => Y) →L[ℝ] (PiLp q fun _ : Fin n => Z) :=
  haveI := finiteDimensional_piLp (Y := Y) q n
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp q fun i => P (WithLp.ofLp x i)
      map_add' := fun x y => by
        ext i
        simp
      map_smul' := fun c x => by
        ext i
        simp }

theorem tensorMap_apply (q : ENNReal) [Fact (1 ≤ q)] (n : ℕ) [FiniteDimensional ℝ Y]
    (P : Y →L[ℝ] Z) (x : PiLp q fun _ : Fin n => Y) :
    tensorMap q n P x = WithLp.toLp q fun i => P (WithLp.ofLp x i) := rfl

theorem norm_toLp_map_le {r : ℝ} (hr : 1 ≤ r) [Fact (1 ≤ ENNReal.ofReal r)] {n : ℕ}
    (P : Y →L[ℝ] Z) (x : PiLp (ENNReal.ofReal r) fun _ : Fin n => Y) :
    ‖(WithLp.toLp (ENNReal.ofReal r) fun i => P (WithLp.ofLp x i) :
      PiLp (ENNReal.ofReal r) fun _ : Fin n => Z)‖ ≤ ‖P‖ * ‖x‖ := by
  have hr0 : 0 < r := by linarith
  rw [norm_piLp_eq hr, norm_piLp_eq hr]
  calc (∑ i, ‖WithLp.ofLp (WithLp.toLp (ENNReal.ofReal r) fun i => P (WithLp.ofLp x i) :
        PiLp (ENNReal.ofReal r) fun _ : Fin n => Z) i‖ ^ r) ^ (1 / r)
      ≤ (∑ i, (‖P‖ * ‖WithLp.ofLp x i‖) ^ r) ^ (1 / r) := by
        refine Real.rpow_le_rpow (sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _)
          (sum_le_sum fun i _ => Real.rpow_le_rpow (norm_nonneg _) (P.le_opNorm _) hr0.le)
          (by positivity)
    _ = ‖P‖ * (∑ i, ‖WithLp.ofLp x i‖ ^ r) ^ (1 / r) := by
        simp_rw [Real.mul_rpow (norm_nonneg P) (norm_nonneg _)]
        rw [← mul_sum, Real.mul_rpow (Real.rpow_nonneg (norm_nonneg P) _)
          (sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _), ← Real.rpow_mul
          (norm_nonneg P), mul_one_div_cancel hr0.ne', Real.rpow_one]

end PiLpNorm

section TensorForest

variable (T : NormedForest) (r : ℝ) [Fact (1 ≤ ENNReal.ofReal r)] (n : ℕ)

abbrev tensorForest : NormedForest where
  toForestShape := T.toForestShape
  X v := PiLp (ENNReal.ofReal r) fun _ : Fin n => T.X v
  findim _ := finiteDimensional_piLp _ n
  edge v u h := tensorMap (ENNReal.ofReal r) n (T.edge v u h)

def tensorFamily (F : Fin n → T.Family) : (tensorForest T r n).Family :=
  fun v => WithLp.toLp (ENNReal.ofReal r) fun i => F i v

theorem tensorForest_toForestShape : (tensorForest T r n).toForestShape = T.toForestShape := rfl

theorem tensor_transfer (v u : T.Node) (x : (tensorForest T r n).X u) :
    (tensorForest T r n).transfer v u x =
      (WithLp.toLp (ENNReal.ofReal r) fun i => T.transfer v u (WithLp.ofLp x i) :
        (tensorForest T r n).X v) := by
  induction hk : T.rank v using Nat.strong_induction_on generalizing v with
  | _ k ih =>
    by_cases huv : u = v
    · subst huv
      rw [transfer_self, transfer_self]
      rfl
    · rcases hp : T.parent v with _ | w
      · rw [transfer_of_root (tensorForest T r n) huv hp, transfer_of_root T huv hp]
        rfl
      · rw [transfer_of_parent (tensorForest T r n) huv hp, transfer_of_parent T huv hp,
          ContinuousLinearMap.comp_apply, ih (T.rank w) (hk ▸ T.rank_lt v w hp) w rfl]
        rfl

theorem tensor_transferLE {c : ℝ} (hr : 1 ≤ r) (hT : T.TransferLE c) :
    (tensorForest T r n).TransferLE c := by
  intro v u
  refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hT v u)) fun x => ?_
  rw [tensor_transfer]
  exact (norm_toLp_map_le hr _ x).trans (mul_le_mul_of_nonneg_right (hT v u) (norm_nonneg _))

theorem tensor_increment (F : Fin n → T.Family) (v : T.Node) :
    (tensorForest T r n).increment (tensorFamily T r n F) v =
      (WithLp.toLp (ENNReal.ofReal r) fun i => T.increment (F i) v :
        (tensorForest T r n).X v) := by
  rcases hp : T.parent v with _ | u
  · rw [increment_of_root (tensorForest T r n) hp]
    simp only [increment_of_root T hp]
    rfl
  · rw [increment_of_parent (tensorForest T r n) hp]
    simp only [increment_of_parent T hp]
    rfl

theorem tensor_segDiff (a v : T.Node) (F : Fin n → T.Family) :
    segDiff (tensorForest T r n) a v (tensorFamily T r n F) =
      (WithLp.toLp (ENNReal.ofReal r) fun i => segDiff T a v (F i) :
        (tensorForest T r n).X v) := by
  rcases hp : T.parent a with _ | b
  · rw [segDiff_of_root (tensorForest T r n) hp]
    simp only [segDiff_of_root T hp]
    rfl
  · rw [segDiff_of_parent (tensorForest T r n) hp, tensor_transfer]
    simp only [segDiff_of_parent T hp]
    rfl

theorem tensorFamily_add (F G : Fin n → T.Family) :
    tensorFamily T r n (F + G) = tensorFamily T r n F + tensorFamily T r n G := rfl

theorem tensorFamily_smul (c : ℝ) (F : Fin n → T.Family) :
    tensorFamily T r n (c • F) = c • tensorFamily T r n F := rfl

theorem tensorFamily_eq_zero (F : Fin n → T.Family) (h : tensorFamily T r n F = 0) : F = 0 := by
  funext i v
  have := congrArg (fun y : (tensorForest T r n).Family => WithLp.ofLp (y v) i) h
  exact this

theorem tensorA_eq (hr : 1 ≤ r) (F : Fin n → T.Family) :
    T.tensorA r n F = (tensorForest T r n).normA (tensorFamily T r n F) := by
  unfold NormedForest.tensorA NormedForest.normA
  refine sum_congr rfl fun v _ => ?_
  rw [tensor_increment, norm_piLp_eq hr]

theorem tensorB_eq (hr : 1 ≤ r) (F : Fin n → T.Family) :
    T.tensorB r n F = (tensorForest T r n).normB (tensorFamily T r n F) := by
  unfold NormedForest.tensorB NormedForest.normB
  congr 1
  funext v
  rw [norm_piLp_eq hr]
  rfl

end TensorForest

theorem forest_couple_norms (T : NormedForest) :
    IsNormFun T.normA ∧ IsNormFun T.normB ∧
      ∀ r : ℝ, 1 ≤ r → ∀ n : ℕ, IsNormFun (T.tensorA r n) ∧ IsNormFun (T.tensorB r n) := by
  refine ⟨isNormFun_normA T, isNormFun_normB T, fun r hr n => ?_⟩
  have : Fact (1 ≤ ENNReal.ofReal r) := ⟨one_le_ofReal hr⟩
  have hA : T.tensorA r n = fun F => (tensorForest T r n).normA (tensorFamily T r n F) :=
    funext (tensorA_eq T r n hr)
  have hB : T.tensorB r n = fun F => (tensorForest T r n).normB (tensorFamily T r n F) :=
    funext (tensorB_eq T r n hr)
  rw [hA, hB]
  exact ⟨isNormFun_comp (isNormFun_normA _) _ (tensorFamily_add T r n)
      (tensorFamily_smul T r n) (tensorFamily_eq_zero T r n),
    isNormFun_comp (isNormFun_normB _) _ (tensorFamily_add T r n)
      (tensorFamily_smul T r n) (tensorFamily_eq_zero T r n)⟩

end B0206.Interpolation
