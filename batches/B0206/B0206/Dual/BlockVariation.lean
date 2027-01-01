module

public import B0206.Dual.Stages
public import B0206.Dual.KFunctional
public import B0206.Dual.ForestDuality
public import Mathlib.Algebra.Order.Field.GeomSum

@[expose] public section

namespace B0206.Dual

open B0206 NormedForest

noncomputable section

variable (T : NormedForest)

def blockVariationSum (r : ℝ) (n : ℕ) (M : Fin n → T.DualFamily) (U : Finset T.Node) : ℝ :=
  ∑ w ∈ tops U, (blockWeight U w : ℝ) *
    (finLpNorm r (fun i => blockSum T U w (M i)) / blockWeight U w) ^ r

def blockVariation (r : ℝ) (n : ℕ) (M : Fin n → T.DualFamily) : ℝ :=
  ⨆ U : Finset T.Node, blockVariationSum T r n M U ^ (1 / r)

variable {T}

theorem blockWeight_pos (U : Finset T.Node) (w : T.Node) : (0 : ℝ) < blockWeight U w :=
  Nat.cast_pos.2 (Nat.lt_of_lt_of_le zero_lt_one (one_le_blockWeight U w))

variable (T)

theorem blockVariationSum_nonneg (r : ℝ) {n : ℕ} (M : Fin n → T.DualFamily)
    (U : Finset T.Node) : 0 ≤ blockVariationSum T r n M U :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _)
    (Real.rpow_nonneg (div_nonneg (finLpNorm_nonneg _ _) (Nat.cast_nonneg _)) _)

theorem blockVariation_nonneg (r : ℝ) {n : ℕ} (M : Fin n → T.DualFamily) :
    0 ≤ blockVariation T r n M :=
  Real.iSup_nonneg fun U => Real.rpow_nonneg (blockVariationSum_nonneg T r M U) _

theorem le_blockVariation (r : ℝ) {n : ℕ} (M : Fin n → T.DualFamily) (U : Finset T.Node) :
    blockVariationSum T r n M U ^ (1 / r) ≤ blockVariation T r n M :=
  le_ciSup (f := fun U => blockVariationSum T r n M U ^ (1 / r)) (Set.finite_range _).bddAbove U

theorem finLpNorm_rpow {E : Type*} [NormedAddCommGroup E] {n : ℕ} {r : ℝ} (hr : 0 < r)
    (y : Fin n → E) : finLpNorm r y ^ r = ∑ i, ‖y i‖ ^ r := by
  unfold finLpNorm
  rw [one_div, Real.rpow_inv_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _)
    hr.ne']

theorem finLpNorm_one {E : Type*} [NormedAddCommGroup E] {r : ℝ} (hr : 0 < r) (x : E) :
    finLpNorm r (fun _ : Fin 1 => x) = ‖x‖ := by
  unfold finLpNorm
  rw [Fin.sum_univ_one, one_div, Real.rpow_rpow_inv (norm_nonneg _) hr.ne']

theorem blockVariationSum_eq_sum {r : ℝ} (hr : 0 < r) {n : ℕ} (M : Fin n → T.DualFamily)
    (U : Finset T.Node) :
    blockVariationSum T r n M U = ∑ i, blockVariationSum T r 1 (fun _ => M i) U := by
  unfold blockVariationSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hd := blockWeight_pos U w
  rw [← Finset.mul_sum]
  congr 1
  rw [Real.div_rpow (finLpNorm_nonneg _ _) hd.le, finLpNorm_rpow hr, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.div_rpow (finLpNorm_nonneg _ _) hd.le, finLpNorm_rpow hr, Fin.sum_univ_one]

theorem blockVariation_le_sum {r : ℝ} (hr : 0 < r) {n : ℕ} (M : Fin n → T.DualFamily) :
    blockVariation T r n M ≤ (∑ i, blockVariation T r 1 (fun _ => M i) ^ r) ^ (1 / r) := by
  refine ciSup_le fun U => ?_
  rw [blockVariationSum_eq_sum T hr]
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => blockVariationSum_nonneg T r _ U)
    (Finset.sum_le_sum fun i _ => ?_) (one_div_nonneg.2 hr.le)
  have h := le_blockVariation T r (fun _ : Fin 1 => M i) U
  have hS := blockVariationSum_nonneg T r (fun _ : Fin 1 => M i) U
  calc blockVariationSum T r 1 (fun _ => M i) U
      = (blockVariationSum T r 1 (fun _ => M i) U ^ (1 / r)) ^ r := by
        rw [one_div, Real.rpow_inv_rpow hS hr.ne']
    _ ≤ blockVariation T r 1 (fun _ => M i) ^ r :=
        Real.rpow_le_rpow (Real.rpow_nonneg hS _) h hr.le

theorem blockVariation_one_le (hT : T.TransferLE 2) {r : ℝ} (hr : 1 < r)
    (hEll : ∀ (κ : Type) [Fintype κ] (Y : κ → Type) [∀ k, NormedAddCommGroup (Y k)]
      [∀ k, NormedSpace ℝ (Y k)] [∀ k, FiniteDimensional ℝ (Y k)] (w : κ → ℕ), (∀ k, 1 ≤ w k) →
      ∀ r : ℝ, 1 < r → ∀ x : ∀ k, Y k,
        (∑ k, (w k : ℝ) * ‖x k‖ ^ r) ^ (1 / r) ≤
          2 ^ (1 / r) * kNorm (fun y : ∀ k, Y k => ∑ k, (w k : ℝ) * ‖y k‖) (fun y => ⨆ k, ‖y k‖)
            r x)
    (hW : ∀ (E : Type) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (A B : E → ℝ),
      IsNormFun A → IsNormFun B → ∀ p : ℝ, 1 < p →
      IsNormFun (kNorm A B p) ∧
      (∀ f, Summable fun j : ℤ =>
        ((2 : ℝ) ^ (-(j : ℝ) * (1 - 1 / p)) * kFun A B ((2 : ℝ) ^ (j : ℝ)) f) ^ p) ∧
      ∀ t f, 0 < t → 0 ≤ kFun A B t f ∧ kFun A B t f ≤ A f ∧ kFun A B t f ≤ t * B f)
    (μ : T.DualFamily) : blockVariation T r 1 (fun _ => μ) ≤ 4 * T.circNorm r μ := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hAB := hW T.DualFamily T.dualA T.dualB (dualA_isNormFun T) (dualB_isNormFun T) r hr
  have hcirc : 0 ≤ T.circNorm r μ := hAB.1.nonneg μ
  refine ciSup_le fun U => ?_
  let L : T.DualFamily →ₗ[ℝ] ∀ k : tops U, StrongDual ℝ (T.X k.1) :=
    { toFun := fun ν k => ((blockWeight U k.1 : ℝ))⁻¹ • blockSum T U k.1 ν
      map_add' := fun ν ν' => by
        funext k
        simp [blockSum_add, smul_add]
      map_smul' := fun c ν => by
        funext k
        simp only [RingHom.id_apply, Pi.smul_apply, blockSum_smul]
        rw [smul_comm] }
  have hLnorm : ∀ ν (k : tops U), ‖L ν k‖ = ‖blockSum T U k.1 ν‖ / blockWeight U k.1 := by
    intro ν k
    show ‖((blockWeight U k.1 : ℝ))⁻¹ • blockSum T U k.1 ν‖ = _
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (blockWeight_pos U k.1).le, inv_mul_eq_div]
  have hEq : blockVariationSum T r 1 (fun _ => μ) U =
      ∑ k : tops U, (blockWeight U k.1 : ℝ) * ‖L μ k‖ ^ r := by
    unfold blockVariationSum
    rw [← Finset.sum_coe_sort (tops U)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hLnorm, finLpNorm_one hr0]
  have hA' : ∀ y : ∀ k : tops U, StrongDual ℝ (T.X k.1),
      0 ≤ ∑ k, (blockWeight U k.1 : ℝ) * ‖y k‖ :=
    fun y => Finset.sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
  have hB' : ∀ y : ∀ k : tops U, StrongDual ℝ (T.X k.1), 0 ≤ ⨆ k, ‖y k‖ :=
    fun y => Real.iSup_nonneg fun k => norm_nonneg _
  have hAL : ∀ ν, ∑ k, (blockWeight U k.1 : ℝ) * ‖L ν k‖ ≤ 2 * T.dualA ν := by
    intro ν
    calc ∑ k, (blockWeight U k.1 : ℝ) * ‖L ν k‖ = ∑ k : tops U, ‖blockSum T U k.1 ν‖ := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hLnorm, mul_div_cancel₀ _ (blockWeight_pos U k.1).ne']
      _ = ∑ w ∈ tops U, ‖blockSum T U w ν‖ :=
          Finset.sum_coe_sort (tops U) fun w => ‖blockSum T U w ν‖
      _ ≤ 2 * T.dualA ν := sum_norm_blockSum_le_dualA T hT U ν
  have hBL : ∀ ν, ⨆ k, ‖L ν k‖ ≤ 2 * T.dualB ν := by
    intro ν
    refine Real.iSup_le (fun k => ?_) (mul_nonneg zero_le_two (dualB_nonneg T ν))
    rw [hLnorm, div_le_iff₀ (blockWeight_pos U k.1)]
    have := norm_blockSum_le_dualB T hT U (mem_tops.1 k.2) ν
    linarith
  have hK : kNorm (fun y : ∀ k : tops U, StrongDual ℝ (T.X k.1) =>
      ∑ k, (blockWeight U k.1 : ℝ) * ‖y k‖) (fun y => ⨆ k, ‖y k‖) r (L μ) ≤
      2 * T.circNorm r μ :=
    kNorm_le_of_kFun_le hr0 zero_le_two μ (L μ)
      (fun j => (hAB.2.2 _ μ (Real.rpow_pos_of_pos two_pos _)).1)
      (fun j => kFun_nonneg hA' hB' (Real.rpow_pos_of_pos two_pos _).le _)
      (fun j => kFun_map_le hA' hB' L
        two_pos hAL hBL (Real.rpow_pos_of_pos two_pos _).le μ)
      (hAB.2.1 μ)
  have hE := hEll (tops U) (fun k => StrongDual ℝ (T.X k.1)) (fun k => blockWeight U k.1)
    (fun k => one_le_blockWeight U k.1) r hr (L μ)
  have h2 : (2 : ℝ) ^ (1 / r) ≤ 2 := by
    calc (2 : ℝ) ^ (1 / r) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two
            ((div_le_one hr0).2 hr.le)
      _ = 2 := Real.rpow_one 2
  rw [hEq]
  calc (∑ k : tops U, (blockWeight U k.1 : ℝ) * ‖L μ k‖ ^ r) ^ (1 / r)
      ≤ 2 ^ (1 / r) * kNorm (fun y : ∀ k : tops U, StrongDual ℝ (T.X k.1) =>
          ∑ k, (blockWeight U k.1 : ℝ) * ‖y k‖) (fun y => ⨆ k, ‖y k‖) r (L μ) := hE
    _ ≤ 2 * (2 * T.circNorm r μ) :=
        mul_le_mul h2 hK (kNorm_nonneg hA' hB' r (L μ)) zero_le_two
    _ = 4 * T.circNorm r μ := by ring

end

end B0206.Dual
