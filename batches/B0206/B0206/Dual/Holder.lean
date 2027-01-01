module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Order.ConditionallyCompleteLattice.Finset

@[expose] public section

namespace B0206.Dual

noncomputable section

theorem exists_holder_attain {ι : Type*} [Fintype ι] {p q : ℝ} (hpq : p.HolderConjugate q)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∃ b : ι → ℝ, (∀ i, 0 ≤ b i) ∧ ∑ i, b i ^ p ≤ 1 ∧
      ∑ i, a i * b i = (∑ i, a i ^ q) ^ (1 / q) := by
  have hq : 0 < q := hpq.symm.pos
  have hp : 0 < p := hpq.pos
  have hS : 0 ≤ ∑ i, a i ^ q := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (ha i) q
  set C := (∑ i, a i ^ q) ^ (1 / q) with hCdef
  have hC0 : 0 ≤ C := Real.rpow_nonneg hS _
  rcases hC0.eq_or_lt with hC | hC
  · refine ⟨0, fun _ => le_rfl, ?_, ?_⟩
    · simp [Real.zero_rpow hp.ne']
    · simp [← hC]
  · have hC' : C ≠ 0 := hC.ne'
    have hCq : C ^ q = ∑ i, a i ^ q := by
      rw [hCdef, one_div, Real.rpow_inv_rpow hS hq.ne']
    have hexp : (q - 1) * p = q := hpq.symm.sub_one_mul_conj
    have hx : ∀ i, 0 ≤ a i / C := fun i => div_nonneg (ha i) hC.le
    have hsum : ∑ i, (a i / C) ^ q = 1 := by
      rw [Finset.sum_congr rfl fun i _ => Real.div_rpow (ha i) hC.le q, ← Finset.sum_div, ← hCq,
        div_self (Real.rpow_pos_of_pos hC q).ne']
    refine ⟨fun i => (a i / C) ^ (q - 1), fun i => Real.rpow_nonneg (hx i) _, ?_, ?_⟩
    · refine le_of_eq (Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hsum)
      rw [← Real.rpow_mul (hx i), hexp]
    · have h2 : ∀ i, a i * (a i / C) ^ (q - 1) = C * (a i / C) ^ q := by
        intro i
        have h3 : (a i / C) ^ q = (a i / C) * (a i / C) ^ (q - 1) := by
          rw [← Real.rpow_one_add' (hx i) (by linarith)]
          congr 1
          ring
        rw [h3]
        field_simp
      rw [Finset.sum_congr rfl fun i _ => h2 i, ← Finset.mul_sum, hsum, mul_one]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem exists_apply_eq_norm [FiniteDimensional ℝ X] (φ : StrongDual ℝ X) :
    ∃ x : X, ‖x‖ ≤ 1 ∧ φ x = ‖φ‖ := by
  obtain ⟨x, hx, hmax⟩ := (isCompact_closedBall (0 : X) 1).exists_isMaxOn
    (Metric.nonempty_closedBall.2 zero_le_one) φ.continuous.continuousOn
  have hx1 : ‖x‖ ≤ 1 := by simpa using hx
  have hle : ∀ y ∈ Metric.closedBall (0 : X) 1, φ y ≤ φ x := fun y hy => hmax hy
  have h0 : 0 ≤ φ x := by simpa using hle 0 (by simp)
  refine ⟨x, hx1, le_antisymm ?_ ?_⟩
  · calc φ x ≤ ‖φ x‖ := Real.le_norm_self _
      _ ≤ ‖φ‖ * ‖x‖ := φ.le_opNorm x
      _ ≤ ‖φ‖ * 1 := mul_le_mul_of_nonneg_left hx1 (norm_nonneg _)
      _ = ‖φ‖ := mul_one _
  · refine φ.opNorm_le_bound h0 fun y => ?_
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · have hyn : 0 < ‖y‖ := norm_pos_iff.2 hy
      set z := ‖y‖⁻¹ • y with hz
      have hzn : ‖z‖ = 1 := by
        rw [hz, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hyn.ne']
      have h1 := hle z (by simp [hzn])
      have h2 := hle (-z) (by simp [hzn])
      have hφy : φ y = ‖y‖ * φ z := by
        rw [hz, map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hyn.ne', one_mul]
      rw [map_neg] at h2
      rw [Real.norm_eq_abs, abs_le, hφy]
      constructor
      · nlinarith [mul_le_mul_of_nonneg_left h2 hyn.le]
      · nlinarith [mul_le_mul_of_nonneg_left h1 hyn.le]

variable {n : ℕ} {p q : ℝ}

theorem sum_apply_le_holder (hpq : p.HolderConjugate q) (φ : Fin n → StrongDual ℝ X)
    (z : Fin n → X) :
    ∑ i, φ i (z i) ≤ (∑ i, ‖φ i‖ ^ q) ^ (1 / q) * (∑ i, ‖z i‖ ^ p) ^ (1 / p) :=
  calc ∑ i, φ i (z i) ≤ ∑ i, ‖φ i‖ * ‖z i‖ :=
        Finset.sum_le_sum fun i _ => (Real.le_norm_self _).trans ((φ i).le_opNorm (z i))
    _ ≤ _ := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq.symm
        (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)

theorem sum_apply_le_holder' (hpq : p.HolderConjugate q) (ψ : Fin n → StrongDual ℝ X)
    (x : Fin n → X) :
    ∑ i, ψ i (x i) ≤ (∑ i, ‖x i‖ ^ q) ^ (1 / q) * (∑ i, ‖ψ i‖ ^ p) ^ (1 / p) := by
  rw [mul_comm]
  calc ∑ i, ψ i (x i) ≤ ∑ i, ‖ψ i‖ * ‖x i‖ :=
        Finset.sum_le_sum fun i _ => (Real.le_norm_self _).trans ((ψ i).le_opNorm (x i))
    _ ≤ _ := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq
        (fun i _ => norm_nonneg _) (fun i _ => norm_nonneg _)

theorem exists_sum_apply_eq_holder [FiniteDimensional ℝ X] (hpq : p.HolderConjugate q)
    (φ : Fin n → StrongDual ℝ X) :
    ∃ z : Fin n → X, (∑ i, ‖z i‖ ^ p) ^ (1 / p) ≤ 1 ∧
      ∑ i, φ i (z i) = (∑ i, ‖φ i‖ ^ q) ^ (1 / q) := by
  obtain ⟨b, hb0, hb1, hb⟩ := exists_holder_attain hpq (fun i => ‖φ i‖) fun i => norm_nonneg _
  choose x hx1 hx using fun i => exists_apply_eq_norm (φ i)
  refine ⟨fun i => b i • x i, ?_, ?_⟩
  · refine Real.rpow_le_one (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _) ?_
      (one_div_nonneg.2 hpq.pos.le)
    calc ∑ i, ‖b i • x i‖ ^ p ≤ ∑ i, b i ^ p := Finset.sum_le_sum fun i _ => by
          rw [norm_smul, Real.norm_of_nonneg (hb0 i)]
          exact Real.rpow_le_rpow (mul_nonneg (hb0 i) (norm_nonneg _))
            (mul_le_of_le_one_right (hb0 i) (hx1 i)) hpq.pos.le
      _ ≤ 1 := hb1
  · rw [← hb]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hx i, smul_eq_mul, mul_comm]

theorem exists_sum_apply_eq_holder' (hpq : p.HolderConjugate q) (x : Fin n → X) :
    ∃ ψ : Fin n → StrongDual ℝ X, (∑ i, ‖ψ i‖ ^ p) ^ (1 / p) ≤ 1 ∧
      ∑ i, ψ i (x i) = (∑ i, ‖x i‖ ^ q) ^ (1 / q) := by
  obtain ⟨b, hb0, hb1, hb⟩ := exists_holder_attain hpq (fun i => ‖x i‖) fun i => norm_nonneg _
  choose g hg1 hg using fun i => exists_dual_vector'' ℝ (x i)
  refine ⟨fun i => b i • g i, ?_, ?_⟩
  · refine Real.rpow_le_one (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _) ?_
      (one_div_nonneg.2 hpq.pos.le)
    calc ∑ i, ‖b i • g i‖ ^ p ≤ ∑ i, b i ^ p := Finset.sum_le_sum fun i _ => by
          rw [norm_smul, Real.norm_of_nonneg (hb0 i)]
          exact Real.rpow_le_rpow (mul_nonneg (hb0 i) (norm_nonneg _))
            (mul_le_of_le_one_right (hb0 i) (hg1 i)) hpq.pos.le
      _ ≤ 1 := hb1
  · rw [← hb]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_apply, hg i, smul_eq_mul, mul_comm]
    rfl

theorem lp_nonneg {E : Type*} [NormedAddCommGroup E] (r : ℝ) (x : Fin n → E) :
    0 ≤ (∑ i, ‖x i‖ ^ r) ^ (1 / r) :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) _

theorem lp_add_le {E : Type*} [NormedAddCommGroup E] {r : ℝ} (hr : 1 ≤ r) (x y : Fin n → E) :
    (∑ i, ‖x i + y i‖ ^ r) ^ (1 / r) ≤
      (∑ i, ‖x i‖ ^ r) ^ (1 / r) + (∑ i, ‖y i‖ ^ r) ^ (1 / r) := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  calc (∑ i, ‖x i + y i‖ ^ r) ^ (1 / r) ≤ (∑ i, (‖x i‖ + ‖y i‖) ^ r) ^ (1 / r) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _)
          (Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hr0)
          (one_div_nonneg.2 hr0)
    _ ≤ _ := Real.Lp_add_le_of_nonneg Finset.univ hr (fun i _ => norm_nonneg _)
        (fun i _ => norm_nonneg _)

theorem lp_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℝ} (hr : 0 < r) (c : ℝ)
    (x : Fin n → E) :
    (∑ i, ‖c • x i‖ ^ r) ^ (1 / r) = |c| * (∑ i, ‖x i‖ ^ r) ^ (1 / r) := by
  have hS : 0 ≤ ∑ i, ‖x i‖ ^ r := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _
  simp_rw [norm_smul, Real.norm_eq_abs, Real.mul_rpow (abs_nonneg c) (norm_nonneg _)]
  rw [← Finset.mul_sum, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) _) hS, one_div,
    Real.rpow_rpow_inv (abs_nonneg c) hr.ne']

theorem lp_eq_zero {E : Type*} [NormedAddCommGroup E] {r : ℝ} (hr : 0 < r) {x : Fin n → E}
    (h : (∑ i, ‖x i‖ ^ r) ^ (1 / r) = 0) : x = 0 := by
  have hS : 0 ≤ ∑ i, ‖x i‖ ^ r := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _
  rw [Real.rpow_eq_zero hS (one_div_pos.2 hr).ne'] at h
  funext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    Real.rpow_nonneg (norm_nonneg (x i)) r).1 h i (Finset.mem_univ i)
  rw [Real.rpow_eq_zero (norm_nonneg _) hr.ne'] at hi
  exact norm_eq_zero.1 hi

theorem lp_zero {E : Type*} [NormedAddCommGroup E] {r : ℝ} (hr : 0 < r) :
    (∑ i : Fin n, ‖(0 : Fin n → E) i‖ ^ r) ^ (1 / r) = 0 := by
  simp [Real.zero_rpow hr.ne', Real.zero_rpow (inv_pos.2 hr).ne']

theorem norm_le_lp {E : Type*} [NormedAddCommGroup E] {r : ℝ} (hr : 0 < r) (x : Fin n → E)
    (i : Fin n) : ‖x i‖ ≤ (∑ j, ‖x j‖ ^ r) ^ (1 / r) := by
  calc ‖x i‖ = (‖x i‖ ^ r) ^ (1 / r) := by rw [one_div, Real.rpow_rpow_inv (norm_nonneg _) hr.ne']
    _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _)
        (Finset.single_le_sum (f := fun j => ‖x j‖ ^ r)
          (fun j _ => Real.rpow_nonneg (norm_nonneg _) _) (Finset.mem_univ i))
        (one_div_nonneg.2 hr.le)

theorem sSup_image_eq_sum {E ι : Type*} [Fintype ι] {Y : ι → Type*} (y : E → ∀ v, Y v)
    (hy : Function.Surjective y) (b m : ∀ v, Y v → ℝ) (c : ι → ℝ)
    (hb : ∀ v z, b v z ≤ c v * m v z) (hc : ∀ v, 0 ≤ c v)
    (hatt : ∀ v, ∃ z, m v z ≤ 1 ∧ b v z = c v) (g N : E → ℝ)
    (hg : ∀ f, g f = ∑ v, b v (y f v)) (hN : ∀ f, N f = ⨆ v, m v (y f v)) :
    sSup (g '' {f | N f ≤ 1}) = ∑ v, c v := by
  choose z hz1 hz using hatt
  obtain ⟨f0, hf0⟩ := hy z
  refine IsGreatest.csSup_eq ⟨⟨f0, ?_, ?_⟩, ?_⟩
  · show N f0 ≤ 1
    rw [hN, hf0]
    rcases isEmpty_or_nonempty ι with hι | hι
    · rw [Real.iSup_of_isEmpty]
      exact zero_le_one
    · exact ciSup_le hz1
  · rw [hg, hf0]
    exact Finset.sum_congr rfl fun v _ => hz v
  · rintro _ ⟨f, hf, rfl⟩
    have hf' : ⨆ v, m v (y f v) ≤ 1 := by
      rw [← hN]
      exact hf
    rw [hg]
    refine Finset.sum_le_sum fun v _ => ?_
    have h1 : m v (y f v) ≤ 1 := (le_ciSup ((Set.finite_range _).bddAbove) v).trans hf'
    calc b v (y f v) ≤ c v * m v (y f v) := hb v _
      _ ≤ c v * 1 := mul_le_mul_of_nonneg_left h1 (hc v)
      _ = c v := mul_one _

theorem sSup_image_eq_iSup {E ι : Type*} [Fintype ι] {Y : ι → Type*} [∀ v, Zero (Y v)]
    (y : E → ∀ v, Y v) (hy : Function.Surjective y) (b m : ∀ v, Y v → ℝ) (c : ι → ℝ)
    (hb : ∀ v z, b v z ≤ c v * m v z) (hc : ∀ v, 0 ≤ c v)
    (hatt : ∀ v, ∃ z, m v z ≤ 1 ∧ b v z = c v) (hb0 : ∀ v, b v 0 = 0) (hm0 : ∀ v, m v 0 = 0)
    (hm : ∀ v z, 0 ≤ m v z) (g N : E → ℝ)
    (hg : ∀ f, g f = ∑ v, b v (y f v)) (hN : ∀ f, N f = ∑ v, m v (y f v)) :
    sSup (g '' {f | N f ≤ 1}) = ⨆ v, c v := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · obtain ⟨f0, -⟩ := hy fun v => isEmptyElim v
    rw [Real.iSup_of_isEmpty]
    have : g '' {f | N f ≤ 1} = {0} := by
      ext a
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨f, -, rfl⟩
        rw [hg]
        simp
      · rintro rfl
        exact ⟨f0, by simp [hN], by simp [hg]⟩
    rw [this, csSup_singleton]
  · obtain ⟨v0, hv0⟩ := exists_eq_ciSup_of_finite (f := c)
    obtain ⟨z0, hz1, hz⟩ := hatt v0
    obtain ⟨f0, hf0⟩ := hy (Function.update 0 v0 z0)
    refine IsGreatest.csSup_eq ⟨⟨f0, ?_, ?_⟩, ?_⟩
    · show N f0 ≤ 1
      rw [hN, hf0, Finset.sum_eq_single v0 (fun v _ hv => by
        rw [Function.update_of_ne hv, Pi.zero_apply, hm0]) (by simp), Function.update_self]
      exact hz1
    · rw [hg, hf0, Finset.sum_eq_single v0 (fun v _ hv => by
        rw [Function.update_of_ne hv, Pi.zero_apply, hb0]) (by simp), Function.update_self, hz,
        hv0]
    · rintro _ ⟨f, hf, rfl⟩
      have hS : 0 ≤ ⨆ v, c v := hv0 ▸ hc v0
      have hf' : ∑ v, m v (y f v) ≤ 1 := by
        rw [← hN]
        exact hf
      rw [hg]
      calc ∑ v, b v (y f v) ≤ ∑ v, (⨆ v, c v) * m v (y f v) :=
            Finset.sum_le_sum fun v _ => (hb v _).trans (mul_le_mul_of_nonneg_right
              (le_ciSup ((Set.finite_range _).bddAbove) v) (hm v _))
        _ = (⨆ v, c v) * ∑ v, m v (y f v) := (Finset.mul_sum _ _ _).symm
        _ ≤ (⨆ v, c v) * 1 := mul_le_mul_of_nonneg_left hf' hS
        _ = ⨆ v, c v := mul_one _

end

end B0206.Dual
