module

public import B0206.Mixed.Abstract
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

namespace B0206.Mixed

open Finset

def NormFunSpace {E : Type*} (_N : E → ℝ) : Type _ := E

section NormFunSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {N : E → ℝ}

instance : AddCommGroup (NormFunSpace N) := ‹AddCommGroup E›

instance : Module ℝ (NormFunSpace N) := ‹Module ℝ E›

instance [FiniteDimensional ℝ E] : FiniteDimensional ℝ (NormFunSpace N) :=
  ‹FiniteDimensional ℝ E›

noncomputable abbrev normFunNormedAddCommGroup (hN : IsNormFun N) :
    NormedAddCommGroup (NormFunSpace N) :=
  AddGroupNorm.toNormedAddCommGroup
    ⟨⟨N, normFun_zero hN, hN.add_le, normFun_neg hN⟩, fun x hx => hN.eq_zero x hx⟩

theorem exists_bound_of_normFun [FiniteDimensional ℝ E] (hN : IsNormFun N) (ℓ : E →ₗ[ℝ] ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ x, |ℓ x| ≤ C * N x := by
  let := normFunNormedAddCommGroup hN
  let : NormedSpace ℝ (NormFunSpace N) :=
    { (inferInstance : Module ℝ (NormFunSpace N)) with
      norm_smul_le := fun c x => by rw [Real.norm_eq_abs]; exact (hN.smul c x).le }
  let ℓ' : NormFunSpace N →ₗ[ℝ] ℝ := ℓ
  refine ⟨‖LinearMap.toContinuousLinearMap ℓ'‖, norm_nonneg _, fun x => ?_⟩
  have h := (LinearMap.toContinuousLinearMap ℓ').le_opNorm (show NormFunSpace N from x)
  rw [LinearMap.coe_toContinuousLinearMap', Real.norm_eq_abs] at h
  exact h

theorem exists_dual_vector_of_normFun [FiniteDimensional ℝ E] (hN : IsNormFun N) (x : E) :
    ∃ μ : Module.Dual ℝ E, (∀ f, μ f ≤ N f) ∧ μ x = N x := by
  let := normFunNormedAddCommGroup hN
  let : NormedSpace ℝ (NormFunSpace N) :=
    { (inferInstance : Module ℝ (NormFunSpace N)) with
      norm_smul_le := fun c x => by rw [Real.norm_eq_abs]; exact (hN.smul c x).le }
  obtain ⟨g, hg, hgx⟩ := exists_dual_vector'' ℝ (show NormFunSpace N from x)
  refine ⟨g.toLinearMap, fun f => ?_, hgx⟩
  have h1 := g.le_opNorm (show NormFunSpace N from f)
  have h2 : g f ≤ ‖g f‖ := Real.le_norm_self _
  have h3 : ‖g‖ * ‖(show NormFunSpace N from f)‖ ≤ 1 * N f :=
    mul_le_mul_of_nonneg_right hg (hN.nonneg f)
  change g f ≤ N f
  linarith

end NormFunSpace

section DualNorm

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {N : E → ℝ}

theorem dualOf_bddAbove [FiniteDimensional ℝ E] (hN : IsNormFun N) (μ : Module.Dual ℝ E) :
    BddAbove ((fun f => μ f) '' {f | N f ≤ 1}) := by
  obtain ⟨C, hC, hb⟩ := exists_bound_of_normFun hN μ
  refine ⟨C, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  calc μ f ≤ |μ f| := le_abs_self _
    _ ≤ C * N f := hb f
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left hf hC
    _ = C := mul_one C

theorem le_dualOf_mul [FiniteDimensional ℝ E] (hN : IsNormFun N) (μ : Module.Dual ℝ E) (x : E) :
    μ x ≤ dualOf N μ * N x := by
  by_cases hx : N x = 0
  · obtain rfl := hN.eq_zero x hx
    rw [map_zero, normFun_zero hN, mul_zero]
  · have hpos : 0 < N x := lt_of_le_of_ne (hN.nonneg x) (Ne.symm hx)
    have hmem : (N x)⁻¹ • x ∈ {f | N f ≤ 1} := by
      show N ((N x)⁻¹ • x) ≤ 1
      rw [hN.smul, abs_of_pos (inv_pos.2 hpos), inv_mul_cancel₀ hx]
    have h := le_csSup (dualOf_bddAbove hN μ) ⟨_, hmem, rfl⟩
    simp only [map_smul, smul_eq_mul] at h
    have h' := mul_le_mul_of_nonneg_left h hpos.le
    rw [← mul_assoc, mul_inv_cancel₀ hx, one_mul] at h'
    unfold dualOf
    linarith

theorem dualOf_le_of {μ : Module.Dual ℝ E} {C : ℝ} (hN : IsNormFun N) (hC : 0 ≤ C)
    (h : ∀ f, μ f ≤ C * N f) : dualOf N μ ≤ C := by
  refine csSup_le ⟨μ 0, 0, by simp [normFun_zero hN], rfl⟩ ?_
  rintro _ ⟨f, hf, rfl⟩
  exact (h f).trans ((mul_le_mul_of_nonneg_left hf hC).trans_eq (mul_one C))

theorem dualOf_nonneg [FiniteDimensional ℝ E] (hN : IsNormFun N) (μ : Module.Dual ℝ E) :
    0 ≤ dualOf N μ :=
  le_csSup_of_le (dualOf_bddAbove hN μ) ⟨0, by simp [normFun_zero hN], rfl⟩ (by simp)

theorem abs_le_dualOf_mul [FiniteDimensional ℝ E] (hN : IsNormFun N) (μ : Module.Dual ℝ E)
    (x : E) : |μ x| ≤ dualOf N μ * N x := by
  rw [abs_le]
  refine ⟨?_, le_dualOf_mul hN μ x⟩
  have h := le_dualOf_mul hN μ (-x)
  rw [map_neg, normFun_neg hN] at h
  linarith

theorem isNormFun_dualOf [FiniteDimensional ℝ E] (hN : IsNormFun N) :
    IsNormFun (dualOf N : Module.Dual ℝ E → ℝ) where
  nonneg μ := dualOf_nonneg hN μ
  add_le μ ν := dualOf_le_of hN (add_nonneg (dualOf_nonneg hN μ) (dualOf_nonneg hN ν))
    fun f => by
      rw [LinearMap.add_apply, add_mul]
      exact add_le_add (le_dualOf_mul hN μ f) (le_dualOf_mul hN ν f)
  smul c μ := by
    have key : ∀ (c : ℝ) (μ : Module.Dual ℝ E), dualOf N (c • μ) ≤ |c| * dualOf N μ :=
      fun c μ => dualOf_le_of hN (mul_nonneg (abs_nonneg c) (dualOf_nonneg hN μ)) fun f => by
        rw [LinearMap.smul_apply, smul_eq_mul, mul_assoc]
        calc c * μ f ≤ |c * μ f| := le_abs_self _
          _ = |c| * |μ f| := abs_mul _ _
          _ ≤ |c| * (dualOf N μ * N f) :=
              mul_le_mul_of_nonneg_left (abs_le_dualOf_mul hN μ f) (abs_nonneg c)
    refine le_antisymm (key c μ) ?_
    by_cases hc : c = 0
    · subst hc
      simp only [abs_zero, zero_mul]
      exact dualOf_nonneg hN _
    · have h := key c⁻¹ (c • μ)
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul, abs_inv] at h
      have hpos : 0 < |c| := abs_pos.2 hc
      calc |c| * dualOf N μ ≤ |c| * (|c|⁻¹ * dualOf N (c • μ)) :=
            mul_le_mul_of_nonneg_left h hpos.le
        _ = dualOf N (c • μ) := by rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
  eq_zero μ h := by
    ext f
    have h1 := abs_le_dualOf_mul hN μ f
    rw [h, zero_mul, abs_nonpos_iff] at h1
    simpa using h1

end DualNorm

section Reverse

theorem exists_holder_dual {n : ℕ} {s : ℝ} (hs : 1 < s) (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∃ β : Fin n → ℝ, (∀ i, 0 ≤ β i) ∧ (∑ i, β i ^ conj s) ^ (1 / conj s) ≤ 1 ∧
      ∑ i, β i * a i = (∑ i, a i ^ s) ^ (1 / s) := by
  have hs0 : 0 < s := by linarith
  have hsc : conj s = s / (s - 1) := rfl
  have hs1 : 0 < s - 1 := by linarith
  have hc0 : 0 < conj s := by rw [hsc]; positivity
  set S := ∑ i, a i ^ s with hS
  have hS0 : 0 ≤ S := sum_nonneg fun i _ => Real.rpow_nonneg (ha i) _
  rcases hS0.eq_or_lt with h0 | hpos
  · refine ⟨0, fun i => le_rfl, ?_, ?_⟩
    · simp [Real.zero_rpow hc0.ne', Real.zero_rpow (inv_pos.2 hc0).ne']
    · rw [← h0, Real.zero_rpow (one_div_pos.2 hs0).ne']
      simp
  · set R := S ^ (1 / s) with hR
    have hR0 : 0 < R := Real.rpow_pos_of_pos hpos _
    refine ⟨fun i => (a i / R) ^ (s - 1), fun i => Real.rpow_nonneg (div_nonneg (ha i) hR0.le) _,
      ?_, ?_⟩
    · have e : ∀ i, ((a i / R) ^ (s - 1)) ^ conj s = a i ^ s / S := fun i => by
        rw [← Real.rpow_mul (div_nonneg (ha i) hR0.le), hsc,
          show (s - 1) * (s / (s - 1)) = s by field_simp, Real.div_rpow (ha i) hR0.le, hR,
          rpow_one_div_rpow hS0 hs0.ne']
      rw [sum_congr rfl fun i _ => e i, ← sum_div, div_self hpos.ne', Real.one_rpow]
    · have e : ∀ i, (a i / R) ^ (s - 1) * a i = a i ^ s / R ^ (s - 1) := fun i => by
        rw [Real.div_rpow (ha i) hR0.le, div_mul_eq_mul_div, ← Real.rpow_add_one' (ha i)
          (by linarith), sub_add_cancel]
      rw [sum_congr rfl fun i _ => e i, ← sum_div, ← hS]
      rw [div_eq_iff (Real.rpow_pos_of_pos hR0 _).ne', hR, ← Real.rpow_mul hS0,
        ← Real.rpow_add hpos]
      conv_lhs => rw [← Real.rpow_one S]
      congr 1
      field_simp
      ring

theorem lp_le_of_duality {E D : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup D]
    [Module ℝ D] (P : D →ₗ[ℝ] E →ₗ[ℝ] ℝ) {N : E → ℝ} {M : D → ℝ} (hM : IsNormFun M) {n : ℕ}
    {Nn : (Fin n → E) → ℝ} {Mn : (Fin n → D) → ℝ} {s κ C : ℝ} (hs : 1 < s) (hκ : 0 ≤ κ)
    (hC : 0 ≤ C) (hN0 : ∀ f, 0 ≤ N f) (hNn0 : ∀ F, 0 ≤ Nn F)
    (h1 : ∀ f, ∃ μ, M μ ≤ κ ∧ P μ f = N f)
    (h2 : ∀ μs F, ∑ i, P (μs i) (F i) ≤ 3 * Mn μs * Nn F)
    (h3 : ∀ μs, Mn μs ≤ C * (∑ i, M (μs i) ^ conj s) ^ (1 / conj s))
    (F : Fin n → E) : (∑ i, N (F i) ^ s) ^ (1 / s) ≤ 3 * C * κ * Nn F := by
  have hc0 : 0 < conj s := by
    have : 0 < s - 1 := by linarith
    have : 0 < s := by linarith
    unfold conj
    positivity
  choose μ hμ hμf using fun i => h1 (F i)
  obtain ⟨β, hβ0, hβ1, hβa⟩ := exists_holder_dual hs (fun i => N (F i)) (fun i => hN0 _)
  have hsum : ∑ i, P (β i • μ i) (F i) = (∑ i, N (F i) ^ s) ^ (1 / s) := by
    rw [← hβa]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hμf i]
  have hM' : (∑ i, M (β i • μ i) ^ conj s) ^ (1 / conj s) ≤ κ := by
    have hle : ∀ i, M (β i • μ i) ≤ κ * β i := fun i => by
      rw [hM.smul, abs_of_nonneg (hβ0 i), mul_comm]
      exact mul_le_mul_of_nonneg_right (hμ i) (hβ0 i)
    calc (∑ i, M (β i • μ i) ^ conj s) ^ (1 / conj s)
        ≤ κ * (∑ i, β i ^ conj s) ^ (1 / conj s) :=
          lp_le_mul_lp univ hc0 hκ (fun i => hM.nonneg _) hβ0 hle
      _ ≤ κ * 1 := mul_le_mul_of_nonneg_left hβ1 hκ
      _ = κ := mul_one κ
  calc (∑ i, N (F i) ^ s) ^ (1 / s) = ∑ i, P (β i • μ i) (F i) := hsum.symm
    _ ≤ 3 * Mn (fun i => β i • μ i) * Nn F := h2 _ F
    _ ≤ 3 * (C * κ) * Nn F := by
        gcongr
        · exact hNn0 F
        · exact (h3 _).trans (mul_le_mul_of_nonneg_left hM' hC)
    _ = 3 * C * κ * Nn F := by ring

end Reverse

end B0206.Mixed
