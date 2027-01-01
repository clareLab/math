module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.Normed.Algebra.Spectrum

@[expose] public section

namespace B0207

open Finset

noncomputable def rampFunction (c γ x : ℝ) : ℝ :=
  max 0 (min 1 ((x - c) / γ))

theorem continuous_rampFunction (c γ : ℝ) : Continuous (rampFunction c γ) :=
  continuous_const.max (continuous_const.min ((continuous_id.sub continuous_const).div_const γ))

theorem rampFunction_eq_zero {c γ x : ℝ} (hγ : 0 < γ) (h : x ≤ c) : rampFunction c γ x = 0 :=
  max_eq_left (min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg (by linarith) hγ.le))

theorem rampFunction_eq_one {c γ x : ℝ} (hγ : 0 < γ) (h : c + γ ≤ x) : rampFunction c γ x = 1 := by
  have h1 : 1 ≤ (x - c) / γ := (le_div_iff₀ hγ).2 (by linarith)
  rw [rampFunction, min_eq_left h1, max_eq_right zero_le_one]

theorem rampFunction_le_of_le {c c' γ : ℝ} (hγ : 0 < γ) (h : c ≤ c') (x : ℝ) :
    rampFunction c' γ x ≤ rampFunction c γ x :=
  max_le_max le_rfl (min_le_min le_rfl (div_le_div_of_nonneg_right (by linarith) hγ.le))

noncomputable def partitionNode (γ : ℝ) (k : ℕ) : ℝ :=
  -1 - γ + k * γ

theorem partitionNode_succ (γ : ℝ) (k : ℕ) : partitionNode γ (k + 1) = partitionNode γ k + γ := by
  simp only [partitionNode]
  push_cast
  ring

noncomputable def partitionBump (γ : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  rampFunction (partitionNode γ k) γ x - rampFunction (partitionNode γ (k + 1)) γ x

noncomputable def partitionCenter (γ : ℝ) (k : ℕ) : ℝ :=
  max (-1) (min 1 (partitionNode γ k + γ))

theorem continuous_partitionBump (γ : ℝ) (k : ℕ) : Continuous (partitionBump γ k) :=
  (continuous_rampFunction _ _).sub (continuous_rampFunction _ _)

theorem partitionBump_nonneg {γ : ℝ} (hγ : 0 < γ) (k : ℕ) (x : ℝ) : 0 ≤ partitionBump γ k x :=
  sub_nonneg.2 (rampFunction_le_of_le hγ (by rw [partitionNode_succ]; linarith) x)

theorem sum_partitionBump {γ : ℝ} (hγ : 0 < γ) {N : ℕ} (hN : 2 + γ ≤ N * γ) {x : ℝ}
    (hx1 : -1 ≤ x) (hx2 : x ≤ 1) : ∑ k : Fin N, partitionBump γ k x = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => partitionBump γ k x) N]
  simp only [partitionBump]
  rw [Finset.sum_range_sub' (fun k => rampFunction (partitionNode γ k) γ x) N,
    rampFunction_eq_one hγ
      (by simp only [partitionNode, Nat.cast_zero, zero_mul, add_zero]; linarith),
    rampFunction_eq_zero hγ (by simp only [partitionNode]; linarith), sub_zero]

theorem abs_partitionCenter_le (γ : ℝ) (k : ℕ) : |partitionCenter γ k| ≤ 1 :=
  abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem abs_sub_partitionCenter_le {γ : ℝ} (hγ : 0 < γ) (k : ℕ) {x : ℝ} (hx1 : -1 ≤ x)
    (hx2 : x ≤ 1) (hψ : partitionBump γ k x ≠ 0) : |x - partitionCenter γ k| ≤ γ := by
  have hs := partitionNode_succ γ k
  have hlo : partitionNode γ k < x := by
    by_contra h
    have h' := not_lt.1 h
    refine hψ ?_
    rw [partitionBump, rampFunction_eq_zero hγ h', rampFunction_eq_zero hγ (by linarith), sub_self]
  have hhi : x < partitionNode γ k + 2 * γ := by
    by_contra h
    have h' := not_lt.1 h
    refine hψ ?_
    rw [partitionBump, rampFunction_eq_one hγ (by linarith), rampFunction_eq_one hγ (by linarith),
      sub_self]
  have h1 : min 1 (partitionNode γ k + γ) ≤ partitionCenter γ k := le_max_right _ _
  have h2 : x - γ ≤ min 1 (partitionNode γ k + γ) := le_min (by linarith) (by linarith)
  have h3 : partitionCenter γ k ≤ x + γ :=
    max_le (by linarith) (min_le_of_right_le (by linarith))
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem partitionBump_bound {γ : ℝ} (hγ : 0 < γ) (k : ℕ) {x : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    0 ≤ γ * partitionBump γ k x - (x - partitionCenter γ k) * partitionBump γ k x ∧
      0 ≤ (x - partitionCenter γ k) * partitionBump γ k x + γ * partitionBump γ k x := by
  by_cases hψ : partitionBump γ k x = 0
  · simp [hψ]
  · have h := abs_le.1 (abs_sub_partitionCenter_le hγ k hx1 hx2 hψ)
    have h0 := partitionBump_nonneg hγ k x
    constructor <;> nlinarith [h.1, h.2, h0]

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

omit [PartialOrder A] [StarOrderedRing A] in
theorem spectrum_subset_Icc_of_norm_le_one {R : A} (hR1 : ‖R‖ ≤ 1) {x : ℝ}
    (hx : x ∈ spectrum ℝ R) : -1 ≤ x ∧ x ≤ 1 := by
  have h := quasispectrum.norm_le_norm_of_mem (spectrum_subset_quasispectrum ℝ R hx)
  rw [Real.norm_eq_abs] at h
  exact abs_le.1 (h.trans hR1)

theorem exists_partition_of_isSelfAdjoint {R : A} (hR : IsSelfAdjoint R) (hR1 : ‖R‖ ≤ 1)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ (N : ℕ) (F : Fin N → A) (c : Fin N → ℝ), (∀ k, 0 ≤ F k) ∧ ∑ k, F k = 1 ∧
      (∀ k, |c k| ≤ 1) ∧
      (∀ k, 0 ≤ γ • F k - (R - algebraMap ℝ A (c k)) * F k ∧
        0 ≤ (R - algebraMap ℝ A (c k)) * F k + γ • F k) ∧
      (∀ k T, Commute T R → Commute T (F k)) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 2 + γ ≤ N * γ := by
    obtain ⟨N, hN⟩ := exists_nat_ge ((2 + γ) / γ)
    exact ⟨N, (div_le_iff₀ hγ).1 hN⟩
  have hspec := fun x (hx : x ∈ spectrum ℝ R) => spectrum_subset_Icc_of_norm_le_one hR1 hx
  have hcfc : ∀ (k : ℕ) (s : ℝ), cfc (fun x => s * partitionBump γ k x -
      (x - partitionCenter γ k) * partitionBump γ k x) R =
        s • cfc (partitionBump γ k) R -
          (R - algebraMap ℝ A (partitionCenter γ k)) * cfc (partitionBump γ k) R := by
    intro k s
    have hc := continuous_partitionBump γ k
    rw [cfc_sub (fun x => s * partitionBump γ k x)
      (fun x => (x - partitionCenter γ k) * partitionBump γ k x) R,
      cfc_const_mul s (partitionBump γ k) R,
      cfc_mul (fun x => x - partitionCenter γ k) (partitionBump γ k) R,
      cfc_sub (fun x => x) (fun _ => partitionCenter γ k) R, cfc_id' ℝ R, cfc_const _ R]
  have hcfc' : ∀ (k : ℕ) (s : ℝ), cfc (fun x => (x - partitionCenter γ k) * partitionBump γ k x +
      s * partitionBump γ k x) R =
        (R - algebraMap ℝ A (partitionCenter γ k)) * cfc (partitionBump γ k) R +
          s • cfc (partitionBump γ k) R := by
    intro k s
    have hc := continuous_partitionBump γ k
    rw [cfc_add R (fun x => (x - partitionCenter γ k) * partitionBump γ k x)
      (fun x => s * partitionBump γ k x),
      cfc_const_mul s (partitionBump γ k) R,
      cfc_mul (fun x => x - partitionCenter γ k) (partitionBump γ k) R,
      cfc_sub (fun x => x) (fun _ => partitionCenter γ k) R, cfc_id' ℝ R, cfc_const _ R]
  refine ⟨N, fun k => cfc (partitionBump γ k) R, fun k => partitionCenter γ k,
    fun k => cfc_nonneg fun x _ => partitionBump_nonneg hγ k x, ?_,
    fun k => abs_partitionCenter_le γ k, fun k => ⟨?_, ?_⟩,
    fun k T hT => (hT.symm.cfc_real _).symm⟩
  · rw [← cfc_sum (fun k : Fin N => partitionBump γ k) R univ (fun k _ =>
      (continuous_partitionBump γ k).continuousOn)]
    rw [← cfc_one ℝ R]
    refine cfc_congr fun x hx => ?_
    simp only [Finset.sum_apply, Pi.one_apply]
    exact sum_partitionBump hγ hN (hspec x hx).1 (hspec x hx).2
  · rw [← hcfc]
    exact cfc_nonneg fun x hx => (partitionBump_bound hγ k (hspec x hx).1 (hspec x hx).2).1
  · rw [← hcfc']
    exact cfc_nonneg fun x hx => (partitionBump_bound hγ k (hspec x hx).1 (hspec x hx).2).2

theorem exists_joint_partition : ∀ (m : ℕ) (R : Fin m → A), (∀ i, IsSelfAdjoint (R i)) →
    (∀ i, ‖R i‖ ≤ 1) → (∀ i j, Commute (R i) (R j)) → ∀ P : A, 0 ≤ P →
    (∀ i, Commute P (R i)) → ∀ {γ : ℝ}, 0 < γ →
    ∃ (n : ℕ) (E : Fin n → A) (a : Fin n → Fin m → ℝ), (∀ k, 0 ≤ E k) ∧ ∑ k, E k = P ∧
      (∀ k i, |a k i| ≤ 1) ∧
      (∀ k i, 0 ≤ γ • E k - (R i - algebraMap ℝ A (a k i)) * E k ∧
        0 ≤ (R i - algebraMap ℝ A (a k i)) * E k + γ • E k) ∧
      (∀ k T, (∀ i, Commute T (R i)) → Commute T P → Commute T (E k))
  | 0, _, _, _, _, P, hP, _, _, _ =>
    ⟨1, fun _ => P, fun _ => Fin.elim0, fun _ => hP, by simp, fun _ i => Fin.elim0 i,
      fun _ i => Fin.elim0 i, fun _ _ _ hT => hT⟩
  | m + 1, R, hR, hR1, hRR, P, hP, hPR, γ, hγ => by
    obtain ⟨n, E, a, hE0, hEsum, ha, hEb, hEc⟩ := exists_joint_partition m (fun i => R i.succ)
      (fun i => hR _) (fun i => hR1 _) (fun i j => hRR _ _) P hP (fun i => hPR _) hγ
    obtain ⟨N, F, c, hF0, hFsum, hc, hFb, hFc⟩ :=
      exists_partition_of_isSelfAdjoint (hR 0) (hR1 0) hγ
    have hFE : ∀ k l, Commute (F l) (E k) := fun k l =>
      hEc k (F l) (fun i => (hFc l _ (hRR i.succ 0)).symm) (hFc l P (hPR 0)).symm
    have hER : ∀ k, Commute (R 0) (E k) := fun k =>
      hEc k (R 0) (fun i => hRR 0 i.succ) (hPR 0).symm
    have hFR : ∀ l (i : Fin m), Commute (R i.succ) (F l) := fun l i => hFc l _ (hRR i.succ 0)
    have key_a : ∀ (p : Fin n × Fin N) (i : Fin (m + 1)),
        |(Fin.cons (c p.2) (a p.1) : Fin (m + 1) → ℝ) i| ≤ 1 := by
      rintro ⟨k₁, k₂⟩ i
      cases i using Fin.cases with
      | zero => simpa using hc k₂
      | succ j => simpa using ha k₁ j
    have key_b : ∀ (p : Fin n × Fin N) (i : Fin (m + 1)),
        0 ≤ γ • (E p.1 * F p.2) - (R i - algebraMap ℝ A
          ((Fin.cons (c p.2) (a p.1) : Fin (m + 1) → ℝ) i)) * (E p.1 * F p.2) ∧
        0 ≤ (R i - algebraMap ℝ A ((Fin.cons (c p.2) (a p.1) : Fin (m + 1) → ℝ) i)) *
          (E p.1 * F p.2) + γ • (E p.1 * F p.2) := by
      rintro ⟨k₁, k₂⟩ i
      cases i using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero]
        have hX : Commute (R 0 - algebraMap ℝ A (c k₂)) (E k₁) :=
          (hER k₁).sub_left (Algebra.commute_algebraMap_left _ _)
        have e1 : (R 0 - algebraMap ℝ A (c k₂)) * (E k₁ * F k₂) =
            E k₁ * ((R 0 - algebraMap ℝ A (c k₂)) * F k₂) := by
          rw [← mul_assoc, hX.eq, mul_assoc]
        have hEF : Commute (E k₁) (F k₂) := (hFE k₁ k₂).symm
        have hEX : Commute (E k₁) ((R 0 - algebraMap ℝ A (c k₂)) * F k₂) := hX.symm.mul_right hEF
        constructor
        · rw [e1, ← mul_smul_comm, ← mul_sub]
          exact Commute.mul_nonneg (hE0 _) (hFb k₂).1 ((hEF.smul_right γ).sub_right hEX)
        · rw [e1, ← mul_smul_comm, ← mul_add]
          exact Commute.mul_nonneg (hE0 _) (hFb k₂).2 (hEX.add_right (hEF.smul_right γ))
      | succ j =>
        simp only [Fin.cons_succ]
        have hXF : Commute (R j.succ - algebraMap ℝ A (a k₁ j)) (F k₂) :=
          (hFR k₂ j).sub_left (Algebra.commute_algebraMap_left _ _)
        have hEF : Commute (E k₁) (F k₂) := (hFE k₁ k₂).symm
        constructor
        · rw [← mul_assoc, ← smul_mul_assoc, ← sub_mul]
          exact Commute.mul_nonneg (hEb k₁ j).1 (hF0 _)
            ((hEF.smul_left γ).sub_left (hXF.mul_left hEF))
        · rw [← mul_assoc, ← smul_mul_assoc, ← add_mul]
          exact Commute.mul_nonneg (hEb k₁ j).2 (hF0 _)
            ((hXF.mul_left hEF).add_left (hEF.smul_left γ))
    let e : Fin n × Fin N ≃ Fin (n * N) := finProdFinEquiv
    refine ⟨n * N, fun k => E (e.symm k).1 * F (e.symm k).2,
      fun k => Fin.cons (c (e.symm k).2) (a (e.symm k).1),
      fun k => Commute.mul_nonneg (hE0 _) (hF0 _) (hFE _ _).symm, ?_,
      fun k i => key_a (e.symm k) i, fun k i => key_b (e.symm k) i,
      fun k T hT hTP => (hEc _ T (fun i => hT _) hTP).mul_right (hFc _ T (hT 0))⟩
    · calc ∑ k, E (e.symm k).1 * F (e.symm k).2 = ∑ p : Fin n × Fin N, E p.1 * F p.2 :=
            Equiv.sum_comp e.symm (fun p => E p.1 * F p.2)
        _ = ∑ k, ∑ l, E k * F l := Fintype.sum_prod_type _
        _ = ∑ k, E k := by simp_rw [← Finset.mul_sum, hFsum, mul_one]
        _ = P := hEsum

end B0207
