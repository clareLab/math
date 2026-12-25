module

public import B0039.Hadamard.Realizable
public import B0039.Info.Entropy
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Analysis.Convex.Cone.Dual
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

@[expose] public section

namespace B0039

open Topology Filter Set

noncomputable section

section Realizable

variable {V : Type*} [Fintype V]

def expect (μ : V × V → ℝ) (D : V → V → ℝ) : ℝ := ∑ x, ∑ y, μ (x, y) * D x y

theorem expect_add (μ : V × V → ℝ) (D D' : V → V → ℝ) :
    expect μ (D + D') = expect μ D + expect μ D' := by
  unfold expect
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by simp only [Pi.add_apply]; ring

theorem expect_smul (μ : V × V → ℝ) (r : ℝ) (D : V → V → ℝ) :
    expect μ (r • D) = r * expect μ D := by
  unfold expect
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem expect_zero (μ : V × V → ℝ) : expect μ (fun _ _ => 0) = 0 := by
  simp [expect]

theorem continuous_expect (μ : V × V → ℝ) : Continuous (expect μ) :=
  continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
    continuous_const.mul ((continuous_apply y).comp (continuous_apply x))

omit [Fintype V] in
theorem realizable_nonneg {D : V → V → ℝ} (hD : Realizable D) (x y : V) : 0 ≤ D x y := by
  obtain ⟨X, f, hf⟩ := hD
  rw [hf]
  positivity

omit [Fintype V] in
theorem realizable_diag {D : V → V → ℝ} (hD : Realizable D) (x : V) : D x x = 0 := by
  obtain ⟨X, f, hf⟩ := hD
  rw [hf, dist_self]
  norm_num

theorem energy_eq_expect (μ : V × V → ℝ) {X : Type*} [PseudoMetricSpace X] (f : V → X) :
    energy μ f = expect μ (fun x y => dist (f x) (f y) ^ 2) := rfl

def boundedRealizableSet (c : V → V → ℝ) : Set (V → V → ℝ) :=
  {D | Realizable D ∧ ∀ x y, x ≠ y → D x y ≤ c x y}

theorem isCompact_boundedRealizableSet [Nonempty V] (c : V → V → ℝ) :
    IsCompact (boundedRealizableSet c) := by
  have hbox : IsCompact (Set.pi univ fun x => Set.pi univ fun y => Icc (0 : ℝ) |c x y|) :=
    isCompact_univ_pi fun x => isCompact_univ_pi fun y => isCompact_Icc
  have hclosed : IsClosed (boundedRealizableSet c) := by
    have e : boundedRealizableSet c =
        realizableSet V ∩ ⋂ x, ⋂ y, {D : V → V → ℝ | x ≠ y → D x y ≤ c x y} := by
      ext D
      simp [boundedRealizableSet, realizableSet]
    rw [e]
    refine (isClosed_realizableSet V).inter (isClosed_iInter fun x => isClosed_iInter fun y => ?_)
    by_cases h : x = y
    · simp [h]
    · simp only [ne_eq, h, not_false_eq_true, forall_const]
      exact isClosed_le ((continuous_apply y).comp (continuous_apply x)) continuous_const
  refine hbox.of_isClosed_subset hclosed fun D hD x _ y _ => ?_
  refine ⟨realizable_nonneg hD.1 x y, ?_⟩
  by_cases h : x = y
  · rw [h, realizable_diag hD.1]
    exact abs_nonneg _
  · exact (hD.2 x y h).trans (le_abs_self _)

omit [Fintype V] in
theorem zero_mem_boundedRealizableSet (c : V → V → ℝ) (hc : ∀ x y, x ≠ y → 0 ≤ c x y) :
    (fun _ _ => (0 : ℝ)) ∈ boundedRealizableSet c :=
  ⟨realizable_zero V, fun x y h => hc x y h⟩

omit [Fintype V] in
theorem convex_boundedRealizableSet (c : V → V → ℝ) : Convex ℝ (boundedRealizableSet c) := by
  intro D hD D' hD' a b ha hb hab
  refine ⟨realizable_add (realizable_smul hD.1 ha) (realizable_smul hD'.1 hb), fun x y h => ?_⟩
  have h1 := hD.2 x y h
  have h2 := hD'.2 x y h
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have e : a * c x y + b * c x y = c x y := by rw [← add_mul, hab, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]

end Realizable

section Cone

variable {V : Type*} [Fintype V] [Nonempty V]

def kSet (μ : V × V → ℝ) : Set ((V → V → ℝ) × ℝ) :=
  {p | ∃ D, Realizable D ∧ D ≤ p.1 ∧ p.2 ≤ expect μ D}

theorem isClosed_kSet (μ : V × V → ℝ) : IsClosed (kSet μ) := by
  refine isClosed_of_closure_subset fun p hp => ?_
  obtain ⟨q, hq, hlim⟩ := mem_closure_iff_seq_limit.1 hp
  simp only [kSet, Set.mem_ofPred_eq] at hq
  choose D hD hDle hθ using hq
  have hlim1 : Tendsto (fun n => (q n).1) atTop (𝓝 p.1) := (continuous_fst.tendsto _).comp hlim
  have hlim2 : Tendsto (fun n => (q n).2) atTop (𝓝 p.2) := (continuous_snd.tendsto _).comp hlim
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto _ hlim1)
  have hR' : ∀ n x y, (q n).1 x y ≤ R := fun n x y =>
    (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
      ((norm_le_pi_norm ((q n).1 x) y).trans ((norm_le_pi_norm (q n).1 x).trans
        (hR _ ⟨n, rfl⟩))))
  let B : Set (V → V → ℝ) := realizableSet V ∩ Set.pi univ fun _ => Set.pi univ fun _ => Icc 0 R
  have hB : IsCompact B :=
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).inter_left
      (isClosed_realizableSet V)
  have hDB : ∀ n, D n ∈ B := fun n =>
    ⟨hD n, fun x _ y _ => ⟨realizable_nonneg (hD n) x y, (hDle n x y).trans (hR' n x y)⟩⟩
  obtain ⟨D₀, hD₀B, φ, hφ, hlimD⟩ := hB.tendsto_subseq hDB
  refine ⟨D₀, hD₀B.1, fun x y => ?_, ?_⟩
  · have h1 : Tendsto (fun k => D (φ k) x y) atTop (𝓝 (D₀ x y)) :=
      tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlimD x) y
    have h2 : Tendsto (fun k => (q (φ k)).1 x y) atTop (𝓝 (p.1 x y)) :=
      tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (hlim1.comp hφ.tendsto_atTop) x) y
    exact le_of_tendsto_of_tendsto' h1 h2 fun k => hDle (φ k) x y
  · have h1 : Tendsto (fun k => (q (φ k)).2) atTop (𝓝 p.2) :=
      hlim2.comp hφ.tendsto_atTop
    have h2 : Tendsto (fun k => expect μ (D (φ k))) atTop (𝓝 (expect μ D₀)) :=
      ((continuous_expect μ).tendsto _).comp hlimD
    exact le_of_tendsto_of_tendsto' h1 h2 fun k => hθ (φ k)

def kCone (μ : V × V → ℝ) : ProperCone ℝ ((V → V → ℝ) × ℝ) where
  carrier := kSet μ
  add_mem' := by
    rintro p p' ⟨D, hD, hDle, hθ⟩ ⟨D', hD', hD'le, hθ'⟩
    refine ⟨D + D', realizable_add hD hD', add_le_add hDle hD'le, ?_⟩
    rw [expect_add]
    exact add_le_add hθ hθ'
  zero_mem' := ⟨fun _ _ => 0, realizable_zero V, fun _ _ => le_rfl, by simp [expect]⟩
  smul_mem' := by
    rintro r p ⟨D, hD, hDle, hθ⟩
    refine ⟨(r : ℝ) • D, realizable_smul hD r.2, fun x y => ?_, ?_⟩
    · show (r : ℝ) * D x y ≤ (r : ℝ) * p.1 x y
      exact mul_le_mul_of_nonneg_left (hDle x y) r.2
    · show (r : ℝ) * p.2 ≤ expect μ ((r : ℝ) • D)
      rw [expect_smul]
      exact mul_le_mul_of_nonneg_left hθ r.2
  isClosed' := isClosed_kSet μ

omit [Nonempty V] in
theorem eq_sum_smul_single [DecidableEq V] (a : V → V → ℝ) :
    a = ∑ x, ∑ y, a x y • (Pi.single x (Pi.single y (1 : ℝ)) : V → V → ℝ) := by
  funext x' y'
  rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single x']
  · rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single y']
    · simp
    · intro y _ hy
      simp [Ne.symm hy]
    · intro h
      exact absurd (Finset.mem_univ y') h
  · intro x _ hx
    rw [Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_eq_zero fun y _ => ?_
    simp [Ne.symm hx]
  · intro h
    exact absurd (Finset.mem_univ x') h

omit [Nonempty V] in
theorem clm_decomp [DecidableEq V] (f : ((V → V → ℝ) × ℝ) →L[ℝ] ℝ) (a : V → V → ℝ) (θ : ℝ) :
    f (a, θ) = ∑ x, ∑ y, a x y * f (Pi.single x (Pi.single y 1), 0) + θ * f (0, 1) := by
  have h1 : (a, θ) = ∑ x, ∑ y, a x y • ((Pi.single x (Pi.single y 1) : V → V → ℝ), (0 : ℝ)) +
      θ • ((0 : V → V → ℝ), (1 : ℝ)) := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero, add_zero]
      exact eq_sum_smul_single a
    · simp [Prod.snd_sum]
  rw [h1, map_add, map_sum, map_smul]
  simp only [map_sum, map_smul, smul_eq_mul]

end Cone

section Duality

variable {V : Type*} [Fintype V] [Nonempty V]

theorem exists_dual_weights (μ : V × V → ℝ) (c : V → V → ℝ) (hc0 : ∀ x y, 0 ≤ c x y) (M : ℝ)
    (hM : ∀ D ∈ boundedRealizableSet c, expect μ D ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : V → V → ℝ, (∀ x y, 0 ≤ w x y) ∧ (∀ x, w x x = 0) ∧
      (∀ D, Realizable D → expect μ D ≤ ∑ x, ∑ y, w x y * D x y) ∧
      ∑ x, ∑ y, w x y * c x y < M + ε := by
  classical
  have hM0 : 0 ≤ M := by
    have h := hM _ (zero_mem_boundedRealizableSet c fun x y _ => hc0 x y)
    rwa [expect_zero] at h
  have hnot : (c, M + ε) ∉ kCone μ := by
    rintro ⟨D, hD, hDle, hθ⟩
    have h := hM D ⟨hD, fun x y _ => hDle x y⟩
    simp only at hθ
    linarith
  obtain ⟨f, hf, hfx⟩ := (kCone μ).hyperplane_separation_point hnot
  let w₀ : V → V → ℝ := fun x y => f (Pi.single x (Pi.single y 1), 0)
  let t : ℝ := f (0, 1)
  have hdec : ∀ a θ, f (a, θ) = ∑ x, ∑ y, a x y * w₀ x y + θ * t := fun a θ => clm_decomp f a θ
  have hw₀ : ∀ x y, 0 ≤ w₀ x y := by
    intro x y
    refine hf _ ⟨fun _ _ => 0, realizable_zero V, fun x' y' => ?_, by simp [expect]⟩
    exact (Pi.single_nonneg.2 (Pi.single_nonneg.2 zero_le_one) : (0 : V → V → ℝ) ≤ _) x' y'
  have ht : t ≤ 0 := by
    have h := hf ((fun _ _ => 0), -1) ⟨fun _ _ => 0, realizable_zero V, fun _ _ => le_rfl, by
      simp [expect]⟩
    rw [hdec] at h
    simpa using h
  have hc : ∑ x, ∑ y, c x y * w₀ x y + (M + ε) * t < 0 := by
    have h := hdec c (M + ε)
    rw [h] at hfx
    exact hfx
  have hcw : 0 ≤ ∑ x, ∑ y, c x y * w₀ x y :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => mul_nonneg (hc0 x y) (hw₀ x y)
  have hlam : 0 < -t := by nlinarith
  refine ⟨fun x y => if x = y then 0 else w₀ x y / -t, fun x y => ?_, fun x => ite_eq_left rfl,
    fun D hD => ?_, ?_⟩
  · beta_reduce
    split_ifs
    · exact le_rfl
    · exact div_nonneg (hw₀ x y) hlam.le
  · beta_reduce
    have h := hf (D, expect μ D) ⟨D, hD, le_rfl, le_rfl⟩
    rw [hdec] at h
    have e : ∑ x, ∑ y, (if x = y then 0 else w₀ x y / -t) * D x y =
        (∑ x, ∑ y, D x y * w₀ x y) / -t := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs with hxy
      · subst hxy
        rw [realizable_diag hD]
        ring
      · ring
    rw [e, le_div_iff₀ hlam]
    linarith
  · beta_reduce
    have e : ∑ x, ∑ y, (if x = y then 0 else w₀ x y / -t) * c x y ≤
        (∑ x, ∑ y, c x y * w₀ x y) / -t := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun y _ => ?_
      split_ifs with hxy
      · rw [zero_mul]
        exact div_nonneg (mul_nonneg (hc0 x y) (hw₀ x y)) hlam.le
      · rw [div_mul_eq_mul_div, mul_comm]
    refine e.trans_lt ?_
    rw [div_lt_iff₀ hlam]
    linarith

end Duality

end

end B0039
