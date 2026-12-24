module

public import B0088.Width.Basic
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

namespace B0088

open Finset

variable {m : ℕ}

theorem strongDual_apply_eq_sum (f : StrongDual ℝ (Fin m → ℝ)) (x : Fin m → ℝ) :
    f x = ∑ i, x i * f (fun j => if i = j then 1 else 0) :=
  LinearMap.pi_apply_eq_sum_univ (f : (Fin m → ℝ) →ₗ[ℝ] ℝ) x

theorem IsNonnegCone.convex {C : Set (Fin m → ℝ)} (hC : IsNonnegCone C) : Convex ℝ C :=
  fun _ hx _ hy a b ha hb _ => hC.add_mem _ (hC.smul_mem a ha _ hx) _ (hC.smul_mem b hb _ hy)

theorem mem_closure_of_forall_dual {C : Set (Fin m → ℝ)} (hC : IsNonnegCone C)
    {ζ : Fin m → ℝ}
    (hζ : ∀ y : Fin m → ℝ, (∀ z ∈ C, ∑ i, y i * z i ≤ 0) → ∑ i, ζ i * y i ≤ 0) :
    ζ ∈ closure C := by
  by_contra hn
  obtain ⟨f, u, hfζ, hfC⟩ :=
    geometric_hahn_banach_point_closed hC.convex.closure isClosed_closure hn
  have hu : u < 0 := by
    have := hfC 0 (subset_closure hC.zero_mem)
    simpa using this
  have hnonneg : ∀ z ∈ C, 0 ≤ f z := by
    intro z hz
    by_contra hneg
    push Not at hneg
    have h1 := hfC ((u / f z) • z) (subset_closure (hC.smul_mem _
      (div_nonneg_of_nonpos hu.le hneg.le) z hz))
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hneg.ne] at h1
    exact lt_irrefl _ h1
  have h2 := hζ (fun i => -f (fun j => if i = j then 1 else 0)) (fun z hz => by
    have := hnonneg z hz
    rw [strongDual_apply_eq_sum] at this
    have e : ∑ i, -f (fun j => if i = j then 1 else 0) * z i =
        -∑ i, z i * f (fun j => if i = j then 1 else 0) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [e]
    linarith)
  rw [strongDual_apply_eq_sum] at hfζ
  have e : ∑ i, ζ i * -f (fun j => if i = j then 1 else 0) =
      -∑ i, ζ i * f (fun j => if i = j then 1 else 0) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [e] at h2
  linarith

theorem exists_dual_of_supportFunction_lt {C : Set (Fin m → ℝ)} (hC : IsNonnegCone C)
    {l : Fin m → ℝ} (hl : ∀ i, 0 < l i) {x : Fin m → ℝ} {T : ℝ}
    (hT : supportFunction (C ∩ Set.Iic l) x < T) :
    ∃ r : Fin m → ℝ, ∑ i, l i * |r i| ≤ T ∧ ∀ z ∈ C, ∑ i, (x i - r i) * z i ≤ 0 := by
  have hbdd := bddAbove_image_inter_Iic hC l x
  have hT0 : 0 < T := by
    have : (0 : ℝ) ≤ supportFunction (C ∩ Set.Iic l) x :=
      le_csSup hbdd ⟨0, ⟨hC.zero_mem, fun i => (hl i).le⟩, by simp⟩
    linarith
  by_contra hne
  push Not at hne
  set U : Set (Fin m → ℝ) := {r | ∑ i, l i * |r i| ≤ T} with hU
  set Q : Set (Fin m → ℝ) := {r | ∀ z ∈ C, ∑ i, (x i - r i) * z i ≤ 0} with hQ
  have hUc : Convex ℝ U := by
    intro r hr r' hr' a b ha hb hab
    simp only [hU, Set.mem_ofPred_eq] at hr hr' ⊢
    calc ∑ i, l i * |(a • r + b • r') i| ≤ ∑ i, (a * (l i * |r i|) + b * (l i * |r' i|)) := by
          refine sum_le_sum fun i _ => ?_
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have h := abs_add_le (a * r i) (b * r' i)
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at h
          nlinarith [(hl i).le]
      _ = a * ∑ i, l i * |r i| + b * ∑ i, l i * |r' i| := by
          rw [sum_add_distrib, mul_sum, mul_sum]
      _ ≤ a * T + b * T := by gcongr
      _ = T := by rw [← add_mul, hab, one_mul]
  have hUk : IsCompact U := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact isClosed_le (by fun_prop) continuous_const
    · refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨∑ i, T / l i, fun r hr => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      refine (pi_norm_le_iff_of_nonneg (sum_nonneg fun i _ =>
        (div_pos hT0 (hl i)).le)).mpr fun i => ?_
      have hri : l i * |r i| ≤ T :=
        (single_le_sum (fun j _ => mul_nonneg (hl j).le (abs_nonneg (r j))) (mem_univ i)).trans hr
      rw [Real.norm_eq_abs]
      calc |r i| ≤ T / l i := by rw [le_div_iff₀ (hl i), mul_comm]; exact hri
        _ ≤ ∑ j, T / l j := single_le_sum (fun j _ => (div_pos hT0 (hl j)).le) (mem_univ i)
  have hQc : Convex ℝ Q := by
    intro r hr r' hr' a b ha hb hab z hz
    have e : ∑ i, (x i - (a • r + b • r') i) * z i =
        a * ∑ i, (x i - r i) * z i + b * ∑ i, (x i - r' i) * z i := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have : x i = a * x i + b * x i := by rw [← add_mul, hab, one_mul]
      nth_rewrite 1 [this]
      ring
    rw [e]
    nlinarith [hr z hz, hr' z hz]
  have hQk : IsClosed Q := by
    have : Q = ⋂ z ∈ C, {r | ∑ i, (x i - r i) * z i ≤ 0} := by
      ext r
      simp [hQ]
    rw [this]
    exact isClosed_biInter fun z _ => isClosed_le (by fun_prop) continuous_const
  have hdisj : Disjoint U Q := by
    rw [Set.disjoint_left]
    intro r hrU hrQ
    obtain ⟨z, hz, hpos⟩ := hne r hrU
    exact absurd (hrQ z hz) (not_le.mpr hpos)
  obtain ⟨f, u, v, hfU, huv, hfQ⟩ := geometric_hahn_banach_compact_closed hUc hUk hQc hQk hdisj
  set ζ : Fin m → ℝ := fun i => f (fun j => if i = j then 1 else 0) with hζ
  have hfeq : ∀ r, f r = ∑ i, r i * ζ i := fun r => strongDual_apply_eq_sum f r
  have hu : 0 < u := by
    have := hfU 0 (by simp [hU, hT0.le])
    simpa using this
  have hxQ : x ∈ Q := fun z _ => by simp
  have hfx : v < f x := hfQ x hxQ
  have hdual : ∀ y : Fin m → ℝ, (∀ z ∈ C, ∑ i, y i * z i ≤ 0) → f y ≤ 0 := by
    intro y hy
    by_contra hpos
    push Not at hpos
    have hmem : ∀ t : ℝ, 0 ≤ t → x - t • y ∈ Q := by
      intro t ht z hz
      have e : ∑ i, (x i - (x - t • y) i) * z i = t * ∑ i, y i * z i := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [e]
      exact mul_nonpos_of_nonneg_of_nonpos ht (hy z hz)
    have ht : 0 ≤ (f x - v) / f y + 1 := by
      have := (div_pos (sub_pos.mpr hfx) hpos).le
      linarith
    have h1 := hfQ _ (hmem _ ht)
    rw [map_sub, map_smul, smul_eq_mul, add_mul, div_mul_cancel₀ _ hpos.ne'] at h1
    linarith
  have hbound : ∀ i, T * |ζ i| < u * l i := by
    intro i
    have hsingle : ∀ c : ℝ, f (Pi.single i c) = c * ζ i := by
      intro c
      rw [hfeq, sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp),
        Pi.single_eq_same]
    have hnorm : ∀ c : ℝ, |c| = T / l i → Pi.single i c ∈ U := by
      intro c hc
      show ∑ j, l j * |(Pi.single i c : Fin m → ℝ) j| ≤ T
      rw [sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp),
        Pi.single_eq_same, hc]
      have : l i * (T / l i) = T := by
        rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self (hl i).ne', mul_one]
      exact this.le
    have hplus := hfU _ (hnorm (T / l i) (abs_of_pos (div_pos hT0 (hl i))))
    have hminus := hfU _ (hnorm (-(T / l i)) (by rw [abs_neg, abs_of_pos (div_pos hT0 (hl i))]))
    rw [hsingle] at hplus hminus
    have hli := hl i
    have e1 : T / l i * ζ i * l i = T * ζ i := by field_simp
    have e2 : -(T / l i) * ζ i * l i = T * -ζ i := by field_simp
    rcases le_total 0 (ζ i) with h | h
    · rw [abs_of_nonneg h, ← e1]
      exact mul_lt_mul_of_pos_right hplus hli
    · rw [abs_of_nonpos h, ← e2]
      exact mul_lt_mul_of_pos_right hminus hli
  set ζ' : Fin m → ℝ := fun i => T / u * ζ i with hζ'
  have hζ'C : ζ' ∈ closure C := by
    refine mem_closure_of_forall_dual hC fun y hy => ?_
    have h := hdual y hy
    rw [hfeq] at h
    have e : ∑ i, ζ' i * y i = T / u * ∑ i, y i * ζ i := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by simp only [hζ']; ring
    rw [e]
    exact mul_nonpos_of_nonneg_of_nonpos (div_pos hT0 hu).le h
  set O : Set (Fin m → ℝ) := {w | (∀ i, w i < l i) ∧ T < ∑ i, x i * w i} with hO
  have hOopen : IsOpen O := by
    have : O = (⋂ i, {w : Fin m → ℝ | w i < l i}) ∩ {w | T < ∑ i, x i * w i} := by
      ext w
      simp [hO]
    rw [this]
    exact (isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i) continuous_const).inter
      (isOpen_lt continuous_const (by fun_prop))
  have hζ'O : ζ' ∈ O := by
    refine ⟨fun i => ?_, ?_⟩
    · have h1 := hbound i
      have h2 : ζ i ≤ |ζ i| := le_abs_self _
      simp only [hζ']
      rw [div_mul_eq_mul_div, div_lt_iff₀ hu]
      nlinarith [hT0]
    · have e : ∑ i, x i * ζ' i = T / u * f x := by
        rw [hfeq, mul_sum]
        exact sum_congr rfl fun i _ => by simp only [hζ']; ring
      rw [e, div_mul_eq_mul_div, lt_div_iff₀ hu]
      nlinarith
  obtain ⟨z, hzO, hzC⟩ := (mem_closure_iff.mp hζ'C) O hOopen hζ'O
  have hle := le_csSup hbdd ⟨z, ⟨hzC, fun i => (hzO.1 i).le⟩, rfl⟩
  have : T < supportFunction (C ∩ Set.Iic l) x := lt_of_lt_of_le hzO.2 hle
  linarith

end B0088
