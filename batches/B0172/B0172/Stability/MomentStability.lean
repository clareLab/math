module

public import B0172.Propeller.Optimality
public import B0172.Stability.NearestPropeller

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Set Real
open scoped RealInnerProductSpace

variable {n k : ℕ}

theorem moment_relabel_of_iff {A : Fin k → Set (EuclideanSpace ℝ (Fin n))} (hA : IsPartition A)
    {k' : ℕ} {r : Fin k → Fin k'} {l : Fin k'} {a : Fin k} (h : ∀ i, r i = l ↔ i = a) :
    moment (relabel r A l) = moment (A a) := by
  have hf : Finset.univ.filter (fun i ↦ r i = l) = {a} := by
    ext i
    simp [h]
  rw [moment_relabel hA, hf, Finset.sum_singleton]

theorem norm_add_three_sq_le (hP : PropellerEquality)
    {A : Fin k → Set (EuclideanSpace ℝ (Fin n))} (hA : IsPartition A) {a b e : Fin k}
    (hab : a ≠ b) (hbe : b ≠ e) (hae : a ≠ e) :
    ‖moment (A a)‖ ^ 2 + ‖moment (A b)‖ ^ 2 + ‖moment (A e)‖ ^ 2 +
      ‖moment (A a) + moment (A b) + moment (A e)‖ ^ 2 ≤ 9 / (8 * π) := by
  set r : Fin k → Fin 4 := fun m ↦ if m = a then 0 else if m = b then 1 else if m = e then 2
    else 3 with hr
  have hN := isPartition_relabel hA r
  have h0 : moment (relabel r A 0) = moment (A a) := moment_relabel_of_iff hA fun i ↦ by
    rw [hr]
    dsimp only
    split_ifs <;> simp_all
  have h1 : moment (relabel r A 1) = moment (A b) := moment_relabel_of_iff hA fun i ↦ by
    rw [hr]
    dsimp only
    split_ifs <;> simp_all
  have h2 : moment (relabel r A 2) = moment (A e) := moment_relabel_of_iff hA fun i ↦ by
    rw [hr]
    dsimp only
    split_ifs <;> simp_all
  have hs := sum_moment hN
  rw [Fin.sum_univ_four, h0, h1, h2] at hs
  have h3 : moment (relabel r A 3) = -(moment (A a) + moment (A b) + moment (A e)) := by
    rw [eq_neg_iff_add_eq_zero, ← hs]
    abel
  have hF := (hP n 4 _ hN).1
  rw [Fin.sum_univ_four, h0, h1, h2, h3, norm_neg] at hF
  exact hF

theorem exists_propeller_near_pair {A : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsPartition A) (hn : 2 ≤ n) {b e : Fin k} (hbe : b ≠ e) :
    ∃ u v : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫ = 0 ∧
      ‖(-moment (A b) - moment (A e)) -
          (√3 * phi 0 / 2) • propellerPoint u v ((0 : Fin 3) : ℕ)‖ ^ 2 +
        ‖moment (A b) - (√3 * phi 0 / 2) • propellerPoint u v ((1 : Fin 3) : ℕ)‖ ^ 2 +
        ‖moment (A e) - (√3 * phi 0 / 2) • propellerPoint u v ((2 : Fin 3) : ℕ)‖ ^ 2 ≤
          2 ^ 25 * (9 / (8 * π) - (‖-moment (A b) - moment (A e)‖ ^ 2 +
            ‖moment (A b)‖ ^ 2 + ‖moment (A e)‖ ^ 2)) := by
  set r : Fin k → Fin 3 := fun m ↦ if m = b then 1 else if m = e then 2 else 0 with hr
  have hM := isPartition_relabel hA r
  have h1 : moment (relabel r A 1) = moment (A b) := moment_relabel_of_iff hA fun i ↦ by
    rw [hr]
    dsimp only
    split_ifs <;> simp_all
  have h2 : moment (relabel r A 2) = moment (A e) := moment_relabel_of_iff hA fun i ↦ by
    rw [hr]
    dsimp only
    split_ifs <;> simp_all
  have hs := sum_moment hM
  rw [Fin.sum_univ_three, h1, h2] at hs
  have h0 : moment (relabel r A 0) = -moment (A b) - moment (A e) := by
    rw [← sub_eq_zero, ← hs]
    abel
  have hper := sum_norm_moment_sq_le_perimeter hM
  rw [Fin.sum_univ_three, h0, h1, h2] at hper
  have e2 : -(-moment (A b) - moment (A e)) - moment (A b) = moment (A e) := by abel
  have key := exists_propeller_near_triangle hn (b₀ := -moment (A b) - moment (A e))
    (b₁ := moment (A b))
  rw [e2] at key
  exact key hper

theorem sum_norm_sub_moment_propeller {u v : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) (σ : Fin 3 ↪ Fin k) (z : Fin k → EuclideanSpace ℝ (Fin n)) :
    ∑ m, ‖z m - moment (propeller u v σ m)‖ ^ 2 =
      ∑ j : Fin 3, ‖z (σ j) - (√3 * phi 0 / 2) • propellerPoint u v j‖ ^ 2 +
        ∑ m ∈ (Finset.univ.map σ)ᶜ, ‖z m‖ ^ 2 := by
  rw [← Finset.sum_add_sum_compl (Finset.univ.map σ), Finset.sum_map]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show propeller u v σ (σ j) = propellerCell u v j from propeller_apply_self u v σ j,
      moment_propellerCell hu hv huv]
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm' : ∀ j, σ j ≠ m := fun j hj ↦
      (Finset.mem_compl.1 hm) (Finset.mem_map.2 ⟨j, Finset.mem_univ _, hj⟩)
    rw [propeller_apply_of_notMem u v σ hm']
    simp [moment]

theorem sum_norm_sub_le_of_near {za zb ze q₀ q₁ q₂ : EuclideanSpace ℝ (Fin n)} {t C X : ℝ}
    (h4 : ‖za‖ ^ 2 + ‖zb‖ ^ 2 + ‖ze‖ ^ 2 + ‖za + zb + ze‖ ^ 2 ≤ C)
    (hs : C - t ^ 2 ≤ ‖za‖ ^ 2 + ‖zb‖ ^ 2 + ‖ze‖ ^ 2) (hC : C ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hnear : ‖(-zb - ze) - q₀‖ ^ 2 + ‖zb - q₁‖ ^ 2 + ‖ze - q₂‖ ^ 2 ≤
      2 ^ 25 * (C - (‖-zb - ze‖ ^ 2 + ‖zb‖ ^ 2 + ‖ze‖ ^ 2)))
    (hX : X ≤ C - (‖za‖ ^ 2 + ‖zb‖ ^ 2 + ‖ze‖ ^ 2)) :
    ‖za - q₀‖ ^ 2 + ‖zb - q₁‖ ^ 2 + ‖ze - q₂‖ ^ 2 + X ≤ 2 ^ 28 * t := by
  set w := za + zb + ze with hw
  have hw2 : ‖w‖ ^ 2 ≤ t ^ 2 := by linarith
  have hwt : ‖w‖ ≤ t := by
    by_contra h
    push Not at h
    nlinarith [norm_nonneg w]
  have ha2 : ‖za‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖zb‖, sq_nonneg ‖ze‖, sq_nonneg ‖w‖]
  have ha1 : ‖za‖ ≤ 1 := by
    by_contra h
    push Not at h
    nlinarith [norm_nonneg za]
  have e1 : -zb - ze = za - w := by
    rw [hw]
    abel
  have hinner : ⟪za, w⟫ ≤ t := by
    have := real_inner_le_norm za w
    nlinarith [norm_nonneg za, norm_nonneg w]
  have hF : ‖za‖ ^ 2 - 2 * t ≤ ‖za - w‖ ^ 2 := by
    rw [norm_sub_sq_real]
    nlinarith [sq_nonneg ‖w‖]
  have hq : ‖za - q₀‖ ^ 2 ≤ 2 * ‖(za - w) - q₀‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
    have e : za - q₀ = ((za - w) - q₀) + w := by abel
    rw [e]
    have := norm_add_le ((za - w) - q₀) w
    nlinarith [norm_nonneg ((za - w) - q₀), norm_nonneg w, norm_nonneg (((za - w) - q₀) + w),
      sq_nonneg (‖(za - w) - q₀‖ - ‖w‖)]
  rw [e1] at hnear
  have hgap : C - (‖za - w‖ ^ 2 + ‖zb‖ ^ 2 + ‖ze‖ ^ 2) ≤ 3 * t := by nlinarith
  have hK : 2 ^ 25 * (C - (‖za - w‖ ^ 2 + ‖zb‖ ^ 2 + ‖ze‖ ^ 2)) ≤ 2 ^ 25 * (3 * t) :=
    mul_le_mul_of_nonneg_left hgap (by norm_num)
  have ht2 : t ^ 2 ≤ t := by nlinarith
  nlinarith

theorem exists_propeller_near_of_near_maximal (hP : PropellerEquality) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ (n k : ℕ) (A : Fin k → Set (EuclideanSpace ℝ (Fin n))), IsPartition A →
      2 ≤ n → 9 / (8 * π) - δ ≤ ∑ l, ‖moment (A l)‖ ^ 2 →
        ∃ (u v : EuclideanSpace ℝ (Fin n)) (σ : Fin 3 ↪ Fin k), ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
          ⟪u, v⟫ = 0 ∧ ∑ m, ‖moment (A m) - moment (propeller u v σ m)‖ ^ 2 ≤ ε := by
  set t := min 1 (ε / 2 ^ 28) with ht
  have ht0 : 0 < t := lt_min one_pos (by positivity)
  have ht1 : t ≤ 1 := min_le_left _ _
  have htε : 2 ^ 28 * t ≤ ε := by
    have := min_le_right 1 (ε / 2 ^ 28)
    rw [← ht] at this
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨δ, hδ, hK⟩ := exists_three_cells_of_near_maximal hP (pow_pos ht0 2)
  refine ⟨δ, hδ, fun n k A hA hn hF ↦ ?_⟩
  obtain ⟨a, b, e, hab, hbe, hae, hs, -⟩ := hK n k A hA hF
  obtain ⟨u, v, hu, hv, huv, hnear⟩ := exists_propeller_near_pair hA hn hbe
  have hσinj : Function.Injective ![a, b, e] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  set σ : Fin 3 ↪ Fin k := ⟨![a, b, e], hσinj⟩ with hσ
  have hσ0 : σ 0 = a := rfl
  have hσ1 : σ 1 = b := rfl
  have hσ2 : σ 2 = e := rfl
  refine ⟨u, v, σ, hu, hv, huv, ?_⟩
  have hπ := pi_gt_three
  have hC1 : 9 / (8 * π) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have htot := (hP n k A hA).1
  rw [← Finset.sum_add_sum_compl (Finset.univ.map σ), Finset.sum_map, Fin.sum_univ_three,
    hσ0, hσ1, hσ2] at htot
  rw [sum_norm_sub_moment_propeller hu hv huv σ, Fin.sum_univ_three, hσ0, hσ1, hσ2]
  have hX : ∑ m ∈ (Finset.univ.map σ)ᶜ, ‖moment (A m)‖ ^ 2 ≤ 9 / (8 * π) -
      (‖moment (A a)‖ ^ 2 + ‖moment (A b)‖ ^ 2 + ‖moment (A e)‖ ^ 2) := by
    linarith
  exact (sum_norm_sub_le_of_near (norm_add_three_sq_le hP hA hab hbe hae) hs hC1 ht0.le ht1
    hnear hX).trans htε

end B0172
