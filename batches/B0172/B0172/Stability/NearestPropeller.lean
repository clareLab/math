module

public import B0172.Stability.TriangleStability
public import B0172.Stability.Concentration
public import B0172.Gaussian.Relabeling
public import B0172.Propeller.Reflection

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Set Real
open scoped RealInnerProductSpace

variable {n k : ℕ}

local notation "γ" => stdGaussian (EuclideanSpace ℝ (Fin n))

noncomputable def propellerMomentList (u v : EuclideanSpace ℝ (Fin n)) (σ : Fin 3 ↪ Fin k)
    (m : Fin k) : EuclideanSpace ℝ (Fin n) :=
  ∑ j : Fin 3, if σ j = m then (√3 * phi 0 / 2) • propellerPoint u v j else 0

theorem continuous_propellerMomentList (σ : Fin 3 ↪ Fin k) (m : Fin k) :
    Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      propellerMomentList p.1 p.2 σ m := by
  unfold propellerMomentList propellerPoint
  refine continuous_finsetSum _ fun j _ ↦ ?_
  split_ifs <;> fun_prop

theorem moment_propeller_eq {u v : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫ = 0) (σ : Fin 3 ↪ Fin k) (m : Fin k) :
    moment (propeller u v σ m) = propellerMomentList u v σ m := by
  by_cases hm : ∃ j, σ j = m
  · obtain ⟨j, rfl⟩ := hm
    rw [propellerMomentList, Finset.sum_eq_single j]
    · rw [ite_eq_left rfl, show propeller u v σ (σ j) = propellerCell u v j from
        propeller_apply_self u v σ j, moment_propellerCell hu hv huv]
    · intro j' _ hj'
      rw [ite_eq_right (fun h ↦ hj' (σ.injective h))]
    · intro h; exact absurd (Finset.mem_univ j) h
  · push Not at hm
    rw [propeller_apply_of_notMem u v σ hm, propellerMomentList]
    simp only [moment, Measure.restrict_empty, integral_zero_measure]
    symm
    exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right (hm j)

theorem isCompact_orthonormalPairs :
    IsCompact ({p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | ‖p.1‖ = 1} ∩
      ({p | ‖p.2‖ = 1} ∩ {p | ⟪p.1, p.2⟫ = 0})) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_eq continuous_fst.norm continuous_const).inter
      ((isClosed_eq continuous_snd.norm continuous_const).inter
        (isClosed_eq (continuous_fst.inner continuous_snd) continuous_const))
  · refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n))) (r := 1)).subset fun p hp ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, hp.1, hp.2.1, max_self]

theorem exists_nearest_propeller (hn : 2 ≤ n) (hk : 3 ≤ k) (B : Fin k → EuclideanSpace ℝ (Fin n)) :
    ∃ (u v : EuclideanSpace ℝ (Fin n)) (σ : Fin 3 ↪ Fin k), ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫ = 0 ∧
      ∀ (u' v' : EuclideanSpace ℝ (Fin n)) (σ' : Fin 3 ↪ Fin k), ‖u'‖ = 1 → ‖v'‖ = 1 →
        ⟪u', v'⟫ = 0 → ∑ m, ‖B m - moment (propeller u v σ m)‖ ^ 2 ≤
          ∑ m, ‖B m - moment (propeller u' v' σ' m)‖ ^ 2 := by
  have hSc := isCompact_orthonormalPairs (n := n)
  obtain ⟨u₀, v₀, hu₀, hv₀, huv₀⟩ := exists_orthonormal_pair hn
  have hSn : ({p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | ‖p.1‖ = 1} ∩
      ({p | ‖p.2‖ = 1} ∩ {p | ⟪p.1, p.2⟫ = 0})).Nonempty := ⟨(u₀, v₀), hu₀, hv₀, huv₀⟩
  set S := {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | ‖p.1‖ = 1} ∩
      ({p | ‖p.2‖ = 1} ∩ {p | ⟪p.1, p.2⟫ = 0}) with hS_def
  set g : (Fin 3 ↪ Fin k) → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun σ p ↦ ∑ m, ‖B m - propellerMomentList p.1 p.2 σ m‖ ^ 2
  have hg : ∀ σ, Continuous (g σ) := fun σ ↦ continuous_finsetSum _ fun m _ ↦
    ((continuous_const.sub (continuous_propellerMomentList σ m)).norm).pow 2
  have hmin : ∀ σ, ∃ p ∈ S, IsMinOn (g σ) S p := fun σ ↦
    hSc.exists_isMinOn hSn (hg σ).continuousOn
  choose p hpS hpmin using hmin
  obtain ⟨σ₀, -, hσ₀⟩ := Finset.exists_min_image Finset.univ (fun σ ↦ g σ (p σ))
    ⟨Fin.castLEEmb hk, Finset.mem_univ _⟩
  obtain ⟨hu, hv, huv⟩ := hpS σ₀
  refine ⟨(p σ₀).1, (p σ₀).2, σ₀, hu, hv, huv, fun u' v' σ' hu' hv' huv' ↦ ?_⟩
  simp_rw [moment_propeller_eq hu hv huv, moment_propeller_eq hu' hv' huv']
  calc g σ₀ (p σ₀) ≤ g σ' (p σ') := hσ₀ σ' (Finset.mem_univ _)
    _ ≤ g σ' (u', v') := hpmin σ' ⟨hu', hv', huv'⟩

theorem sum_norm_moment_sq_le_perimeter {M : Fin 3 → Set (EuclideanSpace ℝ (Fin n))}
    (hM : IsPartition M) :
    ∑ j, ‖moment (M j)‖ ^ 2 ≤ phi 0 / 2 * (‖moment (M 0) - moment (M 1)‖ +
      ‖moment (M 1) - moment (M 2)‖ + ‖moment (M 2) - moment (M 0)‖) := by
  have h := sum_inner_moment_le hM (fun j ↦ moment (M j))
  rw [integral_maxInner_three] at h
  simpa only [real_inner_self_eq_norm_sq] using h

end B0172
