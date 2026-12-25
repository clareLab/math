module

public import B0108.Cone.Planar
public import B0039.Statements.Main
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

@[expose] public section

open Real Filter Topology

namespace B0108

open B0039

noncomputable section

section Truncated

variable {Y : Type*} [MetricSpace Y] {t : ℝ}

def truncatedDist (t : ℝ) (y y' : Y) : ℝ := min π (t * dist y y')

theorem truncatedDist_nonneg (ht : 0 ≤ t) (y y' : Y) : 0 ≤ truncatedDist t y y' :=
  le_min pi_pos.le (mul_nonneg ht dist_nonneg)

theorem truncatedDist_le_pi (y y' : Y) : truncatedDist t y y' ≤ π := min_le_left _ _

theorem truncatedDist_le_mul (y y' : Y) : truncatedDist t y y' ≤ t * dist y y' :=
  min_le_right _ _

theorem truncatedDist_comm (y y' : Y) : truncatedDist t y y' = truncatedDist t y' y := by
  rw [truncatedDist, truncatedDist, dist_comm]

theorem truncatedDist_self (y : Y) : truncatedDist t y y = 0 := by
  rw [truncatedDist, dist_self, mul_zero, min_eq_right pi_pos.le]

theorem truncatedDist_eq_of_lt {y y' : Y} (h : truncatedDist t y y' < π) :
    truncatedDist t y y' = t * dist y y' := by
  rcases min_cases π (t * dist y y') with ⟨e, -⟩ | ⟨e, -⟩
  · rw [truncatedDist, e] at h
    exact absurd h (lt_irrefl π)
  · exact e

theorem pi_le_of_truncatedDist {y y' : Y} (h : π ≤ truncatedDist t y y') : π ≤ t * dist y y' :=
  h.trans (truncatedDist_le_mul y y')

theorem truncatedDist_triangle (ht : 0 ≤ t) (y y' y'' : Y) :
    truncatedDist t y y'' ≤ truncatedDist t y y' + truncatedDist t y' y'' := by
  have h := mul_le_mul_of_nonneg_left (dist_triangle y y' y'') ht
  have hy := mul_nonneg ht (dist_nonneg (x := y) (y := y'))
  have hz := mul_nonneg ht (dist_nonneg (x := y') (y := y''))
  unfold truncatedDist
  rcases min_cases π (t * dist y y') with ⟨e1, -⟩ | ⟨e1, -⟩ <;>
    rcases min_cases π (t * dist y' y'') with ⟨e2, -⟩ | ⟨e2, -⟩ <;> rw [e1, e2] <;>
    nlinarith [min_le_left π (t * dist y y''), min_le_right π (t * dist y y''), pi_pos]

theorem eq_of_truncatedDist_eq_zero (ht : 0 < t) {y y' : Y} (h : truncatedDist t y y' = 0) :
    y = y' := by
  rcases min_cases π (t * dist y y') with ⟨e, -⟩ | ⟨e, -⟩
  · rw [truncatedDist, e] at h
    exact absurd h pi_pos.ne'
  · rw [truncatedDist, e] at h
    exact dist_eq_zero.1 ((mul_eq_zero.1 h).resolve_left ht.ne')

theorem truncatedDist_isometryEquiv (e : Y ≃ᵢ Y) (y y' : Y) :
    truncatedDist t (e y) (e y') = truncatedDist t y y' := by
  rw [truncatedDist, truncatedDist, e.dist_eq]

end Truncated

def EuclideanCone (Y : Type*) (_t : ℝ) : Type _ := Option ({r : ℝ // 0 < r} × Y)

namespace EuclideanCone

variable {Y : Type*} [MetricSpace Y] {t : ℝ}

def tip : EuclideanCone Y t := Option.none

def radius (p : EuclideanCone Y t) : ℝ := Option.elim p 0 fun q => q.1.1

def dir (y₀ : Y) (p : EuclideanCone Y t) : Y := Option.elim p y₀ fun q => q.2

def angle (p q : EuclideanCone Y t) : ℝ :=
  Option.elim p 0 fun p' => Option.elim q 0 fun q' => truncatedDist t p'.2 q'.2

def mk (r : ℝ) (y : Y) : EuclideanCone Y t := if h : 0 < r then Option.some (⟨r, h⟩, y) else tip

def coneDist (p q : EuclideanCone Y t) : ℝ := cosineDist (radius p) (radius q) (angle p q)

omit [MetricSpace Y] in
theorem radius_nonneg (p : EuclideanCone Y t) : 0 ≤ radius p := by
  rcases p with _ | ⟨⟨r, hr⟩, y⟩
  · exact le_rfl
  · exact hr.le

omit [MetricSpace Y] in
theorem radius_tip : radius (tip : EuclideanCone Y t) = 0 := rfl

omit [MetricSpace Y] in
theorem mk_of_pos {r : ℝ} (hr : 0 < r) (y : Y) :
    (mk r y : EuclideanCone Y t) = Option.some (⟨r, hr⟩, y) :=
  dite_eq_left hr

omit [MetricSpace Y] in
theorem mk_of_nonpos {r : ℝ} (hr : r ≤ 0) (y : Y) : (mk r y : EuclideanCone Y t) = tip :=
  dite_eq_right (not_lt.2 hr)

omit [MetricSpace Y] in
theorem radius_mk {r : ℝ} (hr : 0 ≤ r) (y : Y) : radius (mk r y : EuclideanCone Y t) = r := by
  rcases hr.eq_or_lt with h | h
  · rw [mk_of_nonpos h.ge, ← h, radius_tip]
  · rw [mk_of_pos h]
    rfl

omit [MetricSpace Y] in
theorem dir_mk (y₀ : Y) {r : ℝ} (hr : 0 < r) (y : Y) : dir y₀ (mk r y : EuclideanCone Y t) = y := by
  rw [mk_of_pos hr]
  rfl

omit [MetricSpace Y] in
theorem mk_max (r : ℝ) (y : Y) : (mk (max r 0) y : EuclideanCone Y t) = mk r y := by
  rcases le_or_gt r 0 with h | h
  · rw [max_eq_right h, mk_of_nonpos le_rfl, mk_of_nonpos h]
  · rw [max_eq_left h.le]

omit [MetricSpace Y] in
theorem eq_mk (y₀ : Y) (p : EuclideanCone Y t) : p = mk (radius p) (dir y₀ p) := by
  rcases p with _ | ⟨⟨r, hr⟩, y⟩
  · exact (mk_of_nonpos le_rfl y₀).symm
  · exact (mk_of_pos hr y).symm

omit [MetricSpace Y] in
theorem exists_eq_mk (y₀ : Y) (p : EuclideanCone Y t) : ∃ r y, 0 ≤ r ∧ p = mk r y :=
  ⟨radius p, dir y₀ p, radius_nonneg p, eq_mk y₀ p⟩

omit [MetricSpace Y] in
theorem eq_tip_of_radius_le {p : EuclideanCone Y t} (h : radius p ≤ 0) : p = tip := by
  rcases p with _ | ⟨⟨r, hr⟩, y⟩
  · rfl
  · exact absurd h (not_le.2 hr)

theorem coneDist_mk {r r' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r') (y y' : Y) :
    coneDist (mk r y : EuclideanCone Y t) (mk r' y') = cosineDist r r' (truncatedDist t y y') := by
  rcases hr.eq_or_lt with h | h <;> rcases hr'.eq_or_lt with h' | h'
  · subst h h'
    rw [mk_of_nonpos le_rfl, mk_of_nonpos le_rfl]
    show cosineDist 0 0 0 = _
    rw [cosineDist_zero_left _ le_rfl, cosineDist_zero_left _ le_rfl]
  · subst h
    rw [mk_of_nonpos le_rfl, mk_of_pos h']
    show cosineDist 0 r' 0 = _
    rw [cosineDist_zero_left _ hr', cosineDist_zero_left _ hr']
  · subst h'
    rw [mk_of_pos h, mk_of_nonpos le_rfl]
    show cosineDist r 0 0 = _
    rw [cosineDist_zero_right _ hr, cosineDist_zero_right _ hr]
  · rw [mk_of_pos h, mk_of_pos h']
    rfl

theorem coneDist_tip (p : EuclideanCone Y t) : coneDist p tip = radius p := by
  rcases p with _ | ⟨⟨r, hr⟩, y⟩
  · exact cosineDist_zero_left _ le_rfl
  · exact cosineDist_zero_right _ hr.le

theorem coneDist_self (p : EuclideanCone Y t) : coneDist p p = 0 := by
  rcases p with _ | ⟨⟨r, hr⟩, y⟩
  · exact cosineDist_self_zero 0
  · show cosineDist r r (truncatedDist t y y) = 0
    rw [truncatedDist_self, cosineDist_self_zero]

theorem coneDist_comm (p q : EuclideanCone Y t) : coneDist p q = coneDist q p := by
  rcases p with _ | ⟨⟨r, hr⟩, y⟩ <;> rcases q with _ | ⟨⟨r', hr'⟩, y'⟩
  · rfl
  · exact cosineDist_comm _ _ _
  · exact cosineDist_comm _ _ _
  · show cosineDist r r' (truncatedDist t y y') = cosineDist r' r (truncatedDist t y' y)
    rw [cosineDist_comm, truncatedDist_comm]

theorem coneDist_le_add (p q : EuclideanCone Y t) : coneDist p q ≤ radius p + radius q :=
  cosineDist_le_add (radius_nonneg p) (radius_nonneg q) _

theorem coneDist_triangle (ht : 0 ≤ t) (p q s : EuclideanCone Y t) :
    coneDist p s ≤ coneDist p q + coneDist q s := by
  rcases q with _ | ⟨⟨r, hr⟩, y⟩
  · have h := coneDist_le_add p s
    show coneDist p s ≤ coneDist p tip + coneDist tip s
    rw [coneDist_tip, coneDist_comm tip, coneDist_tip]
    exact h
  · obtain ⟨r₁, y₁, h₁, rfl⟩ := exists_eq_mk y p
    obtain ⟨r₃, y₃, h₃, rfl⟩ := exists_eq_mk y s
    rw [← mk_of_pos hr, coneDist_mk h₁ h₃, coneDist_mk h₁ hr.le, coneDist_mk hr.le h₃]
    exact cosineDist_triangle h₁ hr.le h₃ (truncatedDist_nonneg ht _ _) (truncatedDist_le_pi _ _)
      (truncatedDist_nonneg ht _ _) (truncatedDist_le_pi _ _) (truncatedDist_nonneg ht _ _)
      (truncatedDist_le_pi _ _) (truncatedDist_triangle ht _ _ _)

theorem eq_of_coneDist_eq_zero (ht : 0 < t) {p q : EuclideanCone Y t} (h : coneDist p q = 0) :
    p = q := by
  rcases p with _ | ⟨⟨r, hr⟩, y⟩ <;> rcases q with _ | ⟨⟨r', hr'⟩, y'⟩
  · rfl
  · have e : coneDist (tip : EuclideanCone Y t) (Option.some (⟨r', hr'⟩, y')) = r' :=
      cosineDist_zero_left _ hr'.le
    exact absurd (e.symm.trans h) hr'.ne'
  · have e : coneDist (t := t) (Option.some (⟨r, hr⟩, y)) (tip (t := t)) = r :=
      cosineDist_zero_right 0 hr.le
    exact absurd (e.symm.trans h) hr.ne'
  · obtain ⟨e1, e2⟩ := eq_of_cosineDist_eq_zero hr hr'.le (truncatedDist_nonneg ht.le y y')
      (truncatedDist_le_pi y y') h
    subst e1
    rw [eq_of_truncatedDist_eq_zero ht e2]

variable [Fact (0 < t)]

instance instMetricSpace : MetricSpace (EuclideanCone Y t) where
  dist := coneDist
  dist_self := coneDist_self
  dist_comm := coneDist_comm
  dist_triangle := coneDist_triangle (Fact.out : 0 < t).le
  eq_of_dist_eq_zero := eq_of_coneDist_eq_zero Fact.out

theorem dist_eq (p q : EuclideanCone Y t) : dist p q = coneDist p q := rfl

theorem dist_mk {r r' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r') (y y' : Y) :
    dist (mk r y : EuclideanCone Y t) (mk r' y') = cosineDist r r' (truncatedDist t y y') :=
  coneDist_mk hr hr' y y'

theorem dist_tip (p : EuclideanCone Y t) : dist p tip = radius p := coneDist_tip p

theorem abs_radius_sub_le (p q : EuclideanCone Y t) : |radius p - radius q| ≤ dist p q :=
  abs_sub_le_cosineDist (radius_nonneg p) (radius_nonneg q) _

theorem lipschitzWith_radius : LipschitzWith 1 (radius : EuclideanCone Y t → ℝ) :=
  LipschitzWith.of_dist_le_mul fun p q => by
    rw [Real.dist_eq, NNReal.coe_one, one_mul]
    exact abs_radius_sub_le p q

theorem continuous_radius : Continuous (radius : EuclideanCone Y t → ℝ) :=
  lipschitzWith_radius.continuous

theorem sq_dist_mk_le {r r' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r') (y y' : Y) :
    dist (mk r y : EuclideanCone Y t) (mk r' y') ^ 2 ≤
      (r - r') ^ 2 + r * r' * (t * dist y y') ^ 2 := by
  rw [dist_mk hr hr']
  have ht : 0 ≤ t := (Fact.out : 0 < t).le
  have h1 := sq_cosineDist_le hr hr' (truncatedDist t y y')
  have h2 : truncatedDist t y y' ^ 2 ≤ (t * dist y y') ^ 2 :=
    pow_le_pow_left₀ (truncatedDist_nonneg ht y y') (truncatedDist_le_mul y y') 2
  nlinarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg hr hr')]

theorem continuous_mk : Continuous fun q : ℝ × Y => (mk q.1 q.2 : EuclideanCone Y t) := by
  refine continuous_iff_continuousAt.2 fun q₀ => ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  let g : ℝ × Y → ℝ := fun q => √((max q.1 0 - max q₀.1 0) ^ 2 +
    max q.1 0 * max q₀.1 0 * (t * dist q.2 q₀.2) ^ 2)
  have hg : Continuous g := Real.continuous_sqrt.comp
    ((((continuous_fst.max continuous_const).sub continuous_const).pow 2).add
      (((continuous_fst.max continuous_const).mul continuous_const).mul
        ((continuous_const.mul (continuous_snd.dist continuous_const)).pow 2)))
  have hg0 : g q₀ = 0 := by simp [g]
  have hlim : Tendsto g (𝓝 q₀) (𝓝 0) := by
    have h := hg.tendsto q₀
    rwa [hg0] at h
  refine squeeze_zero (fun q => dist_nonneg) (fun q => ?_) hlim
  rw [← mk_max q.1, ← mk_max q₀.1]
  exact (Real.sqrt_sq dist_nonneg).symm.trans_le
    (Real.sqrt_le_sqrt (sq_dist_mk_le (le_max_right _ _) (le_max_right _ _) _ _))

theorem mul_dist_dir_le (y₀ : Y) {p q : EuclideanCone Y t} {ρ : ℝ} (hρ : 0 < ρ)
    (hp : ρ ≤ radius p) (hq : ρ ≤ radius q) (hD : dist p q < 2 * ρ) :
    t * dist (dir y₀ p) (dir y₀ q) ≤ π * dist p q / (2 * ρ) := by
  rw [eq_mk y₀ p, eq_mk y₀ q] at hD ⊢
  have hp0 : 0 < radius p := hρ.trans_le hp
  have hq0 : 0 < radius q := hρ.trans_le hq
  rw [dir_mk y₀ hp0, dir_mk y₀ hq0]
  rw [dist_mk hp0.le hq0.le] at hD ⊢
  set θ := truncatedDist t (dir y₀ p) (dir y₀ q)
  set D := cosineDist (radius p) (radius q) θ
  have ht : 0 ≤ t := (Fact.out : 0 < t).le
  have hθ0 : 0 ≤ θ := truncatedDist_nonneg ht _ _
  have h1 := mul_sq_le_sq_cosineDist hp0.le hq0.le hθ0 (truncatedDist_le_pi _ _)
  have h2 : ρ * ρ ≤ radius p * radius q := mul_le_mul hp hq hρ.le hp0.le
  have h3 : (2 * ρ * θ) ^ 2 ≤ (π * D) ^ 2 := by nlinarith [sq_nonneg θ]
  have h4 : 2 * ρ * θ ≤ π * D :=
    (pow_le_pow_iff_left₀ (by positivity) (mul_nonneg pi_pos.le (cosineDist_nonneg _ _ _))
      two_ne_zero).1 h3
  have h5 : θ ≤ π * D / (2 * ρ) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h6 : θ < π := by
    refine h5.trans_lt ?_
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [pi_pos]
  rw [← truncatedDist_eq_of_lt h6]
  exact h5

theorem continuousAt_dir (y₀ : Y) {p : EuclideanCone Y t} (hp : 0 < radius p) :
    ContinuousAt (dir y₀) p := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  have ht : 0 < t := Fact.out
  set r := radius p
  refine ⟨min (r / 2) (t * ε * r / π), lt_min (half_pos hp) (by positivity), fun {q} hq => ?_⟩
  have hq1 : dist q p < r / 2 := hq.trans_le (min_le_left _ _)
  have hq2 : dist q p < t * ε * r / π := hq.trans_le (min_le_right _ _)
  have hrq : r / 2 ≤ radius q := by
    have h := abs_radius_sub_le q p
    rw [abs_le] at h
    linarith [h.1]
  have key := mul_dist_dir_le y₀ (p := q) (q := p) (half_pos hp) hrq (half_le_self hp.le)
    (by linarith)
  have h1 : π * dist q p / (2 * (r / 2)) < t * ε := by
    rw [show 2 * (r / 2) = r by ring, div_lt_iff₀ hp]
    have h := (lt_div_iff₀ pi_pos).1 hq2
    linarith
  exact lt_of_mul_lt_mul_left (key.trans_lt h1) ht.le

theorem measurable_dir [MeasurableSpace (EuclideanCone Y t)]
    [OpensMeasurableSpace (EuclideanCone Y t)] [MeasurableSpace Y] [BorelSpace Y] (y₀ : Y) :
    Measurable (dir y₀ : EuclideanCone Y t → Y) := by
  classical
  let U : Set (EuclideanCone Y t) := {p | 0 < radius p}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_radius
  have e : (dir y₀ : EuclideanCone Y t → Y) = U.piecewise (dir y₀) fun _ => y₀ := by
    funext p
    by_cases hp : p ∈ U
    · rw [Set.piecewise_eq_of_mem _ _ _ hp]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hp,
        eq_tip_of_radius_le (not_lt.1 (show ¬ 0 < radius p from hp))]
      rfl
  rw [e]
  exact ContinuousOn.measurable_piecewise
    (fun p hp => (continuousAt_dir y₀ hp).continuousWithinAt) continuousOn_const hU.measurableSet

instance instCompleteSpace [CompleteSpace Y] : CompleteSpace (EuclideanCone Y t) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have ht : 0 < t := Fact.out
  obtain ⟨r, hr⟩ := cauchySeq_tendsto_of_complete
    (lipschitzWith_radius.uniformContinuous.comp_cauchySeq hu)
  have hr0 : 0 ≤ r := ge_of_tendsto' hr fun n => radius_nonneg _
  rcases hr0.eq_or_lt with h0 | hpos
  · refine ⟨tip, ?_⟩
    rw [tendsto_iff_dist_tendsto_zero]
    simp_rw [dist_tip]
    subst h0
    exact hr
  obtain ⟨N₀, hN₀'⟩ := eventually_atTop.1 (hr.eventually (lt_mem_nhds (half_lt_self hpos)))
  have hN₀ : ∀ n ≥ N₀, r / 2 < radius (u n) := hN₀'
  have hY : Nonempty Y := by
    have h : r / 2 < radius (u N₀) := hN₀ N₀ le_rfl
    rcases hu' : u N₀ with _ | ⟨q, y⟩
    · rw [hu'] at h
      exact absurd h (not_lt.2 (half_pos hpos).le)
    · exact ⟨y⟩
  let y₀ : Y := Classical.arbitrary Y
  let v : ℕ → Y := fun n => dir y₀ (u n)
  have hv : CauchySeq v := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.1 hu (min r (t * ε * r / π))
      (lt_min hpos (by positivity))
    refine ⟨max N₀ N₁, fun m hm n hn => ?_⟩
    have hD := hN₁ m (le_of_max_le_right hm) n (le_of_max_le_right hn)
    have hD1 : dist (u m) (u n) < r := hD.trans_le (min_le_left _ _)
    have hD2 : dist (u m) (u n) < t * ε * r / π := hD.trans_le (min_le_right _ _)
    have key := mul_dist_dir_le y₀ (half_pos hpos) (hN₀ m (le_of_max_le_left hm)).le
      (hN₀ n (le_of_max_le_left hn)).le (by linarith)
    have h1 : π * dist (u m) (u n) / (2 * (r / 2)) < t * ε := by
      rw [show 2 * (r / 2) = r by ring, div_lt_iff₀ hpos]
      have h := (lt_div_iff₀ pi_pos).1 hD2
      linarith
    exact lt_of_mul_lt_mul_left (key.trans_lt h1) ht.le
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hv
  refine ⟨mk r y, ?_⟩
  have h2 : Tendsto (fun n => (mk (radius (u n)) (v n) : EuclideanCone Y t)) atTop
      (𝓝 (mk r y)) := (continuous_mk.tendsto (r, y)).comp (hr.prodMk_nhds hy)
  refine h2.congr fun n => ?_
  exact (eq_mk y₀ (u n)).symm

instance instSeparableSpace [Nonempty Y] [TopologicalSpace.SeparableSpace Y] :
    TopologicalSpace.SeparableSpace (EuclideanCone Y t) :=
  DenseRange.separableSpace (f := fun q : ℝ × Y => (mk q.1 q.2 : EuclideanCone Y t))
    (Function.Surjective.denseRange fun p =>
      ⟨(radius p, dir (Classical.arbitrary Y) p), (eq_mk _ p).symm⟩) continuous_mk

def map (e : Y ≃ᵢ Y) (p : EuclideanCone Y t) : EuclideanCone Y t :=
  Option.map (fun q => (q.1, e q.2)) p

omit [Fact (0 < t)] in
theorem radius_map (e : Y ≃ᵢ Y) (p : EuclideanCone Y t) : radius (map e p) = radius p := by
  rcases p with _ | ⟨⟨r, hr⟩, y⟩ <;> rfl

omit [Fact (0 < t)] in
theorem map_mk (e : Y ≃ᵢ Y) (r : ℝ) (y : Y) :
    map e (mk r y : EuclideanCone Y t) = mk r (e y) := by
  rcases le_or_gt r 0 with h | h
  · rw [mk_of_nonpos h, mk_of_nonpos h]
    rfl
  · rw [mk_of_pos h, mk_of_pos h]
    rfl

omit [Fact (0 < t)] in
theorem dir_map (y₀ : Y) (e : Y ≃ᵢ Y) {p : EuclideanCone Y t} (hp : 0 < radius p) :
    dir y₀ (map e p) = e (dir y₀ p) := by
  rcases p with _ | ⟨⟨r, hr⟩, y⟩
  · exact absurd hp (lt_irrefl 0)
  · rfl

theorem dist_map (e : Y ≃ᵢ Y) (p q : EuclideanCone Y t) : dist (map e p) (map e q) = dist p q := by
  rcases p with _ | ⟨⟨r, hr⟩, y⟩ <;> rcases q with _ | ⟨⟨r', hr'⟩, y'⟩
  · rfl
  · rfl
  · rfl
  · show cosineDist r r' (truncatedDist t (e y) (e y')) = cosineDist r r' (truncatedDist t y y')
    rw [truncatedDist_isometryEquiv]

omit [Fact (0 < t)] in
theorem map_map (e f : Y ≃ᵢ Y) (p : EuclideanCone Y t) : map e (map f p) = map (e * f) p := by
  rcases p with _ | ⟨⟨r, hr⟩, y⟩ <;> rfl

omit [Fact (0 < t)] in
theorem map_one (p : EuclideanCone Y t) : map 1 p = p := by
  rcases p with _ | ⟨⟨r, hr⟩, y⟩ <;> rfl

def isometryEquiv (e : Y ≃ᵢ Y) : EuclideanCone Y t ≃ᵢ EuclideanCone Y t where
  toFun := map e
  invFun := map e⁻¹
  left_inv p := by rw [map_map, inv_mul_cancel, map_one]
  right_inv p := by rw [map_map, mul_inv_cancel, map_one]
  isometry_toFun := Isometry.of_dist_eq (dist_map e)

def isometryHom : (Y ≃ᵢ Y) →* (EuclideanCone Y t ≃ᵢ EuclideanCone Y t) where
  toFun := isometryEquiv
  map_one' := IsometryEquiv.ext map_one
  map_mul' e f := IsometryEquiv.ext fun p => (map_map e f p).symm

theorem isometryHom_apply (e : Y ≃ᵢ Y) (p : EuclideanCone Y t) :
    isometryHom e p = map e p := rfl

end EuclideanCone

end

end B0108
