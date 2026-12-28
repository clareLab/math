module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Topology.Order.LocalExtr
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.Normed.Group.Constructions

@[expose] public section

namespace B0174

open Finset

noncomputable section

variable {ι : Type*} [Fintype ι] {s : ℕ}

def gibbsWeight (c : ι → ℝ) (v : ι → Fin s → ℝ) (t : Fin s → ℝ) (e : ι) : ℝ :=
  c e * Real.exp (∑ i, t i * v e i)

def gibbsMean (c : ι → ℝ) (v : ι → Fin s → ℝ) (t : Fin s → ℝ) : Fin s → ℝ :=
  fun i => (∑ e, gibbsWeight c v t e * v e i) / ∑ e, gibbsWeight c v t e

theorem exists_nonneg_of_mean (v : ι → Fin s → ℝ) (β : ι → ℝ) (hβ : ∀ e, 0 ≤ β e)
    (hβ1 : ∑ e, β e = 1) (y : Fin s → ℝ) (hy : ∀ i, ∑ e, β e * v e i = y i)
    (t : Fin s → ℝ) : ∃ e, β e ≠ 0 ∧ 0 ≤ ∑ i, t i * (v e i - y i) := by
  by_contra hcon
  push Not at hcon
  have h0 : ∑ e, β e * ∑ i, t i * (v e i - y i) = 0 := by
    have h1 : ∀ e, β e * ∑ i, t i * (v e i - y i) =
        ∑ i, t i * (β e * v e i) - β e * ∑ i, t i * y i := by
      intro e
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [sum_congr rfl fun e _ => h1 e, Finset.sum_sub_distrib, Finset.sum_comm,
      ← Finset.sum_mul, hβ1, one_mul, sub_eq_zero]
    refine sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, hy i]
  have hne : ∃ e, β e ≠ 0 := by
    by_contra h
    push Not at h
    simp [h] at hβ1
  obtain ⟨e₀, he₀⟩ := hne
  have hlt : ∑ e, β e * ∑ i, t i * (v e i - y i) < ∑ _e : ι, (0 : ℝ) := by
    refine Finset.sum_lt_sum (fun e _ => ?_) ⟨e₀, mem_univ _, ?_⟩
    · by_cases h : β e = 0
      · simp [h]
      · exact mul_nonpos_of_nonneg_of_nonpos (hβ e) (hcon e h).le
    · exact mul_neg_of_pos_of_neg (lt_of_le_of_ne (hβ e₀) (Ne.symm he₀)) (hcon e₀ he₀)
  simp only [sum_const_zero] at hlt
  linarith

theorem sum_exp_line_eq_zero (c a w : ι → ℝ) (η q b : ℝ)
    (h : IsLocalMin (fun τ : ℝ =>
      ∑ e, c e * Real.exp (a e + τ * w e) + (q + b * τ + η * τ ^ 2)) 0) :
    ∑ e, c e * (Real.exp (a e) * w e) + b = 0 := by
  have hs : HasDerivAt (fun τ : ℝ => ∑ e, c e * Real.exp (a e + τ * w e))
      (∑ e, c e * (Real.exp (a e + 0 * w e) * (1 * w e))) 0 :=
    HasDerivAt.fun_sum (A := fun e τ => c e * Real.exp (a e + τ * w e))
      (A' := fun e => c e * (Real.exp (a e + 0 * w e) * (1 * w e))) fun e _ =>
      (((hasDerivAt_id' (x := (0 : ℝ))).mul_const (w e)).const_add (a e)).exp.const_mul (c e)
  have hq : HasDerivAt (fun τ : ℝ => q + b * τ + η * τ ^ 2)
      (0 + b * 1 + η * (((2 : ℕ) : ℝ) * (0 : ℝ) ^ (2 - 1))) 0 :=
    ((hasDerivAt_const (0 : ℝ) q).add ((hasDerivAt_id' (x := (0 : ℝ))).const_mul b)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul η)
  have h0 := h.hasDerivAt_eq_zero (hs.add hq)
  simpa using h0

theorem gibbsMean_approx (c : ι → ℝ) (hc : ∀ e, 0 ≤ c e) (v : ι → Fin s → ℝ) (β : ι → ℝ)
    (hβ : ∀ e, 0 ≤ β e) (hβ1 : ∑ e, β e = 1) (hβc : ∀ e, β e ≠ 0 → 0 < c e)
    (y : Fin s → ℝ) (hy : ∀ i, ∑ e, β e * v e i = y i) (ε : ℝ) (hε : 0 < ε) :
    ∃ t, ∀ i, |gibbsMean c v t i - y i| ≤ ε := by
  set P := univ.filter fun e => β e ≠ 0 with hP
  have hPne : P.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    have : ∀ e, β e = 0 := fun e => by simpa using h (mem_univ e)
    simp [this] at hβ1
  set m₀ := P.inf' hPne c with hm₀
  have hm₀pos : 0 < m₀ :=
    (Finset.lt_inf'_iff hPne).mpr fun e he => hβc e (mem_filter.mp he).2
  have hm₀le : ∀ e, β e ≠ 0 → m₀ ≤ c e := fun e he =>
    Finset.inf'_le (s := P) c (mem_filter.mpr ⟨mem_univ e, he⟩)
  set u : ι → Fin s → ℝ := fun e i => v e i - y i with hu
  set K₀ := ∑ e, c e with hK₀def
  have hK₀ : 0 ≤ K₀ := sum_nonneg fun e _ => hc e
  set η := ε ^ 2 * m₀ ^ 2 / (4 * (K₀ + 1)) with hη
  have hηpos : 0 < η := by positivity
  set Ψ : (Fin s → ℝ) → ℝ := fun t =>
    ∑ e, c e * Real.exp (∑ i, t i * u e i) + η * ∑ i, t i ^ 2 with hΨ
  have hΨ0 : Ψ 0 = K₀ := by simp [hΨ, hK₀def]
  have hcont : Continuous Ψ := by
    simp only [hΨ]
    fun_prop
  set R := K₀ / η + 1 with hR
  have hRpos : 0 < R := by positivity
  obtain ⟨t, htB, hmin⟩ := (isCompact_closedBall (0 : Fin s → ℝ) R).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hRpos.le⟩ hcont.continuousOn
  have hΨt : Ψ t ≤ K₀ := hΨ0 ▸ hmin (Metric.mem_closedBall_self hRpos.le)
  have hfirst : 0 ≤ ∑ e, c e * Real.exp (∑ i, t i * u e i) :=
    sum_nonneg fun e _ => mul_nonneg (hc e) (Real.exp_pos _).le
  have hsq : ∀ j, η * t j ^ 2 ≤ K₀ := by
    intro j
    have h1 : t j ^ 2 ≤ ∑ i, t i ^ 2 :=
      Finset.single_le_sum (f := fun i => t i ^ 2) (fun i _ => sq_nonneg _) (mem_univ j)
    have h2 : η * t j ^ 2 ≤ η * ∑ i, t i ^ 2 := mul_le_mul_of_nonneg_left h1 hηpos.le
    simp only [hΨ] at hΨt
    linarith
  have hball : t ∈ Metric.ball (0 : Fin s → ℝ) R := by
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hRpos]
    intro j
    rw [Real.norm_eq_abs]
    have h1 : t j ^ 2 ≤ K₀ / η := by
      rw [le_div_iff₀ hηpos]
      linarith [hsq j]
    have h2 : 0 ≤ K₀ / η := by positivity
    by_contra hcon
    push Not at hcon
    have h3 : R ^ 2 ≤ |t j| ^ 2 := pow_le_pow_left₀ hRpos.le hcon 2
    rw [sq_abs] at h3
    nlinarith
  have hloc : IsLocalMin Ψ t :=
    hmin.isLocalMin (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hball)
      Metric.ball_subset_closedBall)
  set a : ι → ℝ := fun e => ∑ i, t i * u e i with ha
  have hcrit : ∀ j, ∑ e, c e * (Real.exp (a e) * u e j) + 2 * η * t j = 0 := by
    intro j
    set Q := ∑ i, t i ^ 2 with hQ
    have hline : ∀ τ : ℝ, Ψ (t + Pi.single j τ) =
        ∑ e, c e * Real.exp (a e + τ * u e j) + (η * Q + 2 * η * t j * τ + η * τ ^ 2) := by
      intro τ
      have h1 : ∀ e, ∑ i, (t + Pi.single j τ : Fin s → ℝ) i * u e i = a e + τ * u e j := by
        intro e
        simp [ha, Pi.single_apply, add_mul, Finset.sum_add_distrib]
      have h2 : ∑ i, (t + Pi.single j τ : Fin s → ℝ) i ^ 2 = Q + 2 * t j * τ + τ ^ 2 := by
        have e1 : ∀ i, (t + Pi.single j τ : Fin s → ℝ) i ^ 2 =
            t i ^ 2 + (if i = j then 2 * t j * τ + τ ^ 2 else 0) := by
          intro i
          by_cases hij : i = j
          · subst hij
            simp only [Pi.add_apply, Pi.single_eq_same, ite_true]
            ring
          · simp [hij]
        simp only [e1, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, ite_true, hQ]
        ring
      simp only [hΨ, h1, h2]
      ring
    have hg : Continuous fun τ : ℝ => (t + Pi.single j τ : Fin s → ℝ) :=
      continuous_const.add (continuous_single (A := fun _ : Fin s => ℝ) j)
    have hloc' : IsLocalMin Ψ ((fun τ : ℝ => (t + Pi.single j τ : Fin s → ℝ)) 0) := by
      have h0 : (fun τ : ℝ => (t + Pi.single j τ : Fin s → ℝ)) 0 = t := by simp
      rw [h0]
      exact hloc
    have h3 := IsLocalMin.comp_continuous (g := fun τ : ℝ => (t + Pi.single j τ : Fin s → ℝ))
      (b := 0) hloc' hg.continuousAt
    have h4 : (Ψ ∘ fun τ : ℝ => (t + Pi.single j τ : Fin s → ℝ)) = fun τ : ℝ =>
        ∑ e, c e * Real.exp (a e + τ * u e j) + (η * Q + 2 * η * t j * τ + η * τ ^ 2) :=
      funext hline
    rw [h4] at h3
    exact sum_exp_line_eq_zero c a (fun e => u e j) η (η * Q) (2 * η * t j) h3
  have hZ : m₀ ≤ ∑ e, c e * Real.exp (a e) := by
    obtain ⟨e₀, he₀, hnn⟩ := exists_nonneg_of_mean v β hβ hβ1 y hy t
    have h1 : c e₀ * Real.exp (a e₀) ≤ ∑ e, c e * Real.exp (a e) :=
      Finset.single_le_sum (f := fun e => c e * Real.exp (a e))
        (fun e _ => mul_nonneg (hc e) (Real.exp_pos _).le) (mem_univ e₀)
    have h2 : c e₀ ≤ c e₀ * Real.exp (a e₀) :=
      le_mul_of_one_le_right (hc e₀) (Real.one_le_exp hnn)
    linarith [hm₀le e₀ he₀]
  set Z := ∑ e, c e * Real.exp (a e) with hZdef
  have hZpos : 0 < Z := lt_of_lt_of_le hm₀pos hZ
  refine ⟨t, fun j => ?_⟩
  set E := Real.exp (∑ i, t i * y i) with hE
  have hEpos : 0 < E := Real.exp_pos _
  have hw : ∀ e, gibbsWeight c v t e = c e * Real.exp (a e) * E := by
    intro e
    rw [gibbsWeight, mul_assoc, ← Real.exp_add]
    congr 2
    simp only [ha, hu, mul_sub, Finset.sum_sub_distrib]
    ring
  have hnum : ∑ e, gibbsWeight c v t e * v e j = (y j * Z - 2 * η * t j) * E := by
    have h1 : ∀ e, gibbsWeight c v t e * v e j =
        (c e * Real.exp (a e) * y j + c e * (Real.exp (a e) * u e j)) * E := by
      intro e
      rw [hw e, hu]
      ring
    rw [sum_congr rfl fun e _ => h1 e, ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_mul]
    have := hcrit j
    rw [hZdef]
    congr 1
    linarith
  have hden : ∑ e, gibbsWeight c v t e = Z * E := by
    rw [sum_congr rfl fun e _ => hw e, ← Finset.sum_mul]
  have hmean : gibbsMean c v t j - y j = -(2 * η * t j) / Z := by
    unfold gibbsMean
    rw [hnum, hden]
    field_simp
    ring
  have hsqb : (gibbsMean c v t j - y j) ^ 2 ≤ ε ^ 2 := by
    rw [hmean, div_pow, div_le_iff₀ (by positivity)]
    have h1 : (-(2 * η * t j)) ^ 2 = 4 * η * (η * t j ^ 2) := by ring
    have h2 : 4 * η * (η * t j ^ 2) ≤ 4 * η * K₀ :=
      mul_le_mul_of_nonneg_left (hsq j) (by positivity)
    have h3 : 4 * η * K₀ ≤ ε ^ 2 * m₀ ^ 2 := by
      have hK1 : 4 * (K₀ + 1) ≠ 0 := by positivity
      have e : η * (4 * (K₀ + 1)) = ε ^ 2 * m₀ ^ 2 := by
        rw [hη]
        exact div_mul_cancel₀ _ hK1
      nlinarith [hηpos]
    have h4 : m₀ ^ 2 ≤ Z ^ 2 := pow_le_pow_left₀ hm₀pos.le hZ 2
    have h5 : ε ^ 2 * m₀ ^ 2 ≤ ε ^ 2 * Z ^ 2 := mul_le_mul_of_nonneg_left h4 (sq_nonneg ε)
    rw [h1]
    linarith
  have := sq_le_sq.mp hsqb
  rwa [abs_of_pos hε] at this

theorem le_of_forall_gibbsMean_le (c : ι → ℝ) (hc : ∀ e, 0 ≤ c e) (v : ι → Fin s → ℝ)
    (β : ι → ℝ) (hβ : ∀ e, 0 ≤ β e) (hβ1 : ∑ e, β e = 1) (hβc : ∀ e, β e ≠ 0 → 0 < c e)
    (F : (Fin s → ℝ) → ℝ) (hF : Continuous F) (b : ℝ)
    (hb : ∀ t, F (gibbsMean c v t) ≤ b) : F (∑ e, β e • v e) ≤ b := by
  set y := ∑ e, β e • v e with hydef
  have hy : ∀ i, ∑ e, β e * v e i = y i := by
    intro i
    simp [hydef, Finset.sum_apply]
  have hcl : y ∈ closure (Set.range (gibbsMean c v)) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨t, ht⟩ := gibbsMean_approx c hc v β hβ hβ1 hβc y hy (ε / 2) (by positivity)
    refine ⟨gibbsMean c v t, ⟨t, rfl⟩, ?_⟩
    rw [dist_pi_lt_iff hε]
    intro i
    rw [Real.dist_eq, abs_sub_comm]
    linarith [ht i]
  have hsub : closure (Set.range (gibbsMean c v)) ⊆ {z | F z ≤ b} :=
    closure_minimal (by rintro _ ⟨t, rfl⟩; exact hb t) (isClosed_le hF continuous_const)
  exact hsub hcl

end

end B0174
