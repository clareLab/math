module

public import B0191.Hyperlinear.SpectralCut

@[expose] public section

namespace B0191.Spectral

open Matrix MeasureTheory

noncomputable def step (t u : ℝ) : ℝ := if u < t then 1 else 0

theorem step_eq_indicator (t : ℝ) : step t = (Set.Iio t).indicator 1 := by
  funext u
  simp [step, Set.indicator, Set.mem_Iio]

theorem step_nonneg (t u : ℝ) : 0 ≤ step t u := by
  unfold step; split_ifs <;> norm_num

theorem integrableOn_step (t T : ℝ) : IntegrableOn (step t) (Set.Ioc 0 T) := by
  rw [step_eq_indicator]
  exact (integrable_const (1 : ℝ)).indicator measurableSet_Iio

theorem integral_step {t T : ℝ} (h0 : 0 ≤ t) (hT : t ≤ T) :
    ∫ u in Set.Ioc 0 T, step t u = t := by
  rw [step_eq_indicator, integral_indicator_one measurableSet_Iio, Measure.real,
    Measure.restrict_apply measurableSet_Iio]
  have : Set.Iio t ∩ Set.Ioc 0 T = Set.Ioo 0 t := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]
    constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
  rw [this, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal h0]

theorem step_mul_step (s t u : ℝ) : step s u * step t u = step (min s t) u := by
  unfold step
  by_cases h1 : u < s <;> by_cases h2 : u < t <;> simp [h1, h2, lt_min_iff]

section

theorem hilbertSchmidtSq_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℂ) :
    hilbertSchmidtSq (diagonal f) = ∑ i, Complex.normSq (f i) := by
  unfold hilbertSchmidtSq
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [diagonal_apply_ne _ (Ne.symm hj)]
  · simp

end

theorem exists_median {κ : Type*} [Fintype κ] (lam : κ → ℝ) :
    ∃ t, 2 * (Finset.univ.filter fun k => t < lam k).card ≤ Fintype.card κ ∧
      2 * (Finset.univ.filter fun k => lam k < t).card ≤ Fintype.card κ := by
  classical
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · exact ⟨0, by simp, by simp⟩
  set A := Finset.univ.filter fun k =>
    2 * (Finset.univ.filter fun l => lam k < lam l).card ≤ Fintype.card κ with hAdef
  have hA : A.Nonempty := by
    obtain ⟨k, _, hk⟩ := Finset.univ.exists_max_image lam Finset.univ_nonempty
    refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have h0 : (Finset.univ.filter fun l => lam k < lam l) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun l _ => not_lt.mpr (hk l (Finset.mem_univ _))
    rw [h0]
    simp
  obtain ⟨k₀, hk₀, hmin⟩ := A.exists_min_image lam hA
  refine ⟨lam k₀, (Finset.mem_filter.mp hk₀).2, ?_⟩
  by_contra hlt
  have hlt' := lt_of_not_ge hlt
  have hB : (Finset.univ.filter fun k => lam k < lam k₀).Nonempty := by
    rw [← Finset.card_pos]
    omega
  obtain ⟨k₁, hk₁, hmax⟩ := (Finset.univ.filter fun k => lam k < lam k₀).exists_max_image lam hB
  have hk₁' : lam k₁ < lam k₀ := (Finset.mem_filter.mp hk₁).2
  have hsub : (Finset.univ.filter fun l => lam k₁ < lam l) ⊆
      Finset.univ.filter fun l => ¬ lam l < lam k₀ := by
    intro l hl
    rw [Finset.mem_filter] at hl ⊢
    refine ⟨Finset.mem_univ _, fun h => ?_⟩
    have := hmax l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    linarith [hl.2]
  have hcard := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun l => lam l < lam k₀)
  rw [Finset.card_univ] at hcard
  have hk₁A : k₁ ∈ A := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have := Finset.card_le_card hsub
    omega
  have := hmin k₁ hk₁A
  linarith

theorem sq_pos_part_add_sq_neg_part_le (a b : ℝ) :
    (max a 0 - max b 0) ^ 2 + (max (-a) 0 - max (-b) 0) ^ 2 ≤ (a - b) ^ 2 := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [max_eq_left ha, max_eq_left hb, max_eq_right (by linarith : -a ≤ 0),
      max_eq_right (by linarith : -b ≤ 0)]
    nlinarith
  · rw [max_eq_left ha, max_eq_right hb, max_eq_right (by linarith : -a ≤ 0),
      max_eq_left (by linarith : 0 ≤ -b)]
    nlinarith
  · rw [max_eq_right ha, max_eq_left hb, max_eq_left (by linarith : 0 ≤ -a),
      max_eq_right (by linarith : -b ≤ 0)]
    nlinarith
  · rw [max_eq_right ha, max_eq_right hb, max_eq_left (by linarith : 0 ≤ -a),
      max_eq_left (by linarith : 0 ≤ -b)]
    nlinarith

theorem sq_pos_part_add_sq_neg_part (a : ℝ) : max a 0 ^ 2 + max (-a) 0 ^ 2 = a ^ 2 := by
  rcases le_total 0 a with ha | ha
  · rw [max_eq_left ha, max_eq_right (by linarith : -a ≤ 0)]
    ring
  · rw [max_eq_right ha, max_eq_left (by linarith : 0 ≤ -a)]
    ring

theorem sum_mul_mul_le_sqrt_mul_sqrt {α : Type*} [Fintype α] (w a b : α → ℝ)
    (hw : ∀ p, 0 ≤ w p) :
    ∑ p, w p * (a p * b p) ≤
      Real.sqrt (∑ p, w p * a p ^ 2) * Real.sqrt (∑ p, w p * b p ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p => Real.sqrt (w p) * a p)
    (fun p => Real.sqrt (w p) * b p)
  have h1 : ∀ p, Real.sqrt (w p) * a p * (Real.sqrt (w p) * b p) = w p * (a p * b p) :=
    fun p => by
      rw [show Real.sqrt (w p) * a p * (Real.sqrt (w p) * b p) =
        (Real.sqrt (w p) * Real.sqrt (w p)) * (a p * b p) by ring, Real.mul_self_sqrt (hw p)]
  have h2 : ∀ (c : α → ℝ) p, (Real.sqrt (w p) * c p) ^ 2 = w p * c p ^ 2 := fun c p => by
    rw [mul_pow, Real.sq_sqrt (hw p)]
  simp only [h1, h2] at hcs
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun p _ => mul_nonneg (hw p) (sq_nonneg _))]
  exact (le_abs_self _).trans (Real.abs_le_sqrt hcs)

theorem sq_mul_le_of_mul_le_sqrt_mul_sqrt {c S E : ℝ} (hc : 0 ≤ c) (hS : 0 ≤ S) (hE : 0 ≤ E)
    (h : c * S ≤ Real.sqrt E * Real.sqrt S) : c ^ 2 * S ≤ E := by
  rcases hS.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    exact hE
  have hs : 0 < Real.sqrt S := Real.sqrt_pos.mpr h0
  have h1 : c * Real.sqrt S ≤ Real.sqrt E := by
    have e : c * S = c * Real.sqrt S * Real.sqrt S := by
      rw [mul_assoc, Real.mul_self_sqrt hS]
    rw [e] at h
    exact le_of_mul_le_mul_right h hs
  have h2 := pow_le_pow_left₀ (mul_nonneg hc hs.le) h1 2
  rw [mul_pow, Real.sq_sqrt hS, Real.sq_sqrt hE] at h2
  exact h2

theorem sq_step_sub (a b u : ℝ) :
    (step a u - step b u) ^ 2 = step a u + step b u - 2 * step (min a b) u := by
  rw [← step_mul_step]
  unfold step
  by_cases h1 : u < a <;> by_cases h2 : u < b <;> simp [h1, h2]
  norm_num

theorem integral_sq_step_sub {a b T : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (haT : a ≤ T) (hbT : b ≤ T) :
    IntegrableOn (fun u => (step a u - step b u) ^ 2) (Set.Ioc 0 T) ∧
      ∫ u in Set.Ioc 0 T, (step a u - step b u) ^ 2 = |a - b| := by
  simp_rw [sq_step_sub]
  have i1 := integrableOn_step a T
  have i2 := integrableOn_step b T
  have i3 := integrableOn_step (min a b) T
  have i12 : IntegrableOn (fun u => step a u + step b u) (Set.Ioc 0 T) := i1.add i2
  have i3' : IntegrableOn (fun u => 2 * step (min a b) u) (Set.Ioc 0 T) := i3.const_mul 2
  refine ⟨i12.sub i3', ?_⟩
  rw [integral_sub i12 i3', integral_add i1 i2, integral_const_mul,
    integral_step ha haT, integral_step hb hbT,
    integral_step (le_min ha hb) ((min_le_left a b).trans haT)]
  rcases le_total a b with h | h
  · rw [min_eq_left h, abs_of_nonpos (by linarith)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (by linarith)]
    ring

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

theorem trace_cfc {x : Matrix κ κ ℂ} (hx : x.IsHermitian) (g : ℝ → ℝ) :
    (cfc g x).trace.re = ∑ k, g (hx.eigenvalues k) := by
  rw [cfc_eq_conj hx, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    mem_unitaryGroup_iff'.mp hx.eigenvectorUnitary.2, Matrix.one_mul, Matrix.trace_diagonal,
    Complex.re_sum]
  rfl

theorem hilbertSchmidtSq_cfc {x : Matrix κ κ ℂ} (hx : x.IsHermitian) (g : ℝ → ℝ) :
    hilbertSchmidtSq (cfc g x) = ∑ k, g (hx.eigenvalues k) ^ 2 := by
  have hV := hx.eigenvectorUnitary.2
  rw [cfc_eq_conj hx, hilbertSchmidtSq_mul_unitary (U := star _)
    (conjTranspose_mem_unitaryGroup hV), hilbertSchmidtSq_unitary_mul hV,
    hilbertSchmidtSq_diagonal]
  simp [Complex.normSq_ofReal, sq]

theorem sum_sum_eigenbasisWeight_row_le {u : ι → Matrix κ κ ℂ}
    (hu : ∀ j, u j ∈ unitaryGroup κ ℂ) {x : Matrix κ κ ℂ} (hx : x.IsHermitian) (k : κ) :
    ∑ j, ∑ l, eigenbasisWeight hx u j k l ≤ 1 / (4 * Fintype.card κ) := by
  have hrow : ∀ j, ∑ l, eigenbasisWeight hx u j k l =
      1 / (4 * Fintype.card ι * Fintype.card κ) := fun j => by
    unfold eigenbasisWeight
    rw [← Finset.sum_div,
      sum_normSq_row (conj_mem_unitaryGroup hx.eigenvectorUnitary.2 (hu j))]
  simp only [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  by_cases h0 : (Fintype.card ι : ℝ) = 0
  · rw [h0, zero_mul]
    positivity
  · refine le_of_eq ?_
    rw [mul_one_div, show (4 : ℝ) * Fintype.card ι * Fintype.card κ =
      Fintype.card ι * (4 * Fintype.card κ) by ring, ← div_div, div_self h0]

theorem sum_sum_eigenbasisWeight_column_le {u : ι → Matrix κ κ ℂ}
    (hu : ∀ j, u j ∈ unitaryGroup κ ℂ) {x : Matrix κ κ ℂ} (hx : x.IsHermitian) (l : κ) :
    ∑ j, ∑ k, eigenbasisWeight hx u j k l ≤ 1 / (4 * Fintype.card κ) := by
  have hcol : ∀ j, ∑ k, eigenbasisWeight hx u j k l =
      1 / (4 * Fintype.card ι * Fintype.card κ) := fun j => by
    unfold eigenbasisWeight
    rw [← Finset.sum_div,
      sum_normSq_column (conj_mem_unitaryGroup hx.eigenvectorUnitary.2 (hu j))]
  simp only [hcol, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  by_cases h0 : (Fintype.card ι : ℝ) = 0
  · rw [h0, zero_mul]
    positivity
  · refine le_of_eq ?_
    rw [mul_one_div, show (4 : ℝ) * Fintype.card ι * Fintype.card κ =
      Fintype.card ι * (4 * Fintype.card κ) by ring, ← div_div, div_self h0]

theorem sum_eigenbasisWeight_mul_sq_add_le {u : ι → Matrix κ κ ℂ}
    (hu : ∀ j, u j ∈ unitaryGroup κ ℂ) {x : Matrix κ κ ℂ} (hx : x.IsHermitian) (f : κ → ℝ) :
    ∑ j, ∑ k, ∑ l, eigenbasisWeight hx u j k l * (f k + f l) ^ 2 ≤
      (∑ k, f k ^ 2) / Fintype.card κ := by
  have hw := eigenbasisWeight_nonneg hx u
  have h1 : ∑ j, ∑ k, ∑ l, eigenbasisWeight hx u j k l * f k ^ 2 ≤
      (∑ k, f k ^ 2) / (4 * Fintype.card κ) := by
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_le_sum fun k _ => ?_
    simp only [← Finset.sum_mul]
    rw [div_eq_mul_one_div, mul_comm (f k ^ 2)]
    exact mul_le_mul_of_nonneg_right (sum_sum_eigenbasisWeight_row_le hu hx k) (sq_nonneg _)
  have h2 : ∑ j, ∑ k, ∑ l, eigenbasisWeight hx u j k l * f l ^ 2 ≤
      (∑ l, f l ^ 2) / (4 * Fintype.card κ) := by
    have e : ∑ j, ∑ k, ∑ l, eigenbasisWeight hx u j k l * f l ^ 2 =
        ∑ l, ∑ j, ∑ k, eigenbasisWeight hx u j k l * f l ^ 2 := by
      refine (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans ?_
      exact Finset.sum_comm
    rw [e, Finset.sum_div]
    refine Finset.sum_le_sum fun l _ => ?_
    simp only [← Finset.sum_mul]
    rw [div_eq_mul_one_div, mul_comm (f l ^ 2)]
    exact mul_le_mul_of_nonneg_right (sum_sum_eigenbasisWeight_column_le hu hx l) (sq_nonneg _)
  calc ∑ j, ∑ k, ∑ l, eigenbasisWeight hx u j k l * (f k + f l) ^ 2
      ≤ ∑ j, ∑ k, ∑ l, (2 * (eigenbasisWeight hx u j k l * f k ^ 2) +
          2 * (eigenbasisWeight hx u j k l * f l ^ 2)) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => by
          have := hw j k l
          nlinarith [sq_nonneg (f k - f l), mul_nonneg this (sq_nonneg (f k - f l))]
    _ = 2 * ∑ j, ∑ k, ∑ l, eigenbasisWeight hx u j k l * f k ^ 2 +
          2 * ∑ j, ∑ k, ∑ l, eigenbasisWeight hx u j k l * f l ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 2 * ((∑ k, f k ^ 2) / (4 * Fintype.card κ)) +
          2 * ((∑ l, f l ^ 2) / (4 * Fintype.card κ)) := by gcongr
    _ = (∑ k, f k ^ 2) / Fintype.card κ := by
        by_cases h0 : (Fintype.card κ : ℝ) = 0
        · simp [h0]
        · field_simp
          ring

def ProjectionEnergyBound (u : ι → Matrix κ κ ℂ) (c : ℝ) : Prop :=
  ∀ q : Matrix κ κ ℂ, q.IsHermitian → q * q = q → 2 * q.trace.re ≤ Fintype.card κ →
    c * q.trace.re / Fintype.card κ ≤ commutatorEnergy u q

theorem sq_mul_sum_sq_le_commutatorEnergy_cfc {u : ι → Matrix κ κ ℂ}
    (hu : ∀ j, u j ∈ unitaryGroup κ ℂ) {c : ℝ} (hc : 0 ≤ c) (hq : ProjectionEnergyBound u c)
    {x : Matrix κ κ ℂ} (hx : x.IsHermitian) {g : ℝ → ℝ} (hg : ∀ t, 0 ≤ g t)
    (hcard : 2 * (Finset.univ.filter fun k => 0 < g (hx.eigenvalues k)).card ≤
      Fintype.card κ) :
    c ^ 2 * ((∑ k, g (hx.eigenvalues k) ^ 2) / Fintype.card κ) ≤
      commutatorEnergy u (cfc g x) := by
  set lam := hx.eigenvalues
  set f : κ → ℝ := fun k => g (lam k) with hfdef
  have hf0 : ∀ k, 0 ≤ f k := fun k => hg _
  set T := ∑ k, f k ^ 2 with hT
  have hfT : ∀ k, f k ^ 2 ≤ T := fun k =>
    Finset.single_le_sum (f := fun k => f k ^ 2) (fun l _ => sq_nonneg _) (Finset.mem_univ k)
  have hw := eigenbasisWeight_nonneg hx u
  set m : ℝ := (Fintype.card κ : ℝ) with hm
  have hpoint : ∀ s ∈ Set.Ioc (0 : ℝ) T, c / m * ∑ k, step (f k ^ 2) s ≤
      ∑ j, ∑ k, ∑ l, eigenbasisWeight hx u j k l * (step (f k ^ 2) s - step (f l ^ 2) s) ^ 2 := by
    intro s hs
    set h : ℝ → ℝ := fun t => step (g t ^ 2) s
    have hherm : (cfc h x).IsHermitian := cfc_predicate h x
    have hidem : cfc h x * cfc h x = cfc h x := cfc_mul_self_of_idempotent fun t => by
      show step (g t ^ 2) s * step (g t ^ 2) s = step (g t ^ 2) s
      unfold step
      split_ifs <;> norm_num
    have htr : (cfc h x).trace.re = ∑ k, step (f k ^ 2) s := trace_cfc hx h
    have hle : ∑ k, step (f k ^ 2) s ≤
        ((Finset.univ.filter fun k => 0 < g (hx.eigenvalues k)).card : ℝ) := by
      rw [← Finset.sum_boole]
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases h1 : s < f k ^ 2
      · have hpos : 0 < f k := by
          by_contra hneg
          have h0 : f k = 0 := le_antisymm (not_lt.mp hneg) (hf0 k)
          rw [h0] at h1
          norm_num at h1
          linarith [hs.1]
        rw [show step (f k ^ 2) s = 1 from ite_eq_left h1,
          ite_eq_left (show 0 < g (hx.eigenvalues k) from hpos)]
      · rw [show step (f k ^ 2) s = 0 from ite_eq_right h1]
        split_ifs <;> norm_num
    have h2tr : 2 * (cfc h x).trace.re ≤ Fintype.card κ := by
      rw [htr]
      have : (2 * (Finset.univ.filter fun k => 0 < g (hx.eigenvalues k)).card : ℝ) ≤
          Fintype.card κ := by exact_mod_cast hcard
      linarith
    have key := hq (cfc h x) hherm hidem h2tr
    rw [htr, commutatorEnergy_cfc hx h u] at key
    rw [div_mul_eq_mul_div]
    exact key
  have hint1 : IntegrableOn (fun s => c / m * ∑ k, step (f k ^ 2) s) (Set.Ioc 0 T) :=
    (integrable_finsetSum _ fun k _ => integrableOn_step (f k ^ 2) T).const_mul _
  have hpt := fun k l => integral_sq_step_sub (sq_nonneg (f k)) (sq_nonneg (f l)) (hfT k) (hfT l)
  have hl : ∀ j k, IntegrableOn (fun s => ∑ l, eigenbasisWeight hx u j k l *
      (step (f k ^ 2) s - step (f l ^ 2) s) ^ 2) (Set.Ioc 0 T) := fun j k =>
    integrable_finsetSum _ fun l _ => (hpt k l).1.const_mul _
  have hk : ∀ j, IntegrableOn (fun s => ∑ k, ∑ l, eigenbasisWeight hx u j k l *
      (step (f k ^ 2) s - step (f l ^ 2) s) ^ 2) (Set.Ioc 0 T) := fun j =>
    integrable_finsetSum _ fun k _ => hl j k
  have hint2 : IntegrableOn (fun s => ∑ j, ∑ k, ∑ l, eigenbasisWeight hx u j k l *
      (step (f k ^ 2) s - step (f l ^ 2) s) ^ 2) (Set.Ioc 0 T) :=
    integrable_finsetSum _ fun j _ => hk j
  have hmono := setIntegral_mono_on hint1 hint2 measurableSet_Ioc hpoint
  have hL : ∫ s in Set.Ioc 0 T, c / m * ∑ k, step (f k ^ 2) s = c / m * T := by
    rw [integral_const_mul, integral_finsetSum _ fun k _ => integrableOn_step (f k ^ 2) T]
    congr 1
    exact Finset.sum_congr rfl fun k _ => integral_step (sq_nonneg _) (hfT k)
  have hR : ∫ s in Set.Ioc 0 T, ∑ j, ∑ k, ∑ l, eigenbasisWeight hx u j k l *
      (step (f k ^ 2) s - step (f l ^ 2) s) ^ 2 =
        ∑ j, ∑ k, ∑ l, eigenbasisWeight hx u j k l * |f k ^ 2 - f l ^ 2| := by
    rw [integral_finsetSum _ fun j _ => hk j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun k _ => hl j k]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun l _ => (hpt k l).1.const_mul _]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_const_mul, (hpt k l).2]
  rw [hL, hR] at hmono
  have hfac : ∀ k l, |f k ^ 2 - f l ^ 2| = |f k - f l| * (f k + f l) := fun k l => by
    rw [show f k ^ 2 - f l ^ 2 = (f k - f l) * (f k + f l) by ring, abs_mul,
      abs_of_nonneg (add_nonneg (hf0 k) (hf0 l))]
  simp only [hfac] at hmono
  have hcs := sum_mul_mul_le_sqrt_mul_sqrt (α := ι × κ × κ)
    (fun p => eigenbasisWeight hx u p.1 p.2.1 p.2.2) (fun p => |f p.2.1 - f p.2.2|)
    (fun p => f p.2.1 + f p.2.2) (fun p => hw _ _ _)
  simp only [Fintype.sum_prod_type, sq_abs] at hcs
  have hE : ∑ j, ∑ k, ∑ l, eigenbasisWeight hx u j k l * (f k - f l) ^ 2 =
      commutatorEnergy u (cfc g x) := (commutatorEnergy_cfc hx g u).symm
  rw [hE] at hcs
  have hS := sum_eigenbasisWeight_mul_sq_add_le hu hx f
  have hE0 : 0 ≤ commutatorEnergy u (cfc g x) := by
    rw [← hE]
    exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => Finset.sum_nonneg
      fun l _ => mul_nonneg (hw j k l) (sq_nonneg _)
  have hTm : 0 ≤ T / m := div_nonneg (Finset.sum_nonneg fun k _ => sq_nonneg _) (by positivity)
  refine sq_mul_le_of_mul_le_sqrt_mul_sqrt hc hTm hE0 ?_
  calc c * (T / m) = c / m * T := by ring
    _ ≤ _ := hmono
    _ ≤ _ := hcs
    _ ≤ Real.sqrt (commutatorEnergy u (cfc g x)) * Real.sqrt (T / m) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hS) (Real.sqrt_nonneg _)

omit [DecidableEq κ] in
theorem sum_sq_sub_mean_le_sum_sq_sub (lam : κ → ℝ) (t : ℝ) :
    ∑ k, (lam k - (∑ l, lam l) / Fintype.card κ) ^ 2 ≤ ∑ k, (lam k - t) ^ 2 := by
  set μ := (∑ l, lam l) / Fintype.card κ
  have hsum : ∑ k, (lam k - μ) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    by_cases h0 : (Fintype.card κ : ℝ) = 0
    · have : IsEmpty κ := Fintype.card_eq_zero_iff.mp (by exact_mod_cast h0)
      simp
    · simp only [μ]
      rw [mul_div_assoc', mul_div_cancel_left₀ _ h0, sub_self]
  have e : ∀ k, (lam k - t) ^ 2 = (lam k - μ) ^ 2 + 2 * (μ - t) * (lam k - μ) + (μ - t) ^ 2 :=
    fun k => by ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_zero, add_zero]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => sq_nonneg _)

theorem sq_mul_sum_sq_sub_mean_le_commutatorEnergy {u : ι → Matrix κ κ ℂ}
    (hu : ∀ j, u j ∈ unitaryGroup κ ℂ) {c : ℝ} (hc : 0 ≤ c) (hq : ProjectionEnergyBound u c)
    {x : Matrix κ κ ℂ} (hx : x.IsHermitian) :
    c ^ 2 * ((∑ k, (hx.eigenvalues k - (∑ l, hx.eigenvalues l) / Fintype.card κ) ^ 2) /
      Fintype.card κ) ≤ commutatorEnergy u x := by
  set lam := hx.eigenvalues
  obtain ⟨t, ht1, ht2⟩ := exists_median lam
  set gp : ℝ → ℝ := fun s => max (s - t) 0
  set gn : ℝ → ℝ := fun s => max (t - s) 0
  have hp := sq_mul_sum_sq_le_commutatorEnergy_cfc hu hc hq hx (g := gp)
    (fun s => le_max_right _ _)
    (le_trans (Nat.mul_le_mul_left 2 (Finset.card_le_card fun k hk => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, gp] at hk ⊢
      exact sub_pos.mp ((lt_max_iff.mp hk).resolve_right (lt_irrefl 0)))) ht1)
  have hn := sq_mul_sum_sq_le_commutatorEnergy_cfc hu hc hq hx (g := gn)
    (fun s => le_max_right _ _)
    (le_trans (Nat.mul_le_mul_left 2 (Finset.card_le_card fun k hk => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, gn] at hk ⊢
      exact sub_pos.mp ((lt_max_iff.mp hk).resolve_right (lt_irrefl 0)))) ht2)
  have hsplit : commutatorEnergy u (cfc gp x) + commutatorEnergy u (cfc gn x) ≤
      commutatorEnergy u x := by
    rw [commutatorEnergy_cfc hx gp u, commutatorEnergy_cfc hx gn u,
      commutatorEnergy_eq_sum hx u, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (eigenbasisWeight_nonneg _ _ _ _ _)
    have h := sq_pos_part_add_sq_neg_part_le (lam k - t) (lam l - t)
    simp only [gp, gn, neg_sub] at h ⊢
    rw [show lam k - t - (lam l - t) = lam k - lam l by ring] at h
    exact h
  have hsq : ∑ k, (lam k - t) ^ 2 = ∑ k, gp (lam k) ^ 2 + ∑ k, gn (lam k) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [gp, gn]
    rw [← sq_pos_part_add_sq_neg_part (lam k - t), neg_sub]
  have hmean := sum_sq_sub_mean_le_sum_sq_sub lam t
  have hm : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  calc c ^ 2 * ((∑ k, (lam k - (∑ l, lam l) / Fintype.card κ) ^ 2) / Fintype.card κ)
      ≤ c ^ 2 * ((∑ k, (lam k - t) ^ 2) / Fintype.card κ) := by gcongr
    _ = c ^ 2 * ((∑ k, gp (lam k) ^ 2) / Fintype.card κ) +
          c ^ 2 * ((∑ k, gn (lam k) ^ 2) / Fintype.card κ) := by
        rw [hsq]
        ring
    _ ≤ commutatorEnergy u (cfc gp x) + commutatorEnergy u (cfc gn x) := add_le_add hp hn
    _ ≤ commutatorEnergy u x := hsplit

end B0191.Spectral
