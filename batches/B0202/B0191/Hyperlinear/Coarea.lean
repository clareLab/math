module

public import B0191.Hyperlinear.Lipschitz
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

namespace B0191.Spectral

open Matrix MeasureTheory
open scoped ComplexOrder

theorem sum_mul_abs_le_sqrt_mul_sqrt {α : Type*} [Fintype α] (w m e : α → ℝ)
    (hw : ∀ p, 0 ≤ w p) (hm0 : ∀ p, 0 ≤ m p) (hm1 : ∀ p, m p ≤ 1) :
    ∑ p, w p * (m p * |e p|) ≤
      Real.sqrt (∑ p, w p * m p) * Real.sqrt (∑ p, w p * e p ^ 2) := by
  have hwm : ∀ p, 0 ≤ w p * m p := fun p => mul_nonneg (hw p) (hm0 p)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p => Real.sqrt (w p * m p))
    (fun p => Real.sqrt (w p * m p) * |e p|)
  have h1 : ∀ p, Real.sqrt (w p * m p) * (Real.sqrt (w p * m p) * |e p|) =
      w p * (m p * |e p|) := fun p => by
    rw [← mul_assoc, Real.mul_self_sqrt (hwm p), mul_assoc]
  have h2 : ∀ p, Real.sqrt (w p * m p) ^ 2 = w p * m p := fun p => Real.sq_sqrt (hwm p)
  have h3 : ∀ p, (Real.sqrt (w p * m p) * |e p|) ^ 2 ≤ w p * e p ^ 2 := fun p => by
    rw [mul_pow, h2, sq_abs]
    calc w p * m p * e p ^ 2 ≤ w p * 1 * e p ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hm1 p) (hw p)) (sq_nonneg _)
      _ = w p * e p ^ 2 := by ring
  simp only [h1, h2] at hcs
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun p _ => hwm p)]
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  exact hcs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => h3 p)
    (Finset.sum_nonneg fun p _ => hwm p))

theorem indicator_Ici_apply (s t : ℝ) :
    (Set.Ici s).indicator (1 : ℝ → ℝ) t = if s ≤ t then 1 else 0 := by
  simp [Set.indicator_apply]

theorem indicator_Ici_nonneg (s t : ℝ) : 0 ≤ (Set.Ici s).indicator (1 : ℝ → ℝ) t := by
  rw [indicator_Ici_apply]
  split_ifs <;> norm_num

theorem indicator_Ici_le_one (s t : ℝ) : (Set.Ici s).indicator (1 : ℝ → ℝ) t ≤ 1 := by
  rw [indicator_Ici_apply]
  split_ifs <;> norm_num

theorem sq_indicator_sub_of_le {x y : ℝ} (hxy : x ≤ y) (s : ℝ) :
    ((Set.Ici s).indicator (1 : ℝ → ℝ) x - (Set.Ici s).indicator 1 y) ^ 2 =
      (Set.Ioc x y).indicator 1 s := by
  rw [indicator_Ici_apply, indicator_Ici_apply, Set.indicator_apply]
  simp only [Set.mem_Ioc, Pi.one_apply]
  by_cases h1 : s ≤ x
  · rw [ite_eq_left h1, ite_eq_left (h1.trans hxy),
      ite_eq_right (fun h => absurd h.1 (not_lt.mpr h1))]
    norm_num
  · by_cases h2 : s ≤ y
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left ⟨lt_of_not_ge h1, h2⟩]
      norm_num
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (fun h => h2 h.2)]
      norm_num

theorem integral_sq_indicator_sub_le (a b x y : ℝ) :
    IntegrableOn (fun s => ((Set.Ici s).indicator (1 : ℝ → ℝ) x -
        (Set.Ici s).indicator 1 y) ^ 2) (Set.Ioc a b) ∧
      ∫ s in Set.Ioc a b, ((Set.Ici s).indicator (1 : ℝ → ℝ) x -
        (Set.Ici s).indicator 1 y) ^ 2 ≤ (Set.Ici a).indicator 1 (max x y) * |x - y| := by
  wlog hxy : x ≤ y generalizing x y
  · have h := this y x (le_of_not_ge hxy)
    have e1 : (fun s => ((Set.Ici s).indicator (1 : ℝ → ℝ) x -
        (Set.Ici s).indicator 1 y) ^ 2) =
        fun s => ((Set.Ici s).indicator (1 : ℝ → ℝ) y - (Set.Ici s).indicator 1 x) ^ 2 :=
      funext fun s => by ring
    rw [e1, max_comm, abs_sub_comm]
    exact h
  have e : (fun s => ((Set.Ici s).indicator (1 : ℝ → ℝ) x -
      (Set.Ici s).indicator 1 y) ^ 2) = (Set.Ioc x y).indicator 1 :=
    funext (sq_indicator_sub_of_le hxy)
  rw [e]
  refine ⟨(integrable_const (1 : ℝ)).indicator measurableSet_Ioc, ?_⟩
  rw [integral_indicator_one measurableSet_Ioc, Measure.real,
    Measure.restrict_apply measurableSet_Ioc, max_eq_right hxy, indicator_Ici_apply]
  split_ifs with h
  · rw [one_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
    calc (volume (Set.Ioc x y ∩ Set.Ioc a b)).toReal ≤ (volume (Set.Ioc x y)).toReal :=
          ENNReal.toReal_mono (by simp [Real.volume_Ioc]) (measure_mono Set.inter_subset_left)
      _ = y - x := by rw [Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hxy)]
  · have hy : y < a := lt_of_not_ge h
    have h0 : Set.Ioc x y ∩ Set.Ioc a b = ∅ := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨_, h1⟩, h2, _⟩
      linarith
    rw [h0]
    simp

section Energy

variable {ι n : Type*} [Fintype ι] [Fintype n]

noncomputable def commutatorEnergy (u : ι → Matrix n n ℂ) (x : Matrix n n ℂ) : ℝ :=
  (∑ j, hilbertSchmidtSq (u j * x - x * u j)) / (4 * Fintype.card ι * Fintype.card n)

variable [DecidableEq n]

theorem commutator_conj_eq {V : Matrix n n ℂ} (hV : V ∈ unitaryGroup n ℂ) (u D : Matrix n n ℂ) :
    u * (V * D * star V) - V * D * star V * u =
      V * (star V * u * V * D - D * (star V * u * V)) * star V := by
  have h1 : V * star V = 1 := mem_unitaryGroup_iff.mp hV
  have h2 : ∀ X : Matrix n n ℂ, X * V * star V = X := fun X => by
    rw [Matrix.mul_assoc, h1, Matrix.mul_one]
  simp only [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, h1, h2, Matrix.one_mul]

theorem hilbertSchmidtSq_mul_diagonal_sub (W : Matrix n n ℂ) (c : n → ℝ) :
    hilbertSchmidtSq (W * diagonal (fun i => (c i : ℂ)) - diagonal (fun i => (c i : ℂ)) * W) =
      ∑ k, ∑ l, Complex.normSq (W k l) * (c k - c l) ^ 2 := by
  unfold hilbertSchmidtSq
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.sub_apply, mul_diagonal, diagonal_mul,
    show W k l * (c l : ℂ) - (c k : ℂ) * W k l = W k l * ((c l - c k : ℝ) : ℂ) by
      push_cast; ring, Complex.normSq_mul, Complex.normSq_ofReal]
  ring

theorem hilbertSchmidtSq_commutator_cfc {x : Matrix n n ℂ} (hx : x.IsHermitian) (g : ℝ → ℝ)
    (u : Matrix n n ℂ) :
    hilbertSchmidtSq (u * cfc g x - cfc g x * u) =
      ∑ k, ∑ l, Complex.normSq ((star (hx.eigenvectorUnitary : Matrix n n ℂ) * u *
        hx.eigenvectorUnitary) k l) * (g (hx.eigenvalues k) - g (hx.eigenvalues l)) ^ 2 := by
  have hV := hx.eigenvectorUnitary.2
  have gx : cfc g x = (hx.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun i => ((g (hx.eigenvalues i) : ℝ) : ℂ)) *
        star (hx.eigenvectorUnitary : Matrix n n ℂ) := by
    rw [hx.cfc_eq]
    rfl
  rw [gx, commutator_conj_eq hV, hilbertSchmidtSq_mul_unitary (U := star _)
    (conjTranspose_mem_unitaryGroup hV), hilbertSchmidtSq_unitary_mul hV,
    hilbertSchmidtSq_mul_diagonal_sub]

noncomputable def eigenbasisWeight {x : Matrix n n ℂ} (hx : x.IsHermitian)
    (u : ι → Matrix n n ℂ) (j : ι) (k l : n) : ℝ :=
  Complex.normSq ((star (hx.eigenvectorUnitary : Matrix n n ℂ) * u j *
    hx.eigenvectorUnitary) k l) / (4 * Fintype.card ι * Fintype.card n)

theorem eigenbasisWeight_nonneg {x : Matrix n n ℂ} (hx : x.IsHermitian) (u : ι → Matrix n n ℂ)
    (j : ι) (k l : n) : 0 ≤ eigenbasisWeight hx u j k l :=
  div_nonneg (Complex.normSq_nonneg _) (by positivity)

theorem commutatorEnergy_cfc {x : Matrix n n ℂ} (hx : x.IsHermitian) (g : ℝ → ℝ)
    (u : ι → Matrix n n ℂ) :
    commutatorEnergy u (cfc g x) = ∑ j, ∑ k, ∑ l,
      eigenbasisWeight hx u j k l * (g (hx.eigenvalues k) - g (hx.eigenvalues l)) ^ 2 := by
  unfold commutatorEnergy eigenbasisWeight
  simp only [hilbertSchmidtSq_commutator_cfc hx, Finset.sum_div, div_mul_eq_mul_div]

theorem commutatorEnergy_eq_sum {x : Matrix n n ℂ} (hx : x.IsHermitian)
    (u : ι → Matrix n n ℂ) :
    commutatorEnergy u x = ∑ j, ∑ k, ∑ l,
      eigenbasisWeight hx u j k l * (hx.eigenvalues k - hx.eigenvalues l) ^ 2 := by
  have h := commutatorEnergy_cfc hx (fun t => t) u
  rwa [cfc_id' ℝ x hx.isSelfAdjoint] at h

theorem sum_normSq_row {W : Matrix n n ℂ} (hW : W ∈ unitaryGroup n ℂ) (k : n) :
    ∑ l, Complex.normSq (W k l) = 1 := by
  have h := congrFun (congrFun (mem_unitaryGroup_iff.mp hW) k) k
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  simp only [Matrix.star_apply, Complex.star_def, Complex.mul_conj] at h
  exact_mod_cast h

theorem sum_normSq_column {W : Matrix n n ℂ} (hW : W ∈ unitaryGroup n ℂ) (l : n) :
    ∑ k, Complex.normSq (W k l) = 1 := by
  have h := congrFun (congrFun (mem_unitaryGroup_iff'.mp hW) l) l
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  simp only [Matrix.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self] at h
  exact_mod_cast h

theorem conj_mem_unitaryGroup {V u : Matrix n n ℂ} (hV : V ∈ unitaryGroup n ℂ)
    (hu : u ∈ unitaryGroup n ℂ) : star V * u * V ∈ unitaryGroup n ℂ :=
  Submonoid.mul_mem _ (Submonoid.mul_mem _ (Unitary.star_mem hV) hu) hV

theorem sum_normSq_mul_add {W : Matrix n n ℂ} (hW : W ∈ unitaryGroup n ℂ) (χ : n → ℝ) :
    ∑ k, ∑ l, Complex.normSq (W k l) * (χ k + χ l) = 2 * ∑ k, χ k := by
  simp only [mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun k l => Complex.normSq (W k l) * χ l)]
  simp only [← Finset.sum_mul, sum_normSq_row hW, sum_normSq_column hW, one_mul]
  ring

theorem sum_eigenbasisWeight_le {u : ι → Matrix n n ℂ} (hu : ∀ j, u j ∈ unitaryGroup n ℂ)
    {x : Matrix n n ℂ} (hx : x.IsHermitian) :
    ∑ j, ∑ k, ∑ l, eigenbasisWeight hx u j k l ≤ 1 / 4 := by
  have hrow : ∀ j k, ∑ l, eigenbasisWeight hx u j k l =
      1 / (4 * Fintype.card ι * Fintype.card n) := fun j k => by
    unfold eigenbasisWeight
    rw [← Finset.sum_div,
      sum_normSq_row (conj_mem_unitaryGroup hx.eigenvectorUnitary.2 (hu j))]
  simp only [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  by_cases h0 : (Fintype.card ι : ℝ) * Fintype.card n = 0
  · rw [show (4 : ℝ) * Fintype.card ι * Fintype.card n =
      4 * ((Fintype.card ι : ℝ) * Fintype.card n) by ring, h0]
    norm_num
  · rw [show (Fintype.card ι : ℝ) * (Fintype.card n * (1 / (4 * Fintype.card ι *
      Fintype.card n))) = Fintype.card ι * Fintype.card n /
        (4 * (Fintype.card ι * Fintype.card n)) by ring, div_mul_cancel_right₀ h0]
    norm_num

theorem sum_eigenbasisWeight_mul_indicator_le {u : ι → Matrix n n ℂ}
    (hu : ∀ j, u j ∈ unitaryGroup n ℂ) {x : Matrix n n ℂ} (hx : x.PosSemidef) {a : ℝ}
    (ha : 0 < a) :
    ∑ j, ∑ k, ∑ l, eigenbasisWeight hx.1 u j k l *
      (Set.Ici a).indicator 1 (max (hx.1.eigenvalues k) (hx.1.eigenvalues l)) ≤
        x.trace.re / Fintype.card n / (2 * a) := by
  set lam := hx.1.eigenvalues
  set χ : n → ℝ := fun k => (Set.Ici a).indicator 1 (lam k)
  have hmax : ∀ k l, (Set.Ici a).indicator (1 : ℝ → ℝ) (max (lam k) (lam l)) ≤ χ k + χ l :=
    fun k l => by
      simp only [χ, indicator_Ici_apply, le_max_iff]
      split_ifs with h1 h2 h3 <;> first | (exfalso; tauto) | norm_num
  have hpair : ∀ j, ∑ k, ∑ l, eigenbasisWeight hx.1 u j k l * (χ k + χ l) =
      2 * (∑ k, χ k) / (4 * Fintype.card ι * Fintype.card n) := fun j => by
    unfold eigenbasisWeight
    simp only [div_mul_eq_mul_div, ← Finset.sum_div]
    rw [sum_normSq_mul_add (conj_mem_unitaryGroup hx.1.eigenvectorUnitary.2 (hu j))]
  have htrace : x.trace.re = ∑ k, lam k := by
    rw [hx.1.trace_eq_sum_eigenvalues, Complex.re_sum]
    rfl
  have hχ : ∑ k, χ k ≤ x.trace.re / a := by
    rw [htrace, Finset.sum_div]
    refine Finset.sum_le_sum fun k _ => ?_
    simp only [χ, indicator_Ici_apply]
    have h0 : 0 ≤ lam k := hx.eigenvalues_nonneg k
    split_ifs with h
    · rw [le_div_iff₀ ha, one_mul]
      exact h
    · exact div_nonneg h0 ha.le
  have htr : 0 ≤ x.trace.re := by
    rw [htrace]
    exact Finset.sum_nonneg fun k _ => hx.eigenvalues_nonneg k
  calc ∑ j, ∑ k, ∑ l, eigenbasisWeight hx.1 u j k l *
        (Set.Ici a).indicator 1 (max (lam k) (lam l))
      ≤ ∑ j, ∑ k, ∑ l, eigenbasisWeight hx.1 u j k l * (χ k + χ l) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ =>
          mul_le_mul_of_nonneg_left (hmax k l) (eigenbasisWeight_nonneg _ _ _ _ _)
    _ = Fintype.card ι * (2 * (∑ k, χ k) / (4 * Fintype.card ι * Fintype.card n)) := by
        simp only [hpair, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ x.trace.re / Fintype.card n / (2 * a) := by
        by_cases hι : (Fintype.card ι : ℝ) = 0
        · rw [hι, zero_mul]
          positivity
        · have e : (Fintype.card ι : ℝ) * (2 * (∑ k, χ k) /
              (4 * Fintype.card ι * Fintype.card n)) = (∑ k, χ k) / Fintype.card n / 2 := by
            by_cases hd : (Fintype.card n : ℝ) = 0
            · simp [hd]
            · field_simp
              ring
          rw [e]
          calc (∑ k, χ k) / Fintype.card n / 2 ≤ x.trace.re / a / Fintype.card n / 2 := by
                gcongr
            _ = x.trace.re / Fintype.card n / (2 * a) := by ring

theorem integral_commutatorEnergy_cfc_indicator_le_sum (u : ι → Matrix n n ℂ)
    {x : Matrix n n ℂ} (hx : x.IsHermitian) (a b : ℝ) :
    IntegrableOn (fun s => commutatorEnergy u (cfc ((Set.Ici s).indicator 1) x))
        (Set.Ioc a b) ∧
      ∫ s in Set.Ioc a b, commutatorEnergy u (cfc ((Set.Ici s).indicator 1) x) ≤
        ∑ j, ∑ k, ∑ l, eigenbasisWeight hx u j k l *
          ((Set.Ici a).indicator 1 (max (hx.eigenvalues k) (hx.eigenvalues l)) *
            |hx.eigenvalues k - hx.eigenvalues l|) := by
  have hf : (fun s => commutatorEnergy u (cfc ((Set.Ici s).indicator 1) x)) =
      fun s => ∑ j, ∑ k, ∑ l, eigenbasisWeight hx u j k l *
        ((Set.Ici s).indicator (1 : ℝ → ℝ) (hx.eigenvalues k) -
          (Set.Ici s).indicator 1 (hx.eigenvalues l)) ^ 2 :=
    funext fun s => commutatorEnergy_cfc hx _ u
  rw [hf]
  have hpt := fun k l => integral_sq_indicator_sub_le a b (hx.eigenvalues k) (hx.eigenvalues l)
  have hl : ∀ j k, IntegrableOn (fun s => ∑ l, eigenbasisWeight hx u j k l *
      ((Set.Ici s).indicator (1 : ℝ → ℝ) (hx.eigenvalues k) -
        (Set.Ici s).indicator 1 (hx.eigenvalues l)) ^ 2) (Set.Ioc a b) := fun j k =>
    integrable_finsetSum _ fun l _ => (hpt k l).1.const_mul _
  have hk : ∀ j, IntegrableOn (fun s => ∑ k, ∑ l, eigenbasisWeight hx u j k l *
      ((Set.Ici s).indicator (1 : ℝ → ℝ) (hx.eigenvalues k) -
        (Set.Ici s).indicator 1 (hx.eigenvalues l)) ^ 2) (Set.Ioc a b) := fun j =>
    integrable_finsetSum _ fun k _ => hl j k
  refine ⟨integrable_finsetSum _ fun j _ => hk j, ?_⟩
  rw [integral_finsetSum _ fun j _ => hk j]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [integral_finsetSum _ fun k _ => hl j k]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [integral_finsetSum _ fun l _ => (hpt k l).1.const_mul _]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hpt k l).2 (eigenbasisWeight_nonneg _ _ _ _ _)

theorem integral_commutatorEnergy_cfc_indicator_le {u : ι → Matrix n n ℂ}
    (hu : ∀ j, u j ∈ unitaryGroup n ℂ) {x : Matrix n n ℂ} (hx : x.IsHermitian) (a b : ℝ) :
    IntegrableOn (fun s => commutatorEnergy u (cfc ((Set.Ici s).indicator 1) x))
        (Set.Ioc a b) ∧
      ∫ s in Set.Ioc a b, commutatorEnergy u (cfc ((Set.Ici s).indicator 1) x) ≤
        Real.sqrt (commutatorEnergy u x) / 2 := by
  obtain ⟨hint, hle⟩ := integral_commutatorEnergy_cfc_indicator_le_sum u hx a b
  refine ⟨hint, hle.trans ?_⟩
  have hcs := sum_mul_abs_le_sqrt_mul_sqrt (α := ι × n × n)
    (fun p => eigenbasisWeight hx u p.1 p.2.1 p.2.2)
    (fun p => (Set.Ici a).indicator 1 (max (hx.eigenvalues p.2.1) (hx.eigenvalues p.2.2)))
    (fun p => hx.eigenvalues p.2.1 - hx.eigenvalues p.2.2)
    (fun p => eigenbasisWeight_nonneg _ _ _ _ _) (fun p => indicator_Ici_nonneg _ _)
    (fun p => indicator_Ici_le_one _ _)
  simp only [Fintype.sum_prod_type] at hcs
  refine hcs.trans ?_
  rw [← commutatorEnergy_eq_sum hx u]
  have hm : ∑ j, ∑ k, ∑ l, eigenbasisWeight hx u j k l *
      (Set.Ici a).indicator 1 (max (hx.eigenvalues k) (hx.eigenvalues l)) ≤ 1 / 4 :=
    (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ =>
      (mul_le_of_le_one_right (eigenbasisWeight_nonneg _ _ _ _ _)
        (indicator_Ici_le_one _ _))).trans (sum_eigenbasisWeight_le hu hx)
  have hs : Real.sqrt (∑ j, ∑ k, ∑ l, eigenbasisWeight hx u j k l *
      (Set.Ici a).indicator 1 (max (hx.eigenvalues k) (hx.eigenvalues l))) ≤ 2⁻¹ := by
    calc Real.sqrt _ ≤ Real.sqrt (1 / 4) := Real.sqrt_le_sqrt hm
      _ = 2⁻¹ := by
          rw [show (1 / 4 : ℝ) = 2⁻¹ ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  calc _ ≤ 2⁻¹ * Real.sqrt (commutatorEnergy u x) :=
        mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)
    _ = Real.sqrt (commutatorEnergy u x) / 2 := by ring

theorem exists_le_of_integral_le {f : ℝ → ℝ} {a b C : ℝ} (hab : a < b)
    (hf : IntegrableOn f (Set.Ioc a b)) (hC : ∫ s in Set.Ioc a b, f s ≤ C) :
    ∃ s ∈ Set.Ioc a b, f s ≤ C / (b - a) := by
  have hvol : volume (Set.Ioc a b) = ENNReal.ofReal (b - a) := Real.volume_Ioc
  obtain ⟨s, hs, hfs⟩ := exists_le_setAverage (by rw [hvol]; simpa using hab)
    (by rw [hvol]; exact ENNReal.ofReal_ne_top) hf
  refine ⟨s, hs, hfs.trans ?_⟩
  rw [setAverage_eq, smul_eq_mul, Measure.real, hvol, ENNReal.toReal_ofReal (by linarith),
    div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hC (inv_nonneg.mpr (by linarith))

theorem exists_commutatorEnergy_cfc_indicator_le {u : ι → Matrix n n ℂ}
    (hu : ∀ j, u j ∈ unitaryGroup n ℂ) {x : Matrix n n ℂ} (hx : x.IsHermitian) {a b : ℝ}
    (hab : a < b) :
    ∃ s ∈ Set.Ioc a b, commutatorEnergy u (cfc ((Set.Ici s).indicator 1) x) ≤
      Real.sqrt (commutatorEnergy u x) / (2 * (b - a)) := by
  obtain ⟨hint, hle⟩ := integral_commutatorEnergy_cfc_indicator_le hu hx a b
  obtain ⟨s, hs, h⟩ := exists_le_of_integral_le hab hint hle
  exact ⟨s, hs, h.trans_eq (by rw [div_div])⟩

theorem exists_sum_commutatorEnergy_cfc_indicator_le {κ : Type*} [Fintype κ]
    {u : ι → Matrix n n ℂ} (hu : ∀ j, u j ∈ unitaryGroup n ℂ) {x : κ → Matrix n n ℂ}
    (hx : ∀ i, (x i).PosSemidef) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ s ∈ Set.Ioc a b, ∑ i, commutatorEnergy u (cfc ((Set.Ici s).indicator 1) (x i)) ≤
      Real.sqrt ((∑ i, (x i).trace.re) / Fintype.card n / (2 * a) *
        ∑ i, commutatorEnergy u (x i)) / (b - a) := by
  have hcore := fun i => integral_commutatorEnergy_cfc_indicator_le_sum u (hx i).1 a b
  have hint : IntegrableOn (fun s => ∑ i, commutatorEnergy u
      (cfc ((Set.Ici s).indicator 1) (x i))) (Set.Ioc a b) :=
    integrable_finsetSum _ fun i _ => (hcore i).1
  refine exists_le_of_integral_le hab hint ?_
  rw [integral_finsetSum _ fun i _ => (hcore i).1]
  refine (Finset.sum_le_sum fun i _ => (hcore i).2).trans ?_
  have hcs := sum_mul_abs_le_sqrt_mul_sqrt (α := κ × ι × n × n)
    (fun p => eigenbasisWeight (hx p.1).1 u p.2.1 p.2.2.1 p.2.2.2)
    (fun p => (Set.Ici a).indicator 1 (max ((hx p.1).1.eigenvalues p.2.2.1)
      ((hx p.1).1.eigenvalues p.2.2.2)))
    (fun p => (hx p.1).1.eigenvalues p.2.2.1 - (hx p.1).1.eigenvalues p.2.2.2)
    (fun p => eigenbasisWeight_nonneg _ _ _ _ _) (fun p => indicator_Ici_nonneg _ _)
    (fun p => indicator_Ici_le_one _ _)
  simp only [Fintype.sum_prod_type] at hcs
  refine hcs.trans ?_
  have hE : ∀ i, ∑ j, ∑ k, ∑ l, eigenbasisWeight (hx i).1 u j k l *
      ((hx i).1.eigenvalues k - (hx i).1.eigenvalues l) ^ 2 = commutatorEnergy u (x i) :=
    fun i => (commutatorEnergy_eq_sum (hx i).1 u).symm
  have hE0 : 0 ≤ ∑ i, commutatorEnergy u (x i) := Finset.sum_nonneg fun i _ => by
    rw [commutatorEnergy_eq_sum (hx i).1]
    exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => Finset.sum_nonneg
      fun l _ => mul_nonneg (eigenbasisWeight_nonneg _ _ _ _ _) (sq_nonneg _)
  simp only [hE]
  rw [Real.sqrt_mul' _ hE0]
  refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
  rw [Finset.sum_div, Finset.sum_div]
  exact Finset.sum_le_sum fun i _ => sum_eigenbasisWeight_mul_indicator_le hu (hx i) ha

end Energy

end B0191.Spectral
