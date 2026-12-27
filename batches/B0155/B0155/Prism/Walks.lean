module

public import B0155.Prism.Graph
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

namespace B0155

open Matrix Finset

noncomputable section

theorem sum_prod_apply {k : ℕ} {β : Type} [Fintype β] [DecidableEq β] (f : Fin k → β → ℝ) :
    ∑ y : Fin k → β, ∏ ν, f ν (y ν) = ∏ ν, ∑ b, f ν b := by
  rw [Finset.prod_univ_sum (fun _ => (Finset.univ : Finset β)) f, Fintype.piFinset_univ]

theorem prod_ite_eq_one {k : ℕ} (μ : Fin k) (g : Fin k → ℝ) :
    ∏ ν, (if ν = μ then g ν else 1) = g μ := by
  rw [Finset.prod_ite_eq']
  simp

theorem prod_ite_eq_mul_pow {k : ℕ} (μ : Fin k) (a b : ℝ) :
    ∏ ν, (if ν = μ then a else b) = a * b ^ (k - 1) := by
  rw [← Finset.mul_prod_erase _ _ (mem_univ μ), ite_eq_left rfl]
  congr 1
  rw [Finset.prod_congr rfl fun ν hν => ite_eq_right (Finset.ne_of_mem_erase hν), Finset.prod_const,
    Finset.card_erase_of_mem (mem_univ μ), Finset.card_univ, Fintype.card_fin]

theorem sum_sq_prod_sub {k : ℕ} (φ σ : Fin k → Fin 6 → ℝ) (u A : ℝ)
    (h1 : ∀ ν, ∑ b, φ ν b = 6) (h2 : ∀ ν, ∑ b, φ ν b ^ 2 = 6 * (1 + A))
    (h3 : ∀ ν, ∑ b, φ ν b * σ ν b = 6 * u) (h4 : ∀ ν, ∑ b, σ ν b = 0)
    (h5 : ∀ ν b, σ ν b ^ 2 = 1) :
    ∑ y : Fin k → Fin 6, (∏ ν, φ ν (y ν) - 1 - u * ∑ ν, σ ν (y ν)) ^ 2 =
      6 ^ k * ((1 + A) ^ k - 1 - k * u ^ 2) := by
  have hcard : ∑ _y : Fin k → Fin 6, (1 : ℝ) = 6 ^ k := by
    simp [Finset.card_univ]
  have eF2 : ∑ y : Fin k → Fin 6, (∏ ν, φ ν (y ν)) ^ 2 = (6 * (1 + A)) ^ k := by
    simp only [← Finset.prod_pow]
    rw [sum_prod_apply (fun ν b => φ ν b ^ 2)]
    simp [h2]
  have eF : ∑ y : Fin k → Fin 6, ∏ ν, φ ν (y ν) = 6 ^ k := by
    rw [sum_prod_apply]
    simp [h1]
  have eFS : ∑ y : Fin k → Fin 6, (∏ ν, φ ν (y ν)) * ∑ ν, σ ν (y ν) = k * u * 6 ^ k := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hμ : ∀ μ : Fin k, ∑ y : Fin k → Fin 6, (∏ ν, φ ν (y ν)) * σ μ (y μ) =
        6 * u * 6 ^ (k - 1) := by
      intro μ
      have hy : ∀ y : Fin k → Fin 6, (∏ ν, φ ν (y ν)) * σ μ (y μ) =
          ∏ ν, (φ ν (y ν) * if ν = μ then σ ν (y ν) else 1) := by
        intro y
        rw [Finset.prod_mul_distrib, prod_ite_eq_one μ (fun ν => σ ν (y ν))]
      rw [Finset.sum_congr rfl fun y _ => hy y,
        sum_prod_apply (fun ν b => φ ν b * if ν = μ then σ ν b else 1)]
      have hb : ∀ ν, ∑ b, (φ ν b * if ν = μ then σ ν b else 1) = if ν = μ then 6 * u else 6 := by
        intro ν
        split_ifs
        · exact h3 ν
        · simpa using h1 ν
      simp only [hb]
      exact prod_ite_eq_mul_pow μ _ _
    rw [Finset.sum_congr rfl fun μ _ => hμ μ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rcases k with _ | k
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]
      push_cast
      ring
  have eS : ∑ y : Fin k → Fin 6, ∑ ν, σ ν (y ν) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun μ _ => ?_
    have hy : ∀ y : Fin k → Fin 6, σ μ (y μ) = ∏ ν, (if ν = μ then σ ν (y ν) else 1) := fun y =>
      (prod_ite_eq_one μ (fun ν => σ ν (y ν))).symm
    rw [Finset.sum_congr rfl fun y _ => hy y,
      sum_prod_apply (fun ν b => if ν = μ then σ ν b else 1)]
    refine Finset.prod_eq_zero (mem_univ μ) ?_
    simpa using h4 μ
  have eS2 : ∑ y : Fin k → Fin 6, (∑ ν, σ ν (y ν)) ^ 2 = k * 6 ^ k := by
    simp only [sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    have hμ : ∀ μ μ' : Fin k, ∑ y : Fin k → Fin 6, σ μ (y μ) * σ μ' (y μ') =
        if μ = μ' then 6 ^ k else 0 := by
      intro μ μ'
      split_ifs with hm
      · subst hm
        simp only [← sq, h5]
        exact hcard
      · have hy : ∀ y : Fin k → Fin 6, σ μ (y μ) * σ μ' (y μ') =
            ∏ ν, ((if ν = μ then σ ν (y ν) else 1) * if ν = μ' then σ ν (y ν) else 1) := by
          intro y
          rw [Finset.prod_mul_distrib, prod_ite_eq_one μ (fun ν => σ ν (y ν)),
            prod_ite_eq_one μ' (fun ν => σ ν (y ν))]
        rw [Finset.sum_congr rfl fun y _ => hy y, sum_prod_apply
          (fun ν b => (if ν = μ then σ ν b else 1) * if ν = μ' then σ ν b else 1)]
        refine Finset.prod_eq_zero (mem_univ μ) ?_
        simpa [hm] using h4 μ
    have hsum : ∀ μ : Fin k, ∑ y : Fin k → Fin 6, ∑ μ' : Fin k, σ μ (y μ) * σ μ' (y μ') =
        6 ^ k := by
      intro μ
      rw [Finset.sum_comm]
      simp only [hμ, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.sum_congr rfl fun μ _ => hsum μ, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have key : ∀ y : Fin k → Fin 6, (∏ ν, φ ν (y ν) - 1 - u * ∑ ν, σ ν (y ν)) ^ 2 =
      (∏ ν, φ ν (y ν)) ^ 2 - 2 * ∏ ν, φ ν (y ν) + 1 -
        (2 * u) * ((∏ ν, φ ν (y ν)) * ∑ ν, σ ν (y ν)) + (2 * u) * ∑ ν, σ ν (y ν) +
          u ^ 2 * (∑ ν, σ ν (y ν)) ^ 2 := fun y => by ring
  rw [Finset.sum_congr rfl fun y _ => key y]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [eF2, eF, hcard, eFS, eS, eS2, mul_pow]
  ring

theorem totalVariation_prod_sub_le {k : ℕ} (μ : (Fin k → Fin 6) → ℝ) (φ σ : Fin k → Fin 6 → ℝ)
    (u R : ℝ) (hμ : ∀ y, μ y = (∏ ν, φ ν (y ν)) / 6 ^ k)
    (hR : ∑ y : Fin k → Fin 6, (∏ ν, φ ν (y ν) - 1 - u * ∑ ν, σ ν (y ν)) ^ 2 = 6 ^ k * R) :
    |totalVariation μ (fun _ => 1 / (Fintype.card (Fin k → Fin 6) : ℝ)) -
        (∑ y : Fin k → Fin 6, abs (u * ∑ ν, σ ν (y ν))) / (2 * 6 ^ k)| ≤ Real.sqrt R / 2 := by
  have hN : (0 : ℝ) < 6 ^ k := by positivity
  have hcardR : (Fintype.card (Fin k → Fin 6) : ℝ) = 6 ^ k := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    push_cast
    ring
  have hTV : totalVariation μ (fun _ => 1 / (Fintype.card (Fin k → Fin 6) : ℝ)) =
      (∑ y : Fin k → Fin 6, |∏ ν, φ ν (y ν) - 1|) / (2 * 6 ^ k) := by
    unfold totalVariation
    rw [hcardR]
    have hy : ∀ y : Fin k → Fin 6, |μ y - 1 / 6 ^ k| = |∏ ν, φ ν (y ν) - 1| / 6 ^ k := by
      intro y
      rw [hμ, show (∏ ν, φ ν (y ν)) / 6 ^ k - 1 / 6 ^ k = (∏ ν, φ ν (y ν) - 1) / 6 ^ k by ring,
        abs_div, abs_of_pos hN]
    simp only [hy, ← Finset.sum_div, div_div]
    ring
  rw [hTV, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * 6 ^ k),
    div_le_iff₀ (by positivity : (0 : ℝ) < 2 * 6 ^ k)]
  have h1 : |∑ y : Fin k → Fin 6, abs (∏ ν, φ ν (y ν) - 1) - ∑ y : Fin k → Fin 6,
      abs (u * ∑ ν, σ ν (y ν))| ≤
      ∑ y : Fin k → Fin 6, |∏ ν, φ ν (y ν) - 1 - u * ∑ ν, σ ν (y ν)| := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    rw [show ∏ ν, φ ν (y ν) - 1 - u * ∑ ν, σ ν (y ν) =
      (∏ ν, φ ν (y ν) - 1) - u * ∑ ν, σ ν (y ν) by ring]
    exact abs_abs_sub_abs_le_abs_sub _ _
  have h2 : (∑ y : Fin k → Fin 6, |∏ ν, φ ν (y ν) - 1 - u * ∑ ν, σ ν (y ν)|) ^ 2 ≤
      (6 ^ k) ^ 2 * R := by
    refine (sq_sum_le_card_mul_sum_sq (s := Finset.univ)).trans (le_of_eq ?_)
    simp only [sq_abs]
    rw [hR, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    push_cast
    ring
  have hR0 : 0 ≤ R := by
    have h0 : 0 ≤ ∑ y : Fin k → Fin 6, (∏ ν, φ ν (y ν) - 1 - u * ∑ ν, σ ν (y ν)) ^ 2 :=
      Finset.sum_nonneg fun y _ => sq_nonneg _
    rw [hR] at h0
    exact nonneg_of_mul_nonneg_right (by linarith) hN
  have h3 : ∑ y : Fin k → Fin 6, |∏ ν, φ ν (y ν) - 1 - u * ∑ ν, σ ν (y ν)| ≤
      6 ^ k * Real.sqrt R := by
    have := Real.abs_le_sqrt h2
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hN.le] at this
    exact (le_abs_self _).trans this
  calc _ ≤ 6 ^ k * Real.sqrt R := h1.trans h3
    _ = Real.sqrt R / 2 * (2 * 6 ^ k) := by ring

def prismMoment (i j : ℕ) (a : Fin 6) : ℤ :=
  ∑ b, (prismLayerSign a * prismLayerSign b) ^ i * prismColumnCorrelation a b ^ j

theorem prismMoment_values : ∀ a : Fin 6,
    prismMoment 1 0 a = 0 ∧ prismMoment 0 1 a = 0 ∧ prismMoment 1 1 a = 0 ∧
      prismMoment 2 0 a = 6 ∧ prismMoment 0 2 a = 12 ∧ prismMoment 2 1 a = 0 ∧
        prismMoment 1 2 a = 0 ∧ prismMoment 2 2 a = 12 := by
  decide +kernel

theorem prismLayerSign_sq : ∀ a b : Fin 6, (prismLayerSign a * prismLayerSign b) ^ 2 = 1 := by
  decide +kernel

theorem prismMoment_real (i j : ℕ) (a : Fin 6) :
    ∑ b, ((prismLayerSign a * prismLayerSign b : ℤ) : ℝ) ^ i *
      ((prismColumnCorrelation a b : ℤ) : ℝ) ^ j = (prismMoment i j a : ℝ) := by
  unfold prismMoment
  push_cast
  rfl

def prismSingleDensity (u v : ℝ) (a b : Fin 6) : ℝ :=
  (1 + u * ((prismLayerSign a * prismLayerSign b : ℤ) : ℝ)) *
    (1 + v * ((prismColumnCorrelation a b : ℤ) : ℝ))

def prismSign (a b : Fin 6) : ℝ := ((prismLayerSign a * prismLayerSign b : ℤ) : ℝ)

theorem prismSingleDensity_sums (u v : ℝ) (a : Fin 6) :
    ∑ b, prismSingleDensity u v a b = 6 ∧
      ∑ b, prismSingleDensity u v a b ^ 2 = 6 * (1 + (u ^ 2 + 2 * v ^ 2 + 2 * u ^ 2 * v ^ 2)) ∧
        ∑ b, prismSingleDensity u v a b * prismSign a b = 6 * u ∧
          ∑ b, prismSign a b = 0 := by
  obtain ⟨m10, m01, m11, m20, m02, m21, m12, m22⟩ := prismMoment_values a
  have r := prismMoment_real
  set α : Fin 6 → ℝ := fun b => ((prismLayerSign a * prismLayerSign b : ℤ) : ℝ) with hα
  set β : Fin 6 → ℝ := fun b => ((prismColumnCorrelation a b : ℤ) : ℝ) with hβ
  have e00 : ∑ b : Fin 6, α b ^ 0 * β b ^ 0 = 6 := by simp
  have s : ∀ i j, ∑ b, α b ^ i * β b ^ j = (prismMoment i j a : ℝ) := fun i j => r i j a
  have s10 := s 1 0
  have s01 := s 0 1
  have s11 := s 1 1
  have s20 := s 2 0
  have s02 := s 0 2
  have s21 := s 2 1
  have s12 := s 1 2
  have s22 := s 2 2
  rw [m10] at s10
  rw [m01] at s01
  rw [m11] at s11
  rw [m20] at s20
  rw [m02] at s02
  rw [m21] at s21
  rw [m12] at s12
  rw [m22] at s22
  simp only [pow_zero, pow_one, mul_one, one_mul] at s10 s01 s11 s20 s02 s21 s12 s22
  push_cast at s10 s01 s11 s20 s02 s21 s12 s22
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hb : ∀ b, prismSingleDensity u v a b = 1 + u * α b + v * β b + (u * v) * (α b * β b) :=
      fun b => by simp only [prismSingleDensity, hα, hβ]; ring
    simp only [hb, Finset.sum_add_distrib, ← Finset.mul_sum, s10, s01, s11]
    simp
  · have hb : ∀ b, prismSingleDensity u v a b ^ 2 = 1 + (2 * u) * α b + (2 * v) * β b +
        (4 * u * v) * (α b * β b) + u ^ 2 * α b ^ 2 + v ^ 2 * β b ^ 2 +
          (2 * u ^ 2 * v) * (α b ^ 2 * β b) + (2 * u * v ^ 2) * (α b * β b ^ 2) +
            (u ^ 2 * v ^ 2) * (α b ^ 2 * β b ^ 2) :=
      fun b => by simp only [prismSingleDensity, hα, hβ]; ring
    simp only [hb, Finset.sum_add_distrib, ← Finset.mul_sum, s10, s01, s11, s20, s02, s21, s12,
      s22]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  · have hb : ∀ b, prismSingleDensity u v a b * prismSign a b = α b + u * α b ^ 2 +
        v * (α b * β b) + (u * v) * (α b ^ 2 * β b) :=
      fun b => by simp only [prismSingleDensity, prismSign, hα, hβ]; ring
    simp only [hb, Finset.sum_add_distrib, ← Finset.mul_sum, s10, s20, s11, s21]
    ring
  · exact s10

def signSumWeight : ℕ → (ℤ → ℤ) → ℤ
  | 0, Φ => Φ 0
  | k + 1, Φ => 3 * signSumWeight k (fun m => Φ (1 + m)) + 3 * signSumWeight k (fun m => Φ (-1 + m))

theorem sum_fun_fin_succ {k : ℕ} {β : Type} [Fintype β] (F : (Fin (k + 1) → β) → ℤ) :
    ∑ y, F y = ∑ b, ∑ y' : Fin k → β, F (Fin.cons b y') := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => β) _ _ fun p => rfl).symm

theorem sum_sign_fin_six (G : ℤ → ℤ) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    ∑ b : Fin 6, G (ε * prismLayerSign b) = 3 * G 1 + 3 * G (-1) := by
  have h : prismLayerSign 0 = 1 ∧ prismLayerSign 1 = -1 ∧ prismLayerSign 2 = 1 ∧
      prismLayerSign 3 = -1 ∧ prismLayerSign 4 = 1 ∧ prismLayerSign 5 = -1 := by decide
  rw [Fin.sum_univ_six, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2]
  rcases hε with rfl | rfl <;> ring_nf

theorem sum_signSum {k : ℕ} (ε : Fin k → ℤ) (hε : ∀ ν, ε ν = 1 ∨ ε ν = -1) (Φ : ℤ → ℤ) :
    ∑ y : Fin k → Fin 6, Φ (∑ ν, ε ν * prismLayerSign (y ν)) = signSumWeight k Φ := by
  induction k generalizing Φ with
  | zero => simp [signSumWeight]
  | succ k ih =>
    rw [sum_fun_fin_succ]
    simp only [Fin.sum_univ_succ (n := k), Fin.cons_zero, Fin.cons_succ]
    have h : ∀ b : Fin 6, ∑ y' : Fin k → Fin 6,
        Φ (ε 0 * prismLayerSign b + ∑ ν, ε ν.succ * prismLayerSign (y' ν)) =
          signSumWeight k (fun m => Φ (ε 0 * prismLayerSign b + m)) :=
      fun b => ih (fun ν => ε ν.succ) (fun ν => hε ν.succ) (fun m => Φ (ε 0 * prismLayerSign b + m))
    simp only [h]
    exact sum_sign_fin_six (fun c => signSumWeight k fun m => Φ (c + m)) (ε 0) (hε 0)

theorem signSumWeight_abs_six : signSumWeight 6 (fun m => |m|) = 87480 := by
  decide +kernel

theorem signSumWeight_abs_five : signSumWeight 5 (fun m => |m|) = 14580 := by
  decide +kernel

theorem prismLayerSign_cases (a : Fin 6) : prismLayerSign a = 1 ∨ prismLayerSign a = -1 := by
  unfold prismLayerSign
  split_ifs <;> simp

theorem sum_abs_prismSign {k : ℕ} (x : Fin k → Fin 6) (u : ℝ) (hu : 0 ≤ u) :
    ∑ y : Fin k → Fin 6, |u * ∑ ν, prismSign (x ν) (y ν)| =
      u * (signSumWeight k (fun m => |m|) : ℝ) := by
  have h := sum_signSum (fun ν => prismLayerSign (x ν)) (fun ν => prismLayerSign_cases (x ν))
    (fun m => |m|)
  have h' := congrArg (fun z : ℤ => (z : ℝ)) h
  push_cast at h'
  rw [← h', Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [abs_mul, abs_of_nonneg hu]
  simp [prismSign]

def prismRemainder (k : ℕ) (u : ℝ) : ℝ :=
  (1 + (u ^ 2 + 2 * u ^ 3 + 2 * u ^ 5)) ^ k - 1 - k * u ^ 2

theorem exp_neg_three_sq (t : ℝ) : Real.exp (-3 * t) ^ 2 = Real.exp (-2 * t) ^ 3 := by
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
  ring_nf

theorem prism_walks_totalVariation (k : ℕ) (t : ℝ) (x : Fin k → Fin 6) :
    |totalVariation (transitionMatrix (generator (independentWalksRates k prismRates)) t x)
        (fun _ => 1 / (Fintype.card (Fin k → Fin 6) : ℝ)) -
        Real.exp (-2 * t) * (signSumWeight k (fun m => |m|) : ℝ) / (2 * 6 ^ k)| ≤
      Real.sqrt (prismRemainder k (Real.exp (-2 * t))) / 2 := by
  set u := Real.exp (-2 * t)
  set v := Real.exp (-3 * t)
  have hv : v ^ 2 = u ^ 3 := exp_neg_three_sq t
  have hS := fun ν => prismSingleDensity_sums u v (x ν)
  have hR := sum_sq_prod_sub (fun ν b => prismSingleDensity u v (x ν) b)
    (fun ν b => prismSign (x ν) b) u (u ^ 2 + 2 * v ^ 2 + 2 * u ^ 2 * v ^ 2)
    (fun ν => (hS ν).1) (fun ν => (hS ν).2.1) (fun ν => (hS ν).2.2.1) (fun ν => (hS ν).2.2.2)
    (fun ν b => by unfold prismSign; exact_mod_cast prismLayerSign_sq (x ν) b)
  have hrow : ∀ y, transitionMatrix (generator (independentWalksRates k prismRates)) t x y =
      (∏ ν, prismSingleDensity u v (x ν) (y ν)) / 6 ^ k := by
    intro y
    rw [prism_walk_row]
    simp only [show ∀ p q a b, prismWalkDensity p q a b = prismSingleDensity p q a b / 6 from
      fun _ _ _ _ => rfl]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have h := totalVariation_prod_sub_le _ _ _ u _ hrow hR
  rw [sum_abs_prismSign x u (Real.exp_pos _).le] at h
  have hA : prismRemainder k u = (1 + (u ^ 2 + 2 * v ^ 2 + 2 * u ^ 2 * v ^ 2)) ^ k - 1 -
      k * u ^ 2 := by
    unfold prismRemainder
    rw [hv]
    ring
  rw [hA]
  exact h

theorem abs_worstCaseDistance_sub_le {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    {L : Matrix S S ℝ} {t c δ : ℝ}
    (h : ∀ x, |totalVariation (transitionMatrix L t x) (fun _ => 1 / (Fintype.card S : ℝ)) - c| ≤
      δ) :
    |worstCaseDistance L t - c| ≤ δ := by
  obtain ⟨x₀⟩ := ‹Nonempty S›
  have h0 := (abs_le.1 (h x₀))
  have hn := totalVariation_nonneg (transitionMatrix L t x₀) (fun _ => 1 / (Fintype.card S : ℝ))
  have hδ : 0 ≤ c + δ := by linarith
  refine abs_le.2 ⟨?_, ?_⟩
  · linarith [totalVariation_le_worstCaseDistance L t x₀]
  · have := worstCaseDistance_le hδ fun x => by linarith [(abs_le.1 (h x)).2]
    linarith

theorem signSumWeight_prism (k : ℕ) (hk : k = 5 ∨ k = 6) :
    (signSumWeight k (fun m => |m|) : ℝ) / (2 * 6 ^ k) = 15 / 16 := by
  rcases hk with rfl | rfl
  · rw [signSumWeight_abs_five]
    norm_num
  · rw [signSumWeight_abs_six]
    norm_num

theorem prism_walks_distance (k : ℕ) (hk : k = 5 ∨ k = 6) (t : ℝ) :
    |worstCaseDistance (generator (independentWalksRates k prismRates)) t -
        15 / 16 * Real.exp (-2 * t)| ≤ Real.sqrt (prismRemainder k (Real.exp (-2 * t))) / 2 := by
  refine abs_worstCaseDistance_sub_le fun x => ?_
  have h := prism_walks_totalVariation k t x
  rwa [mul_div_assoc, signSumWeight_prism k hk, mul_comm] at h

theorem prismRemainder_le (k : ℕ) (hk : k = 5 ∨ k = 6) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    prismRemainder k u ≤ 46656 * u ^ 3 := by
  unfold prismRemainder
  set A := u ^ 2 + 2 * u ^ 3 + 2 * u ^ 5 with hAdef
  have hu2 : u ^ 2 ≤ 1 := pow_le_one₀ hu0 hu1
  have hu3 : u ^ 3 ≤ u ^ 2 := pow_le_pow_of_le_one hu0 hu1 (by norm_num)
  have hu5 : u ^ 5 ≤ u ^ 3 := pow_le_pow_of_le_one hu0 hu1 (by norm_num)
  have hu4 : u ^ 4 ≤ u ^ 3 := pow_le_pow_of_le_one hu0 hu1 (by norm_num)
  have hA0 : 0 ≤ A := by positivity
  have hA5 : A ≤ 5 * u ^ 2 := by nlinarith
  have hA1 : A ≤ 5 := by nlinarith
  have hB : A - u ^ 2 ≤ 4 * u ^ 3 := by nlinarith
  have hA2 : A ^ 2 ≤ 25 * u ^ 3 := by
    have : A ^ 2 ≤ (5 * u ^ 2) ^ 2 := pow_le_pow_left₀ hA0 hA5 2
    nlinarith
  rcases hk with rfl | rfl
  · have e : (1 + A) ^ 5 - 1 - ((5 : ℕ) : ℝ) * u ^ 2 =
        5 * (A - u ^ 2) + A ^ 2 * (10 + 10 * A + 5 * A ^ 2 + A ^ 3) := by push_cast; ring
    have hP : 10 + 10 * A + 5 * A ^ 2 + A ^ 3 ≤ 310 := by nlinarith
    have hP0 : 0 ≤ 10 + 10 * A + 5 * A ^ 2 + A ^ 3 := by positivity
    rw [e]
    nlinarith [mul_le_mul hA2 hP hP0 (by positivity)]
  · have e : (1 + A) ^ 6 - 1 - ((6 : ℕ) : ℝ) * u ^ 2 =
        6 * (A - u ^ 2) + A ^ 2 * (15 + 20 * A + 15 * A ^ 2 + 6 * A ^ 3 + A ^ 4) := by
      push_cast; ring
    have hP : 15 + 20 * A + 15 * A ^ 2 + 6 * A ^ 3 + A ^ 4 ≤ 1865 := by nlinarith
    have hP0 : 0 ≤ 15 + 20 * A + 15 * A ^ 2 + 6 * A ^ 3 + A ^ 4 := by positivity
    rw [e]
    nlinarith [mul_le_mul hA2 hP hP0 (by positivity)]

theorem prismRemainder_le_small (k : ℕ) (hk : k = 5 ∨ k = 6) {u : ℝ} (hu0 : 0 ≤ u)
    (hu1 : u ≤ 913 / 1000000) :
    prismRemainder k u ≤ 1202 / 100 * u ^ 3 := by
  unfold prismRemainder
  set A := u ^ 2 + 2 * u ^ 3 + 2 * u ^ 5 with hAdef
  have hu3 : u ^ 3 ≤ 1 / 1000 * u ^ 2 := by nlinarith [sq_nonneg u]
  have hu5 : u ^ 5 ≤ u ^ 3 := pow_le_pow_of_le_one hu0 (by linarith) (by norm_num)
  have hA0 : 0 ≤ A := by positivity
  have hA : A ≤ 1003 / 1000 * u ^ 2 := by nlinarith
  have hA1 : A ≤ 1 / 1000 := by nlinarith
  have hA2 : A ^ 2 ≤ 101 / 100 * u ^ 4 := by
    have : A ^ 2 ≤ (1003 / 1000 * u ^ 2) ^ 2 := pow_le_pow_left₀ hA0 hA 2
    nlinarith [pow_nonneg hu0 4]
  have hu4 : u ^ 4 ≤ 913 / 1000000 * u ^ 3 := by nlinarith [pow_nonneg hu0 3]
  have hu5' : u ^ 5 ≤ 1 / 1000 * u ^ 3 := by nlinarith [pow_nonneg hu0 3, pow_nonneg hu0 4]
  rcases hk with rfl | rfl
  · have e : (1 + A) ^ 5 - 1 - ((5 : ℕ) : ℝ) * u ^ 2 =
        5 * (A - u ^ 2) + A ^ 2 * (10 + 10 * A + 5 * A ^ 2 + A ^ 3) := by push_cast; ring
    have hP : 10 + 10 * A + 5 * A ^ 2 + A ^ 3 ≤ 11 := by nlinarith
    have hP0 : 0 ≤ 10 + 10 * A + 5 * A ^ 2 + A ^ 3 := by positivity
    rw [e]
    nlinarith [mul_le_mul hA2 hP hP0 (by positivity)]
  · have e : (1 + A) ^ 6 - 1 - ((6 : ℕ) : ℝ) * u ^ 2 =
        6 * (A - u ^ 2) + A ^ 2 * (15 + 20 * A + 15 * A ^ 2 + 6 * A ^ 3 + A ^ 4) := by
      push_cast; ring
    have hP : 15 + 20 * A + 15 * A ^ 2 + 6 * A ^ 3 + A ^ 4 ≤ 16 := by nlinarith
    have hP0 : 0 ≤ 15 + 20 * A + 15 * A ^ 2 + 6 * A ^ 3 + A ^ 4 := by positivity
    rw [e]
    nlinarith [mul_le_mul hA2 hP hP0 (by positivity)]

theorem prism_walks_distance_le (k : ℕ) (hk : k = 5 ∨ k = 6) {t : ℝ} (ht : 0 ≤ t) :
    |worstCaseDistance (generator (independentWalksRates k prismRates)) t -
        15 / 16 * Real.exp (-2 * t)| ≤ 108 * Real.exp (-3 * t) := by
  refine (prism_walks_distance k hk t).trans ?_
  have hu1 : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h := prismRemainder_le k hk (Real.exp_pos (-2 * t)).le hu1
  rw [← exp_neg_three_sq] at h
  have h2 : Real.sqrt (prismRemainder k (Real.exp (-2 * t))) ≤ 216 * Real.exp (-3 * t) := by
    refine (Real.sqrt_le_sqrt h).trans (le_of_eq ?_)
    rw [show (46656 : ℝ) * Real.exp (-3 * t) ^ 2 = (216 * Real.exp (-3 * t)) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  linarith

theorem prism_walks_distance_le_small (k : ℕ) (hk : k = 5 ∨ k = 6) {t : ℝ}
    (ht : Real.exp (-2 * t) ≤ 913 / 1000000) :
    worstCaseDistance (generator (independentWalksRates k prismRates)) t ≤
      (15 / 16 + 524 / 10000) * Real.exp (-2 * t) := by
  have h0 := prism_walks_distance k hk t
  set u := Real.exp (-2 * t)
  have hu0 : 0 ≤ u := (Real.exp_pos _).le
  have h := prismRemainder_le_small k hk hu0 ht
  have h2 : Real.sqrt (prismRemainder k u) ≤ 1048 / 10000 * u := by
    refine (Real.sqrt_le_sqrt h).trans ?_
    rw [show 1048 / 10000 * u = Real.sqrt ((1048 / 10000 * u) ^ 2) from
      (Real.sqrt_sq (by positivity)).symm]
    refine Real.sqrt_le_sqrt ?_
    nlinarith [pow_nonneg hu0 2]
  have := (abs_le.1 h0).2
  linarith

end

end B0155
