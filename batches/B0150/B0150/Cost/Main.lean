module

public import B0150.Cost.Expansion
public import B0150.Cost.Sampling
public import B0150.Cost.Bound
public import B0150.Truncation.Approximation
public import B0150.Entropy.Truncated

@[expose] public section

namespace B0150

open B0077 Matrix Finset
open scoped Matrix.Norms.Frobenius

theorem averageLeastChoiEntropy_nonneg {n q : ℕ} (hq : 0 < q)
    {U : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ} (hU : U ∈ unitaryGroup (Fin n → Fin q) ℂ) :
    0 ≤ averageLeastChoiEntropy U := by
  unfold averageLeastChoiEntropy
  refine div_nonneg (sum_nonneg fun I _ => le_ciInf fun J => ?_) (by positivity)
  exact vonNeumannEntropy_nonneg (posSemidef_reducedState _ _)
    (by rw [trace_reducedState, choiVector_norm hq hU])

theorem frobeniusNorm_smul {κ μ : Type*} [Fintype κ] [Fintype μ] (a : ℂ) (A : Matrix κ μ ℂ) :
    frobeniusNorm (a • A) = ‖a‖ * frobeniusNorm A := by
  rw [← Real.sqrt_sq (frobeniusNorm_nonneg (a • A)), frobeniusNorm_sq_smul,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (frobeniusNorm_nonneg _)]

theorem frobeniusNorm_sum_le {κ μ X : Type*} [Fintype κ] [Fintype μ] (s : Finset X)
    (f : X → Matrix κ μ ℂ) : frobeniusNorm (∑ x ∈ s, f x) ≤ ∑ x ∈ s, frobeniusNorm (f x) := by
  simp only [frobeniusNorm_eq_norm]
  exact norm_sum_le _ _

theorem frobeniusNorm_le_of_sq_le {κ μ : Type*} [Fintype κ] [Fintype μ] {A : Matrix κ μ ℂ}
    {a : ℝ} (ha : 0 ≤ a) (h : frobeniusNorm A ^ 2 ≤ a ^ 2) : frobeniusNorm A ≤ a := by
  rw [← Real.sqrt_sq (frobeniusNorm_nonneg A), ← Real.sqrt_sq ha]
  exact Real.sqrt_le_sqrt h

theorem uniformCoefficientCost : ∀ q : ℕ, 2 ≤ q →
    ∀ (n : ℕ) (U : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ), U ∈ Matrix.unitaryGroup _ ℂ →
      ∃ π : Equiv.Perm (Fin n), ∀ ε : ℝ, 0 < ε → ε < 1 →
        ∃ (M : ℕ) (c : Fin M → ℂ)
          (V : Fin M → Fin n → Matrix (Fin q) (Fin q) ℂ),
          (∀ a b, ‖c a‖ = ‖c b‖) ∧
          (∀ a i, V a i ∈ Matrix.unitaryGroup (Fin q) ℂ) ∧
          frobeniusNorm (U - permutationOperator π * ∑ a, c a • productOperator (V a)) /
              Real.sqrt (q ^ n) ≤ ε ∧
          Real.logb 2 (1 + M + ∑ a, ‖c a‖) ≤
            ((Real.log 8 + 2 * Real.log 16 + 2 + (Real.sqrt q + 1) ^ 2 + 4) / Real.log 2 +
              16 * ((Real.sqrt q + 1) ^ 2 + 4) *
                (156000 * (1 + (1 + 8 * Real.log q) / Real.log 2)) + 4) *
              (1 + averageLeastChoiEntropy U *
                Real.logb 2 (2 + n / averageLeastChoiEntropy U) / ε ^ 2 +
                  Real.logb 2 (1 / ε)) := by
  intro q hq
  have hq0 : 0 < q := by omega
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq0
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C : ℝ := (Real.sqrt q + 1) ^ 2 with hC
  set C₁ : ℝ := 156000 * (1 + (1 + 8 * Real.log q) / Real.log 2) with hC₁
  have hC0 : 0 ≤ C := sq_nonneg _
  have hlq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq0)
  have hC₁0 : 0 ≤ C₁ := mul_nonneg (by norm_num)
    (by linarith [div_nonneg (by linarith : (0 : ℝ) ≤ 1 + 8 * Real.log q) hl2.le])
  have hA0 : 0 ≤ (Real.log 8 + 2 * Real.log 16 + 2 + C + 4) / Real.log 2 := by
    have : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
    have : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
    exact div_nonneg (by linarith) hl2.le
  have hP0 : 0 ≤ 16 * (C + 4) * C₁ := mul_nonneg (by linarith) hC₁0
  intro n U hU
  have hE0 := averageLeastChoiEntropy_nonneg hq0 hU
  have hΛ0 : 0 ≤ averageLeastChoiEntropy U *
      Real.logb 2 (2 + n / averageLeastChoiEntropy U) := by
    have : 0 ≤ (n : ℝ) / averageLeastChoiEntropy U := div_nonneg (Nat.cast_nonneg n) hE0
    exact mul_nonneg hE0 (Real.logb_nonneg one_lt_two (by linarith))
  have hfac1 : ∀ ε : ℝ, 0 < ε → ε < 1 → 1 ≤ 1 + averageLeastChoiEntropy U *
      Real.logb 2 (2 + n / averageLeastChoiEntropy U) / ε ^ 2 + Real.logb 2 (1 / ε) := by
    intro ε hε0 hε1
    have hℓ0 : 0 ≤ Real.logb 2 (1 / ε) :=
      Real.logb_nonneg one_lt_two (by rw [le_div_iff₀ hε0]; linarith)
    have hε2 : 0 < ε ^ 2 := by positivity
    have : 0 ≤ averageLeastChoiEntropy U *
        Real.logb 2 (2 + n / averageLeastChoiEntropy U) / ε ^ 2 := div_nonneg hΛ0 hε2.le
    linarith
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    refine ⟨1, ?_⟩
    intro ε hε0 hε1
    refine ⟨1, fun _ => U default default, fun _ i => i.elim0, fun _ _ => rfl,
      fun _ i => i.elim0, ?_, ?_⟩
    · have hM0 : ∀ A : Matrix (Fin 0 → Fin q) (Fin 0 → Fin q) ℂ, A default default = 0 →
          frobeniusNorm A / Real.sqrt ((q : ℝ) ^ 0) ≤ ε := fun A hA => by
        have h0 : frobeniusNorm A = 0 := by
          unfold frobeniusNorm
          simp [hA]
        rw [h0, zero_div]
        exact hε0.le
      apply hM0
      simp [Matrix.mul_apply, permutationOperator, productOperator]
    · have hc : ‖U default default‖ ≤ 1 := norm_apply_le_one_of_mem_unitaryGroup hU _ _
      have h4 : Real.logb 2 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
        norm_num
      have hK : (2 : ℝ) ≤
          (Real.log 8 + 2 * Real.log 16 + 2 + C + 4) / Real.log 2 + 16 * (C + 4) * C₁ + 4 := by
        linarith
      have hs : (1 : ℝ) + ((1 : ℕ) : ℝ) + ∑ _a : Fin 1, ‖U default default‖ ≤ 4 := by
        simp only [Nat.cast_one, Fin.sum_univ_one]
        linarith
      refine le_trans ?_ (le_mul_of_one_le_right (by linarith) (hfac1 ε hε0 hε1))
      calc Real.logb 2 (1 + ((1 : ℕ) : ℝ) + ∑ _a : Fin 1, ‖U default default‖)
          ≤ Real.logb 2 4 := Real.logb_le_logb_of_le one_lt_two (by positivity) hs
        _ = 2 := h4
        _ ≤ _ := hK
  obtain ⟨σ, U', H, W, hU', hUU', hH0, hHle, hW, hc1, hLexists⟩ :=
    exists_productOperator_expansion hq hn hU
  refine ⟨σ, ?_⟩
  intro ε hε0 hε1
  have hε2 : 0 < ε ^ 2 := by positivity
  set E := averageLeastChoiEntropy U with hE
  set Λ := E * Real.logb 2 (2 + n / E) with hΛ
  have hHΛ : H ≤ C₁ * Real.log 2 * Λ := by
    refine hHle.trans ((mul_truncatedQaryEntropy_le hq n hE0).trans (le_of_eq ?_))
    have key : Real.log (2 + n / E) / Real.log 2 * Real.log 2 = Real.log (2 + n / E) :=
      div_mul_cancel₀ _ hl2.ne'
    simp only [hΛ, hC₁, Real.logb]
    linear_combination (-(156000 * (1 + (1 + 8 * Real.log q) / Real.log 2) * E)) * key
  set h := 1 + 16 * H / ε ^ 2 with hh
  have hh1 : 1 ≤ h := by
    have : 0 ≤ 16 * H / ε ^ 2 := div_nonneg (by linarith) hε2.le
    linarith
  have hh0 : 0 < h := by linarith
  obtain ⟨L, hLc, hLcard, hres⟩ := hLexists h hh0
  set c : (Fin n → Fin (q * q)) → ℂ := fun x =>
    (∑ y, ∑ z, star (productOperator (W x) y z) * U' y z) / (q : ℂ) ^ n with hcdef
  have hcne : ∀ x ∈ L, c x ≠ 0 := fun x hx h0 => by
    have h1 := hLc x hx
    rw [show (∑ y, ∑ z, star (productOperator (W x) y z) * U' y z) / (q : ℂ) ^ n = c x from rfl,
      h0, norm_zero] at h1
    linarith [Real.exp_pos (-h), show (0 : ℝ) ^ 2 = 0 by norm_num]
  have happ : ∀ x ∈ L, ∃ T : ℝ, 0 ≤ T ∧
      T ≤ ((Real.sqrt q + 1) ^ 2 / 2 + 1) * h + Real.log (16 / ε) + 1 ∧
      ∃ (N : ℕ) (w : Fin N → ℝ) (V : Fin N → Fin n → Matrix (Fin q) (Fin q) ℂ),
        (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧ (∀ j i, V j i ∈ unitaryGroup (Fin q) ℂ) ∧
        frobeniusNorm (productOperator (W x) -
          (Real.exp T : ℂ) • ∑ j, (w j : ℂ) • productOperator (V j)) ≤
            ε * Real.exp (-h) / 4 * Real.sqrt ((q : ℝ) ^ n) := fun x hx =>
    exists_productOperator_convex_approximation hn (hW x) hU' hh0.le (hLc x hx) hε0 hε1
  choose! T hT0 hT1 N w V hw0 hw1 hV happrox using happ
  set R := Real.sqrt ((q : ℝ) ^ n) with hR
  have hRpos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hRsq : R ^ 2 = (q : ℝ) ^ n := Real.sq_sqrt (by positivity)
  set Φ := ∑ x ∈ L, c x • productOperator (W x) with hΦ
  have he1 : frobeniusNorm (U' - Φ) ≤ ε / 4 * R := by
    have h1 : Real.sqrt (H / h) ≤ ε / 4 := by
      rw [show ε / 4 = Real.sqrt ((ε / 4) ^ 2) from (Real.sqrt_sq (by linarith)).symm]
      refine Real.sqrt_le_sqrt ?_
      rw [div_le_iff₀ hh0, hh]
      field_simp
      nlinarith
    have h2 := hres.trans h1
    rwa [div_le_iff₀ hRpos] at h2
  have hLne : L.Nonempty := by
    rcases L.eq_empty_or_nonempty with hL0 | hL0
    · exfalso
      have h1 : frobeniusNorm (U' - Φ) = R := by
        rw [hΦ, hL0, sum_empty, sub_zero, hR, ← Real.sqrt_sq (frobeniusNorm_nonneg U'),
          frobeniusNorm_sq_of_mem_unitaryGroup hU', Fintype.card_fun, Fintype.card_fin]
        simp
      rw [h1] at he1
      nlinarith
    · exact hL0
  set B := ∑ x ∈ L, ‖c x‖ * Real.exp (T x) with hBdef
  have hBpos : 0 < B := sum_pos (fun x hx => mul_pos (norm_pos_iff.mpr (hcne x hx))
    (Real.exp_pos _)) hLne
  set p : ((x : {x // x ∈ L}) × Fin (N x.1)) → ℝ :=
    fun ω => ‖c ω.1.1‖ * Real.exp (T ω.1.1) * w ω.1.1 ω.2 / B with hp
  have hp0 : ∀ ω, 0 ≤ p ω := fun ω =>
    div_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
      (hw0 ω.1.1 ω.1.2 ω.2)) hBpos.le
  have hp1 : ∑ ω, p ω = 1 := by
    rw [Fintype.sum_sigma]
    have e : ∀ x : {x // x ∈ L}, ∑ j : Fin (N x.1), p ⟨x, j⟩ = ‖c x.1‖ * Real.exp (T x.1) / B :=
      fun x => by
        simp only [hp]
        rw [← sum_div, ← mul_sum, hw1 x.1 x.2, mul_one]
    rw [sum_congr rfl fun x _ => e x, sum_coe_sort L (fun x => ‖c x‖ * Real.exp (T x) / B),
      ← sum_div, ← hBdef, div_self hBpos.ne']
  set a : ((x : {x // x ∈ L}) × Fin (N x.1)) → ℂ :=
    fun ω => (B : ℂ) * (c ω.1.1 / (‖c ω.1.1‖ : ℂ)) with ha
  have ha1 : ∀ ω, ‖a ω‖ = B := fun ω => by
    have h0 : ‖c ω.1.1‖ ≠ 0 := norm_ne_zero_iff.mpr (hcne _ ω.1.2)
    simp only [ha]
    rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hBpos, abs_norm, div_self h0, mul_one]
  obtain ⟨M, c', V', hV', hM, hc', heq, hfrob⟩ := exists_sum_productOperator_sample hp0 hp1 a
    ha1 (fun ω => V ω.1.1 ω.2) (fun ω i => hV ω.1.1 ω.1.2 ω.2 i)
    (div_pos (by norm_num : (0 : ℝ) < 4) hε2)
  set Φ' := ∑ x ∈ L, c x • ((Real.exp (T x) : ℂ) • ∑ j, (w x j : ℂ) • productOperator (V x j))
    with hΦ'
  have hsample : ∑ ω, (p ω : ℂ) • (a ω • productOperator (V ω.1.1 ω.2)) = Φ' := by
    rw [Fintype.sum_sigma, hΦ', ← sum_coe_sort L]
    refine sum_congr rfl fun x _ => ?_
    rw [smul_sum, smul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [hp, ha, smul_smul]
    congr 1
    have h0 : (‖c x.1‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr (hcne x.1 x.2)
    have hB0 : (B : ℂ) ≠ 0 := by exact_mod_cast hBpos.ne'
    push_cast
    field_simp
  have he2 : frobeniusNorm (Φ - Φ') ≤ ε / 4 * R := by
    have e : Φ - Φ' = ∑ x ∈ L, c x • (productOperator (W x) -
        (Real.exp (T x) : ℂ) • ∑ j, (w x j : ℂ) • productOperator (V x j)) := by
      rw [hΦ, hΦ', ← sum_sub_distrib]
      exact sum_congr rfl fun x _ => (smul_sub _ _ _).symm
    rw [e]
    refine (frobeniusNorm_sum_le _ _).trans ?_
    calc ∑ x ∈ L, frobeniusNorm (c x • (productOperator (W x) -
          (Real.exp (T x) : ℂ) • ∑ j, (w x j : ℂ) • productOperator (V x j)))
        ≤ ∑ _x ∈ L, ε * Real.exp (-h) / 4 * R := sum_le_sum fun x hx => by
          rw [frobeniusNorm_smul]
          have h1 := hc1 x
          have h2 := happrox x hx
          have h3 : 0 ≤ ε * Real.exp (-h) / 4 * R := by positivity
          calc ‖c x‖ * frobeniusNorm (productOperator (W x) -
                (Real.exp (T x) : ℂ) • ∑ j, (w x j : ℂ) • productOperator (V x j))
              ≤ 1 * (ε * Real.exp (-h) / 4 * R) :=
                mul_le_mul h1 h2 (frobeniusNorm_nonneg _) zero_le_one
            _ = ε * Real.exp (-h) / 4 * R := one_mul _
      _ = L.card * (ε * Real.exp (-h) / 4 * R) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ Real.exp h * (ε * Real.exp (-h) / 4 * R) :=
          mul_le_mul_of_nonneg_right hLcard (by positivity)
      _ = ε / 4 * R := by
          rw [show Real.exp h * (ε * Real.exp (-h) / 4 * R) =
            (Real.exp h * Real.exp (-h)) * (ε / 4 * R) by ring, ← Real.exp_add, add_neg_cancel,
            Real.exp_zero, one_mul]
  have he3 : frobeniusNorm (Φ' - ∑ t, c' t • productOperator (V' t)) ≤ ε / 2 * R := by
    rw [frobeniusNorm_sub_comm, ← hsample]
    refine frobeniusNorm_le_of_sq_le (by positivity) (hfrob.trans (le_of_eq ?_))
    rw [mul_pow, hRsq, div_div_eq_mul_div]
    ring
  refine ⟨M, c', V', heq, hV', ?_, ?_⟩
  · have hfr : frobeniusNorm (U - permutationOperator σ * ∑ t, c' t • productOperator (V' t)) =
        frobeniusNorm (U' - ∑ t, c' t • productOperator (V' t)) := by
      rw [← frobeniusNorm_permutationOperator_mul σ (U' - _), Matrix.mul_sub, hUU']
    rw [hfr, div_le_iff₀ hRpos]
    calc frobeniusNorm (U' - ∑ t, c' t • productOperator (V' t))
        ≤ frobeniusNorm (U' - Φ) + frobeniusNorm (Φ - ∑ t, c' t • productOperator (V' t)) :=
          frobeniusNorm_sub_le _ _ _
      _ ≤ frobeniusNorm (U' - Φ) + (frobeniusNorm (Φ - Φ') +
            frobeniusNorm (Φ' - ∑ t, c' t • productOperator (V' t))) :=
          by gcongr; exact frobeniusNorm_sub_le _ _ _
      _ ≤ ε / 4 * R + (ε / 4 * R + ε / 2 * R) := by gcongr
      _ = ε * R := by ring
  · have hBle : B ≤ 16 / ε * Real.exp ((C / 2 + 2) * (1 + 16 * H / ε ^ 2) + 1) := by
      have hT : ∀ x ∈ L, ‖c x‖ * Real.exp (T x) ≤
          Real.exp ((C / 2 + 1) * h + Real.log (16 / ε) + 1) := fun x hx => by
        have h1 := hT1 x hx
        rw [← hC] at h1
        calc ‖c x‖ * Real.exp (T x) ≤ 1 * Real.exp ((C / 2 + 1) * h + Real.log (16 / ε) + 1) :=
              mul_le_mul (hc1 x) (Real.exp_le_exp.mpr h1) (Real.exp_pos _).le zero_le_one
          _ = _ := one_mul _
      calc B ≤ ∑ _x ∈ L, Real.exp ((C / 2 + 1) * h + Real.log (16 / ε) + 1) := sum_le_sum hT
        _ = L.card * Real.exp ((C / 2 + 1) * h + Real.log (16 / ε) + 1) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ Real.exp h * Real.exp ((C / 2 + 1) * h + Real.log (16 / ε) + 1) :=
            mul_le_mul_of_nonneg_right hLcard (Real.exp_pos _).le
        _ = 16 / ε * Real.exp ((C / 2 + 2) * (1 + 16 * H / ε ^ 2) + 1) := by
            rw [← Real.exp_add, show h + ((C / 2 + 1) * h + Real.log (16 / ε) + 1) =
              Real.log (16 / ε) + ((C / 2 + 2) * h + 1) by ring, Real.exp_add,
              Real.exp_log (div_pos (by norm_num) hε0), hh]
    rw [hc']
    exact logb_one_add_add_le hC0 hC₁0 hε0 hε1 hH0 hΛ0 hHΛ hBpos.le hBle (Nat.cast_nonneg M) hM

theorem coefficientCostConstant_le {q : ℕ} (hq : 2 ≤ q) :
    (Real.log 8 + 2 * Real.log 16 + 2 + (Real.sqrt q + 1) ^ 2 + 4) / Real.log 2 +
        16 * ((Real.sqrt q + 1) ^ 2 + 4) *
          (156000 * (1 + (1 + 8 * Real.log q) / Real.log 2)) + 4 ≤
      138000000 * q * Real.logb 2 q := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hl2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hl2' : 0 < Real.log 2 := by linarith
  have hL : 1 ≤ Real.logb 2 q := by
    rw [← Real.logb_self_eq_one one_lt_two]
    exact Real.logb_le_logb_of_le one_lt_two (by norm_num) hq'
  have hlq : Real.log q = Real.logb 2 q * Real.log 2 := by
    rw [Real.logb, div_mul_cancel₀ _ hl2'.ne']
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  set S := (Real.sqrt q + 1) ^ 2 with hSdef
  set L := Real.logb 2 q with hLdef
  have hS0 : 0 ≤ S := sq_nonneg _
  have hS : S ≤ 2 * q + 2 := by
    have h1 := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ q)
    nlinarith [sq_nonneg (Real.sqrt q - 1)]
  have hA : (Real.log 8 + 2 * Real.log 16 + 2 + S + 4) / Real.log 2 ≤ 11 + 2 * (S + 6) := by
    rw [div_le_iff₀ hl2', h8, h16]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ S + 6)
      (by linarith : (0 : ℝ) ≤ 2 * Real.log 2 - 1)]
  have hB0 : (1 + 8 * Real.log q) / Real.log 2 ≤ 2 + 8 * L := by
    rw [div_le_iff₀ hl2', hlq]
    nlinarith
  have hB1 : 0 ≤ (1 + 8 * Real.log q) / Real.log 2 := by
    refine div_nonneg ?_ hl2'.le
    nlinarith
  have hP : 16 * (S + 4) * (156000 * (1 + (1 + 8 * Real.log q) / Real.log 2)) ≤
      16 * (2 * q + 6) * (156000 * (11 * L)) := by
    refine mul_le_mul (by linarith) (by linarith) (by positivity) (by nlinarith)
  have hqL : 2 * L ≤ q * L := mul_le_mul_of_nonneg_right hq' (by linarith)
  have hqL' : (q : ℝ) ≤ q * L := le_mul_of_one_le_right (by linarith) hL
  nlinarith

end B0150
