module

public import B0088.Sparsification.Potential
public import B0088.Kernel.Representation
public import B0088.Statements.Main

@[expose] public section

namespace B0088

open Finset

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
theorem exists_sparsifier (hN : 1 < Fintype.card G) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {m : ℕ} (s : Fin m → G) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ w' : Fin m → ℝ, (∀ i, 0 ≤ w' i) ∧ (∀ i, w i = 0 → w' i = 0) ∧
      ((univ.filter fun i => w' i ≠ 0).card : ℝ) ≤
        2 ^ 76 * Real.log (Fintype.card G) / ε ^ 2 ∧
      ∀ d : G → ℝ, IsNegativeType d →
        (1 - ε) * ∑ i, w i * d (s i) ≤ ∑ i, w' i * d (s i) ∧
        ∑ i, w' i * d (s i) ≤ (1 + ε) * ∑ i, w i * d (s i) := by
  classical
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log (Fintype.card G) := ⟨_, rfl⟩
  rw [← hL]
  have hL0 : 0 < L := by rw [hL]; exact Real.log_pos (by exact_mod_cast hN)
  have hL2 : 1 / 2 < L := by
    rw [hL]
    have h2 : Real.log 2 ≤ Real.log (Fintype.card G) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hN)
    have := Real.log_two_gt_d9
    linarith
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 ^ 76 * L / ε ^ 2 := ⟨_, rfl⟩
  rw [← hM]
  have hM0 : 0 < M := by rw [hM]; positivity
  have hM2 : 2 < M := by
    rw [hM, lt_div_iff₀ (by positivity)]
    have : ε ^ 2 < 1 := by nlinarith
    nlinarith
  have hLM : √(L / M) = ε / 2 ^ 38 := by
    have e : L / M = (ε / 2 ^ 38) ^ 2 := by rw [hM]; field_simp
    rw [e, Real.sqrt_sq (by positivity)]
  set M₁ : ℝ := 127 / 128 * M with hM₁
  have hM₁0 : 0 < M₁ := by positivity
  set B : ℝ := 512 * 2 ^ 27 * √L with hBdef
  have hB0 : 0 ≤ B := by positivity
  have hβ : 1 / 256 ≤ √(128 / 127 : ℝ) - 1 := by
    have : (257 / 256 : ℝ) ≤ √(128 / 127) := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  set Φ : ℝ → ℝ := sparsificationPotential B M₁ with hΦ
  have hΦ0 : ∀ y, 0 ≤ Φ y := sparsificationPotential_nonneg hB0 hM₁0
  have hΦε : ∀ y, Φ y ≤ ε / 2 := by
    intro y
    refine (sparsificationPotential_le hB0 hM₁0 y).trans ?_
    have hs : √M ≤ 2 * √M₁ := by
      rw [hM₁, Real.sqrt_mul (by norm_num), ← mul_assoc]
      have : (1 / 2 : ℝ) ≤ √(127 / 128) := Real.le_sqrt_of_sq_le (by norm_num)
      nlinarith [Real.sqrt_nonneg M]
    have hsM : 0 < √M := Real.sqrt_pos.mpr hM0
    have hsM1 : 0 < √M₁ := Real.sqrt_pos.mpr hM₁0
    have hdiv : √L / √M = ε / 2 ^ 38 := by rw [← Real.sqrt_div hL0.le, hLM]
    calc B * (1 / √M₁) ≤ B * (2 / √M) := by
          refine mul_le_mul_of_nonneg_left ?_ hB0
          rw [div_le_div_iff₀ hsM1 hsM]
          linarith
      _ = 2 ^ 37 * (√L / √M) := by rw [hBdef]; ring
      _ = ε / 2 := by rw [hdiv]; ring
  have claim : ∀ k : ℕ, ∀ w : Fin m → ℝ, (∀ i, 0 ≤ w i) →
      (univ.filter fun i => w i ≠ 0).card ≤ k →
      ∃ w' : Fin m → ℝ, (∀ i, 0 ≤ w' i) ∧ (∀ i, w i = 0 → w' i = 0) ∧
        ((univ.filter fun i => w' i ≠ 0).card : ℝ) ≤ M ∧
        ∀ d : G → ℝ, IsNegativeType d →
          Real.exp (-Φ (univ.filter fun i => w i ≠ 0).card) * ∑ i, w i * d (s i) ≤
            ∑ i, w' i * d (s i) ∧
          ∑ i, w' i * d (s i) ≤
            Real.exp (Φ (univ.filter fun i => w i ≠ 0).card) * ∑ i, w i * d (s i) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    intro w hw hk
    set c := (univ.filter fun i => w i ≠ 0).card
    have hE : ∀ d : G → ℝ, IsNegativeType d → 0 ≤ ∑ i, w i * d (s i) :=
      fun d hd => sum_nonneg fun i _ => mul_nonneg (hw i) (hd.nonneg _)
    by_cases hcM : (c : ℝ) ≤ M
    · refine ⟨w, hw, fun i h => h, hcM, fun d hd => ⟨?_, ?_⟩⟩
      · have h1 : Real.exp (-Φ c) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hΦ0 c])
        nlinarith [hE d hd]
      · have h1 : 1 ≤ Real.exp (Φ c) := Real.one_le_exp (hΦ0 c)
        nlinarith [hE d hd]
    push Not at hcM
    have hc2 : 2 ≤ c := by
      have : (2 : ℝ) < c := lt_trans hM2 hcM
      exact_mod_cast this.le
    obtain ⟨w'', hw''0, hw''s, hw''c, hw''d⟩ := exists_halving hN s w hw hc2
    rw [← hL] at hw''d
    set c'' := (univ.filter fun i => w'' i ≠ 0).card
    have hc0 : (0 : ℝ) < c := lt_trans hM0 hcM
    have hlt : c'' < c := by
      have : (c'' : ℝ) < c :=
        lt_of_le_of_lt hw''c ((mul_lt_iff_lt_one_left hc0).mpr (by norm_num))
      exact_mod_cast this
    obtain ⟨w', hw'0, hw's, hw'c, hw'd⟩ := ih c'' (lt_of_lt_of_le hlt hk) w'' hw''0 le_rfl
    set a : ℝ := 2 ^ 27 * √(L / c) with hadef
    have ha0 : 0 ≤ a := by positivity
    have ha1 : a ≤ 1 / 2 := by
      have h1 : √(L / c) ≤ √(L / M) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hL0.le hM0 hcM.le)
      rw [hLM] at h1
      rw [hadef]
      have : (2 : ℝ) ^ 27 * (ε / 2 ^ 38) ≤ 1 / 2 := by
        rw [mul_div_assoc']
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans this
    have hpot : Φ c'' + 2 * a ≤ Φ c := by
      have h1 : Φ c'' ≤ Φ (127 / 128 * c) := sparsificationPotential_mono hB0 hM₁0 hw''c
      have h2 := sparsificationPotential_step (B := B) (c := (c : ℝ)) (a := 2 * a) hM₁0
        (by rw [hM₁]; linarith) (by
          have e : 2 * a * √c = 2 * 2 ^ 27 * √L := by
            rw [hadef, Real.sqrt_div hL0.le, mul_assoc, mul_assoc,
              div_mul_cancel₀ _ (Real.sqrt_pos.mpr hc0).ne']
            ring
          rw [e, hBdef]
          have : 0 ≤ √L := Real.sqrt_nonneg L
          nlinarith)
      simp only [hΦ] at h1 ⊢
      linarith
    refine ⟨w', hw'0, fun i h => hw's i (hw''s i h), hw'c, fun d hd => ?_⟩
    obtain ⟨h1, h2⟩ := hw'd d hd
    have h3 := hw''d d hd
    rw [abs_le] at h3
    have hEd := hE d hd
    have hlow : Real.exp (-(2 * a)) * ∑ i, w i * d (s i) ≤ ∑ i, w'' i * d (s i) := by
      have := exp_neg_two_mul_le ha0 ha1
      nlinarith
    have hup : ∑ i, w'' i * d (s i) ≤ Real.exp (2 * a) * ∑ i, w i * d (s i) := by
      have := one_add_le_exp_two_mul ha0
      nlinarith
    constructor
    · calc Real.exp (-Φ c) * ∑ i, w i * d (s i)
          ≤ Real.exp (-Φ c'') * (Real.exp (-(2 * a)) * ∑ i, w i * d (s i)) := by
            rw [← mul_assoc, ← Real.exp_add]
            exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hEd
        _ ≤ Real.exp (-Φ c'') * ∑ i, w'' i * d (s i) :=
            mul_le_mul_of_nonneg_left hlow (Real.exp_pos _).le
        _ ≤ _ := h1
    · calc ∑ i, w' i * d (s i) ≤ Real.exp (Φ c'') * ∑ i, w'' i * d (s i) := h2
        _ ≤ Real.exp (Φ c'') * (Real.exp (2 * a) * ∑ i, w i * d (s i)) :=
            mul_le_mul_of_nonneg_left hup (Real.exp_pos _).le
        _ ≤ Real.exp (Φ c) * ∑ i, w i * d (s i) := by
            rw [← mul_assoc, ← Real.exp_add]
            exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hEd
  obtain ⟨w', hw'0, hw's, hw'c, hw'd⟩ := claim _ w hw le_rfl
  refine ⟨w', hw'0, hw's, hw'c, fun d hd => ?_⟩
  obtain ⟨h1, h2⟩ := hw'd d hd
  have hEd : 0 ≤ ∑ i, w i * d (s i) := sum_nonneg fun i _ => mul_nonneg (hw i) (hd.nonneg _)
  set c := (univ.filter fun i => w i ≠ 0).card
  have hle1 : Real.exp (-(ε / 2)) ≤ Real.exp (-Φ c) :=
    Real.exp_le_exp.mpr (by linarith [hΦε c])
  have hle2 : Real.exp (Φ c) ≤ Real.exp (ε / 2) := Real.exp_le_exp.mpr (hΦε c)
  constructor
  · calc (1 - ε) * ∑ i, w i * d (s i) ≤ Real.exp (-(ε / 2)) * ∑ i, w i * d (s i) :=
          mul_le_mul_of_nonneg_right (le_exp_neg_half hε0) hEd
      _ ≤ Real.exp (-Φ c) * ∑ i, w i * d (s i) := mul_le_mul_of_nonneg_right hle1 hEd
      _ ≤ _ := h1
  · calc ∑ i, w' i * d (s i) ≤ Real.exp (Φ c) * ∑ i, w i * d (s i) := h2
      _ ≤ Real.exp (ε / 2) * ∑ i, w i * d (s i) := mul_le_mul_of_nonneg_right hle2 hEd
      _ ≤ (1 + ε) * ∑ i, w i * d (s i) :=
          mul_le_mul_of_nonneg_right (exp_half_le hε0 hε1) hEd

theorem logarithmic_cayley_sparsifiers : Statements.LogarithmicCayleySparsifiers := by
  intro G _ _ hN m s w hw ε hε0 hε1
  classical
  obtain ⟨w', hw'0, hw's, hw'c, hw'd⟩ := exists_sparsifier hN hε0 hε1 s w hw
  refine ⟨w', hw'0, hw's, hw'c, ?_⟩
  intro H _ _ _ π v
  exact hw'd _ (isNegativeType_representation π v)

end B0088
