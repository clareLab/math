module

public import B0176.Rank.InnerRank
public import B0176.Valuation.Incoherence
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Topology.Order.MonotoneConvergence

@[expose] public section

noncomputable section

namespace B0176

open Finset Filter Topology

universe u v w

theorem exists_first_min {α : Type*} [LinearOrder α] (W : ℕ → α) (N : ℕ)
    (hN : ∀ j, N < j → W 0 ≤ W j) : ∃ i, (∀ j, W i ≤ W j) ∧ ∀ j < i, W i < W j := by
  classical
  obtain ⟨i₀, -, hi₀⟩ := exists_min_image (range (N + 1)) W ⟨0, by simp⟩
  have hmin : ∀ j, W i₀ ≤ W j := by
    intro j
    by_cases hj : j ≤ N
    · exact hi₀ j (mem_range.mpr (by omega))
    · exact le_trans (hi₀ 0 (by simp)) (hN j (by omega))
  have hex : ∃ i, W i ≤ W i₀ := ⟨i₀, le_rfl⟩
  refine ⟨Nat.find hex, fun j => le_trans (Nat.find_spec hex) (hmin j), fun j hj => ?_⟩
  exact lt_of_le_of_lt (Nat.find_spec hex) (not_le.mp (Nat.find_min hex hj))

section General

variable {K : Type u} [Field K] {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] (v : AddValuation K (WithTop Γ))

theorem coe_coeff_mul (a b : PowerSeries (integer v)) (n : ℕ) :
    ((PowerSeries.coeff n (a * b) : integer v) : K) =
      ∑ i ∈ range (n + 1), ((PowerSeries.coeff i a : integer v) : K) *
        ((PowerSeries.coeff (n - i) b : integer v) : K) := by
  rw [Series.coeff_powerSeries_mul]
  push_cast
  rfl

theorem le_val_coeff_mul {μ : WithTop Γ} (a b : PowerSeries (integer v))
    (ha : ∀ i, μ ≤ v ((PowerSeries.coeff i a : integer v) : K)) (n : ℕ) :
    μ ≤ v ((PowerSeries.coeff n (a * b) : integer v) : K) := by
  rw [coe_coeff_mul]
  refine v.map_le_sum fun i _ => ?_
  rw [v.map_mul]
  exact le_add_of_le_of_nonneg (ha i) (PowerSeries.coeff (n - i) b).2

end General

section Rational

variable {K : Type u} [Field K] (v : AddValuation K (WithTop ℚ))

theorem weight_add (x y : WithTop ℚ) (p q : ℚ) :
    x + (p : WithTop ℚ) + (y + (q : WithTop ℚ)) = x + y + ((p + q : ℚ) : WithTop ℚ) := by
  rw [WithTop.coe_add]
  exact add_add_add_comm x _ y _

theorem val_coeff_zero_le_val_coeff {a b : PowerSeries (integer v)} {t : integer v}
    (ht : (t : K) ≠ 0) (hab : a * b = PowerSeries.C t) (i : ℕ) :
    v ((PowerSeries.coeff 0 a : integer v) : K) ≤ v ((PowerSeries.coeff i a : integer v) : K) := by
  have h0 : ((PowerSeries.coeff 0 a : integer v) : K) * (PowerSeries.coeff 0 b : integer v) =
      (t : K) := by
    have h := congrArg (fun z => ((PowerSeries.coeff 0 z : integer v) : K)) hab
    simp only [coe_coeff_mul, PowerSeries.coeff_zero_C] at h
    simpa using h
  have ha0 : ((PowerSeries.coeff 0 a : integer v) : K) ≠ 0 := left_ne_zero_of_mul (h0 ▸ ht)
  have hb0 : ((PowerSeries.coeff 0 b : integer v) : K) ≠ 0 := right_ne_zero_of_mul (h0 ▸ ht)
  obtain ⟨p, hp⟩ := WithTop.ne_top_iff_exists.mp ((v.ne_top_iff).mpr ha0)
  obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.mp ((v.ne_top_iff).mpr hb0)
  by_contra hlt
  replace hlt := not_le.mp hlt
  rw [← hp] at hlt
  obtain ⟨αi, hαi⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
  rw [← hαi, WithTop.coe_lt_coe] at hlt
  have hi0 : i ≠ 0 := by
    rintro rfl
    rw [← hp] at hαi
    rw [WithTop.coe_inj.mp hαi] at hlt
    exact lt_irrefl _ hlt
  set ε : ℚ := (p - αi) / (i + 1) with hεdef
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  have hεi : ε * i < p - αi := by
    rw [hεdef, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  let W : PowerSeries (integer v) → ℕ → WithTop ℚ := fun c j =>
    v ((PowerSeries.coeff j c : integer v) : K) + ((ε * j : ℚ) : WithTop ℚ)
  let Wa := W a
  let Wb := W b
  have hWa0 : Wa 0 = p := by
    show v ((PowerSeries.coeff 0 a : integer v) : K) + ((ε * ((0 : ℕ) : ℚ) : ℚ) : WithTop ℚ) = p
    rw [← hp]
    simp
  have hWb0 : Wb 0 = q := by
    show v ((PowerSeries.coeff 0 b : integer v) : K) + ((ε * ((0 : ℕ) : ℚ) : ℚ) : WithTop ℚ) = q
    rw [← hq]
    simp
  have hfar : ∀ (c : PowerSeries (integer v)) (r : ℚ), ∃ N : ℕ, ∀ j, N < j →
      (r : WithTop ℚ) ≤ W c j := by
    intro c r
    obtain ⟨N, hN⟩ := exists_nat_gt (r / ε)
    refine ⟨N, fun j hj => ?_⟩
    have hj' : r < ε * j := by
      rw [div_lt_iff₀ hε] at hN
      have : (N : ℚ) < j := by exact_mod_cast hj
      nlinarith
    calc (r : WithTop ℚ) ≤ ((ε * j : ℚ) : WithTop ℚ) := WithTop.coe_le_coe.mpr hj'.le
      _ = 0 + ((ε * j : ℚ) : WithTop ℚ) := (zero_add _).symm
      _ ≤ _ := add_le_add (PowerSeries.coeff j c).2 le_rfl
  obtain ⟨Na, hNa⟩ := hfar a p
  obtain ⟨Nb, hNb⟩ := hfar b q
  obtain ⟨ia, hia, hia'⟩ := exists_first_min Wa Na fun j hj => hWa0 ▸ hNa j hj
  obtain ⟨jb, hjb, hjb'⟩ := exists_first_min Wb Nb fun j hj => hWb0 ▸ hNb j hj
  have hWai : Wa i < Wa 0 := by
    rw [hWa0]
    show v ((PowerSeries.coeff i a : integer v) : K) + ((ε * i : ℚ) : WithTop ℚ) < p
    rw [← hαi, ← WithTop.coe_add, WithTop.coe_lt_coe]
    linarith
  have hia0 : ia ≠ 0 := by
    rintro rfl
    exact absurd (lt_of_le_of_lt (hia i) hWai) (lt_irrefl _)
  have hma : Wa ia ≠ ⊤ := ne_top_of_le_ne_top (by rw [hWa0]; exact WithTop.coe_ne_top) (hia 0)
  have hmb : Wb jb ≠ ⊤ := ne_top_of_le_ne_top (by rw [hWb0]; exact WithTop.coe_ne_top) (hjb 0)
  set n := ia + jb with hn
  let T : ℕ → K := fun k =>
    ((PowerSeries.coeff k a : integer v) : K) * ((PowerSeries.coeff (n - k) b : integer v) : K)
  have hWT : ∀ k, k ≤ n → Wa k + Wb (n - k) = v (T k) + ((ε * n : ℚ) : WithTop ℚ) := by
    intro k hk
    show v ((PowerSeries.coeff k a : integer v) : K) + ((ε * k : ℚ) : WithTop ℚ) +
        (v ((PowerSeries.coeff (n - k) b : integer v) : K) +
          ((ε * ((n - k : ℕ) : ℚ) : ℚ) : WithTop ℚ)) = _
    rw [weight_add, v.map_mul, Nat.cast_sub hk, ← mul_add, add_sub_cancel]
  have hTia : v (T ia) ≠ ⊤ := by
    have h1 := hWT ia (by omega)
    rw [show n - ia = jb by omega] at h1
    intro htop
    rw [htop, WithTop.top_add] at h1
    exact WithTop.add_ne_top.mpr ⟨hma, hmb⟩ h1
  have hlt' : ∀ k ∈ (range (n + 1)).erase ia, v (T ia) < v (T k) := by
    intro k hk
    obtain ⟨hkia, hk⟩ := mem_erase.mp hk
    have hkn : k ≤ n := by have := mem_range.mp hk; omega
    have hsum : Wa ia + Wb jb < Wa k + Wb (n - k) := by
      rcases lt_or_gt_of_ne hkia with h | h
      · calc Wa ia + Wb jb < Wa k + Wb jb := (WithTop.add_lt_add_iff_right hmb).mpr (hia' k h)
          _ ≤ Wa k + Wb (n - k) := add_le_add le_rfl (hjb _)
      · calc Wa ia + Wb jb < Wa ia + Wb (n - k) :=
            (WithTop.add_lt_add_iff_left hma).mpr (hjb' _ (by omega))
          _ ≤ Wa k + Wb (n - k) := add_le_add (hia k) le_rfl
    have e1 := hWT ia (by omega)
    rw [show n - ia = jb by omega] at e1
    rw [e1, hWT k hkn] at hsum
    exact (WithTop.add_lt_add_iff_right WithTop.coe_ne_top).mp hsum
  have hcoef : ∑ k ∈ range (n + 1), T k = 0 := by
    have h := congrArg (fun z => ((PowerSeries.coeff n z : integer v) : K)) hab
    have hn0 : n ≠ 0 := by omega
    simp only [coe_coeff_mul, PowerSeries.coeff_C, hn0, ↓reduceIte] at h
    simpa using h
  rw [← add_sum_erase _ _ (mem_range.mpr (by omega : ia < n + 1))] at hcoef
  have hrest := v.map_lt_sum hTia hlt'
  have h2 := v.map_add_eq_of_lt_left hrest
  rw [hcoef, v.map_zero] at h2
  exact hTia h2.symm

theorem not_exists_factor {t : integer v} (ht0 : (t : K) ≠ 0) (ht : v (t : K) = 1) {α : ℝ}
    (hα : Irrational α) {r s : ℕ → ℝ} (hrα : Tendsto r atTop (𝓝 α))
    (hsα : Tendsto s atTop (𝓝 (1 - α))) {f g : PowerSeries (integer v)}
    (hf : ∀ n, ∃ q : ℚ, v ((PowerSeries.coeff n f : integer v) : K) = q ∧ (q : ℝ) = r n)
    (hg : ∀ n, ∃ q : ℚ, v ((PowerSeries.coeff n g : integer v) : K) = q ∧ (q : ℝ) = s n)
    (a₁ b₁ a₂ b₂ : PowerSeries (integer v)) (h₁ : PowerSeries.C t = a₁ * b₁)
    (h₂ : f = a₁ * b₂) (h₃ : g = a₂ * b₁) : False := by
  have hA := val_coeff_zero_le_val_coeff v ht0 h₁.symm
  have hB := val_coeff_zero_le_val_coeff v ht0 ((mul_comm b₁ a₁).trans h₁.symm)
  have h0 : ((PowerSeries.coeff 0 a₁ : integer v) : K) * (PowerSeries.coeff 0 b₁ : integer v) =
      (t : K) := by
    have h := congrArg (fun z => ((PowerSeries.coeff 0 z : integer v) : K)) h₁
    simp only [coe_coeff_mul, PowerSeries.coeff_zero_C] at h
    simpa using h.symm
  have ha0 : ((PowerSeries.coeff 0 a₁ : integer v) : K) ≠ 0 := left_ne_zero_of_mul (h0 ▸ ht0)
  have hb0 : ((PowerSeries.coeff 0 b₁ : integer v) : K) ≠ 0 := right_ne_zero_of_mul (h0 ▸ ht0)
  obtain ⟨p, hp⟩ := WithTop.ne_top_iff_exists.mp ((v.ne_top_iff).mpr ha0)
  obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.mp ((v.ne_top_iff).mpr hb0)
  have hpq : p + q = 1 := by
    have h := congrArg v h0
    rw [v.map_mul, ← hp, ← hq, ht, ← WithTop.coe_add] at h
    exact_mod_cast h
  have hfp : ∀ n, (p : ℝ) ≤ r n := by
    intro n
    obtain ⟨qn, hqn, hqr⟩ := hf n
    have h := le_val_coeff_mul v a₁ b₂ (fun i => hp ▸ hA i) n
    rw [← h₂, hqn, WithTop.coe_le_coe] at h
    rw [← hqr]
    exact_mod_cast h
  have hgq : ∀ n, (q : ℝ) ≤ s n := by
    intro n
    obtain ⟨qn, hqn, hqr⟩ := hg n
    have h := le_val_coeff_mul v b₁ a₂ (fun i => hq ▸ hB i) n
    rw [mul_comm, ← h₃, hqn, WithTop.coe_le_coe] at h
    rw [← hqr]
    exact_mod_cast h
  have h1 : (p : ℝ) ≤ α := ge_of_tendsto' hrα hfp
  have h2 : (q : ℝ) ≤ 1 - α := ge_of_tendsto' hsα hgq
  have hpq' : (p : ℝ) + q = 1 := by exact_mod_cast hpq
  exact hα ⟨p, by linarith⟩

theorem rationalExample : Statements.RationalExample := by
  intro K _ v t α r s f g ht hα hα0 hα1 hr hs hrα hsα hf hg
  have ht0 : (t : K) ≠ 0 := by
    intro h
    rw [h, v.map_zero] at ht
    exact WithTop.top_ne_coe ht
  have hcoef : ∀ i j, (1 : WithTop ℚ) ≤ v ((PowerSeries.coeff i f : integer v) : K) +
      v ((PowerSeries.coeff j g : integer v) : K) := by
    intro i j
    obtain ⟨qi, hqi, hri⟩ := hf i
    obtain ⟨qj, hqj, hsj⟩ := hg j
    have h1 : α ≤ r i := hr.le_of_tendsto hrα i
    have h2 : 1 - α ≤ s j := hs.le_of_tendsto hsα j
    have h3 : (1 : ℚ) ≤ qi + qj := by
      have : (1 : ℝ) ≤ (qi : ℝ) + qj := by linarith
      exact_mod_cast this
    rw [hqi, hqj, ← WithTop.coe_add, ← WithTop.coe_one, WithTop.coe_le_coe]
    exact h3
  have hdiv : ∀ n, ((PowerSeries.coeff n (f * g) : integer v) : K) * (t : K)⁻¹ ∈ integer v := by
    intro n
    show 0 ≤ v (((PowerSeries.coeff n (f * g) : integer v) : K) * (t : K)⁻¹)
    refine nonneg_of_le_mul v (y := (t : K)) (by rw [ht]; exact WithTop.coe_ne_top) ?_
    rw [inv_mul_cancel_right₀ ht0, ht, coe_coeff_mul]
    refine v.map_le_sum fun i _ => ?_
    rw [v.map_mul]
    exact hcoef i (n - i)
  let h : PowerSeries (integer v) := PowerSeries.mk fun n => ⟨_, hdiv n⟩
  have hh : PowerSeries.C t * h = f * g := by
    refine PowerSeries.ext fun n => ?_
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    apply Subtype.ext
    show (t : K) * (((PowerSeries.coeff n (f * g) : integer v) : K) * (t : K)⁻¹) = _
    rw [mul_comm, inv_mul_cancel_right₀ ht0]
  refine ⟨h, hh, fun X x => ?_⟩
  intro ι A y
  let A₀ : Mat (PowerSeries (integer v)) 2 2 := !![PowerSeries.C t, f; g, h]
  let y₀ : Mat (PowerSeries (integer v)) 2 1 := !![-f; PowerSeries.C t]
  let φ : PowerSeries (integer v) →+* Series (integer v) X := Series.ofPowerSeriesHom x
  have hA : A = A₀.map φ := by
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> rfl
  have hy : y = y₀.map φ := by
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j
    · show -Series.ofPowerSeries x f = Series.ofPowerSeriesHom x (-f)
      rw [map_neg]
      rfl
    · rfl
  have hφ := Series.restrictToLetter_ofPowerSeries (B := integer v) x
  have hrank : innerRank A₀ = 2 := by
    refine le_antisymm (innerRank_le_width A₀) (le_innerRank fun s P Q hPQ => ?_)
    by_contra hs
    replace hs := not_le.mp hs
    interval_cases s
    · have h0 : PowerSeries.C t = 0 :=
        congrFun (congrFun (eq_zero_of_eq_mul_width_zero P Q hPQ) 0) 0
      exact ht0 (by simpa using congrArg PowerSeries.constantCoeff h0)
    · have e : ∀ i j, A₀ i j = P i 0 * Q 0 j := fun i j => by
        rw [hPQ, Matrix.mul_apply, Fin.sum_univ_one]
      exact not_exists_factor v ht0 ht hα hrα hsα hf hg (P 0 0) (Q 0 0) (P 1 0) (Q 0 1)
        (e 0 0) (e 0 1) (e 1 0)
  have hAy : A₀ * y₀ = 0 := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j
    · show PowerSeries.C t * -f + f * PowerSeries.C t = 0
      ring
    · show g * -f + h * PowerSeries.C t = 0
      linear_combination hh
  have hrankK : innerRank (A₀.map (PowerSeries.map (integer v).subtype)) = 1 := by
    have hC : PowerSeries.C (t : K)⁻¹ * PowerSeries.C (t : K) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ ht0, map_one]
    have hhK : PowerSeries.C (t : K) * PowerSeries.map (integer v).subtype h =
        PowerSeries.map (integer v).subtype f * PowerSeries.map (integer v).subtype g := by
      have := congrArg (PowerSeries.map (integer v).subtype) hh
      rwa [map_mul, map_mul, PowerSeries.map_C] at this
    refine le_antisymm (innerRank_le_of_eq_mul
      !![1; PowerSeries.C (t : K)⁻¹ * PowerSeries.map (integer v).subtype g]
      !![PowerSeries.C (t : K), PowerSeries.map (integer v).subtype f] ?_)
      (one_le_innerRank (i := 0) (j := 0) ?_)
    · refine Matrix.ext fun i j => ?_
      rw [Matrix.mul_apply, Fin.sum_univ_one]
      fin_cases i <;> fin_cases j
      · show PowerSeries.map (integer v).subtype (PowerSeries.C t) = 1 * PowerSeries.C (t : K)
        rw [PowerSeries.map_C, one_mul]
        rfl
      · show PowerSeries.map (integer v).subtype f = 1 * PowerSeries.map (integer v).subtype f
        rw [one_mul]
      · show PowerSeries.map (integer v).subtype g =
          PowerSeries.C (t : K)⁻¹ * PowerSeries.map (integer v).subtype g * PowerSeries.C (t : K)
        linear_combination (-(PowerSeries.map (integer v).subtype g)) * hC
      · show PowerSeries.map (integer v).subtype h = PowerSeries.C (t : K)⁻¹ *
          PowerSeries.map (integer v).subtype g * PowerSeries.map (integer v).subtype f
        linear_combination (-(PowerSeries.map (integer v).subtype h)) * hC +
          PowerSeries.C (t : K)⁻¹ * hhK
    · show PowerSeries.map (integer v).subtype (PowerSeries.C t) ≠ 0
      rw [PowerSeries.map_C]
      intro h0
      exact ht0 (by simpa using congrArg PowerSeries.constantCoeff h0)
  have hmapK : A.map (Series.map (Subtype.val : integer v → K)) =
      (A₀.map (PowerSeries.map (integer v).subtype)).map (Series.ofPowerSeriesHom x) := by
    rw [hA]
    refine Matrix.ext fun i j => ?_
    exact Series.map_ofPowerSeries (integer v).subtype x (A₀ i j)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hA, innerRank_map_eq_of_leftInverse φ (Series.restrictToLetter x) hφ, hrank]
  · intro h0
    have h1 : Series.ofPowerSeriesHom x (PowerSeries.C t) = 0 := by
      rw [hy] at h0
      exact congrFun (congrFun h0 1) 0
    have h2 := congrArg (fun z => PowerSeries.constantCoeff (Series.restrictToLetter x z)) h1
    simp only [Series.ofPowerSeriesHom_apply, Series.restrictToLetter_ofPowerSeries,
      PowerSeries.constantCoeff_C, map_zero] at h2
    exact ht0 (by simp [h2])
  · rw [hA, hy, ← Matrix.map_mul, hAy, Matrix.map_zero _ (map_zero φ)]
  · rw [hmapK, innerRank_map_eq_of_leftInverse _ (Series.restrictToLetter x)
      (Series.restrictToLetter_ofPowerSeries x), hrankK]

end Rational

end B0176
