module

public import B0198.Moment.Arith.SupportCounts
public import B0198.Arithmetic.Mertens
public import B0198.Arithmetic.ModulusLog
public import Mathlib.Analysis.Complex.Exponential

@[expose] public section

namespace B0198.Moment.Arith

open B0198.Arithmetic B0198.Twists NumberField Finset Filter Topology
open scoped Classical

theorem pow_div_factorial_le_quarter {σ : ℝ} (hσ : 0 ≤ σ) (l : ℕ)
    (hl : 4 * Real.exp 1 * σ ≤ l) : σ ^ l / l.factorial ≤ (1 / 4) ^ l := by
  rcases Nat.eq_zero_or_pos l with rfl | hl0
  · simp
  have hlr : (0 : ℝ) < l := by exact_mod_cast hl0
  have hfac : (l : ℝ) ^ l / l.factorial ≤ Real.exp l :=
    Real.pow_div_factorial_le_exp _ hlr.le l
  have hf : (0 : ℝ) < l.factorial := by exact_mod_cast Nat.factorial_pos l
  have hσl : σ ≤ l / (4 * Real.exp 1) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hexp : Real.exp l = Real.exp 1 ^ l := by
    rw [← Real.exp_nat_mul, mul_one]
  calc σ ^ l / l.factorial ≤ (l / (4 * Real.exp 1)) ^ l / l.factorial := by
        gcongr
    _ = (l : ℝ) ^ l / l.factorial / (4 * Real.exp 1) ^ l := by
        rw [div_pow]
        ring
    _ ≤ Real.exp 1 ^ l / (4 * Real.exp 1) ^ l := by
        rw [← hexp]
        gcongr
    _ = (1 / 4) ^ l := by
        rw [mul_pow, one_div, inv_pow]
        field_simp

theorem pow_mul_quarter_le {x : ℝ} (hx : 0 ≤ x) (n l : ℕ) (hl : x ≤ l) :
    x ^ n * (1 / 4) ^ l ≤ n.factorial := by
  have h1 : x ^ n / n.factorial ≤ Real.exp x := Real.pow_div_factorial_le_exp _ hx n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [div_le_iff₀ hf] at h1
  have h2 : Real.exp x ≤ Real.exp 1 ^ l := by
    rw [← Real.exp_nat_mul, mul_one]
    exact Real.exp_le_exp.mpr hl
  have h3 : Real.exp 1 ^ l * (1 / 4) ^ l ≤ 1 := by
    rw [← mul_pow]
    apply pow_le_one₀ (by positivity)
    have := Real.exp_one_lt_d9
    linarith
  have h4 : (0 : ℝ) ≤ (1 / 4) ^ l := by positivity
  calc x ^ n * (1 / 4) ^ l ≤ Real.exp x * n.factorial * (1 / 4) ^ l :=
        mul_le_mul_of_nonneg_right h1 h4
    _ ≤ Real.exp 1 ^ l * n.factorial * (1 / 4) ^ l := by gcongr
    _ = (Real.exp 1 ^ l * (1 / 4) ^ l) * n.factorial := by ring
    _ ≤ 1 * n.factorial := mul_le_mul_of_nonneg_right h3 hf.le
    _ = n.factorial := one_mul _

variable {F : Type} [Field F] [NumberField F]

theorem card_many_primes_le (S : Finset (PrimeIdeal F))
    (hS : ∀ p : PrimeIdeal F, (2 : 𝓞 F) ∈ p.asIdeal → p ∈ S) :
    ∃ A : ℝ, 0 < A ∧ ∀ M : ℕ, ∀ᶠ X : ℕ in atTop,
      ({a | a ∈ sample (Set.univ : Set (SquareClass F)) X ∧
          23 * Real.log (Real.log X) < (supportFinset S a).card}.ncard : ℝ) *
        Real.log (Real.log X) ^ M ≤ A * M.factorial * X := by
  obtain ⟨A, hA, hcount⟩ := card_sample_intersection_le S hS
  obtain ⟨CM, hCM, hmer⟩ := mertens F
  refine ⟨A, hA, fun M => ?_⟩
  have hb : Tendsto (fun X : ℕ => Real.log (Real.log X)) atTop atTop :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 3, hb.eventually_ge_atTop (4 * Real.exp 1 * CM + 1)]
    with X hX3 hbX
  set b := Real.log (Real.log X) with hbdef
  have hX3' : (3 : ℝ) ≤ X := by exact_mod_cast hX3
  have he1 : 0 < Real.exp 1 := Real.exp_pos 1
  have hb0 : 0 ≤ b := le_trans (by positivity) hbX
  set l := ⌈23 * b⌉₊ with hl
  set P := primesUpTo F X with hP
  have hsub : {a | a ∈ sample (Set.univ : Set (SquareClass F)) X ∧
      23 * b < (supportFinset S a).card} ⊆
      {a | a ∈ sample (Set.univ : Set (SquareClass F)) X ∧ l ≤ (P ∩ supportFinset S a).card} := by
    rintro a ⟨ha, hlt⟩
    refine ⟨ha, ?_⟩
    have hsP : supportFinset S a ⊆ P := by
      intro p hp
      rw [hP, mem_primesUpTo (Nat.cast_nonneg X)]
      exact (primeNorm_le_supportNorm hp).trans (supportNorm_supportFinset_le S hS X a ha.2)
    rw [Finset.inter_eq_right.mpr hsP]
    exact Nat.ceil_le.mpr hlt.le
  have hfinB := (sample_finite (F := F) X).subset fun a (ha : a ∈ {a | a ∈ sample
    (Set.univ : Set (SquareClass F)) X ∧ l ≤ (P ∩ supportFinset S a).card}) => ha.1
  have hle := Set.ncard_le_ncard hsub hfinB
  have hσ : ∑ p ∈ P, (primeNorm p)⁻¹ ≤ b + CM := by
    have h1 := (abs_le.mp (hmer X hX3')).2
    have e : reciprocalSum (fun _ : PrimeIdeal F => True) X = ∑ p ∈ P, (primeNorm p)⁻¹ := by
      unfold reciprocalSum
      congr 1
      ext p
      simp only [Finset.mem_filter, and_true, hP]
    rw [e] at h1
    linarith
  have hσ0 : 0 ≤ ∑ p ∈ P, (primeNorm p)⁻¹ :=
    Finset.sum_nonneg fun p _ => (inv_pos.mpr (primeNorm_pos p)).le
  have hl23 : 23 * b ≤ l := Nat.le_ceil _
  have hcond : 4 * Real.exp 1 * ∑ p ∈ P, (primeNorm p)⁻¹ ≤ l := by
    have h4e : 4 * Real.exp 1 ≤ 11 := by
      have := Real.exp_one_lt_d9
      linarith
    have h1 : 4 * Real.exp 1 * ∑ p ∈ P, (primeNorm p)⁻¹ ≤ 4 * Real.exp 1 * (b + CM) :=
      mul_le_mul_of_nonneg_left hσ (by positivity)
    nlinarith
  have htail := pow_div_factorial_le_quarter hσ0 l hcond
  have hc := hcount X P l
  have hbM := pow_mul_quarter_le hb0 M l (by linarith)
  have hAX : (0 : ℝ) ≤ A * X := by positivity
  have hbM0 : (0 : ℝ) ≤ b ^ M := pow_nonneg hb0 M
  calc _ ≤ ({a | a ∈ sample (Set.univ : Set (SquareClass F)) X ∧
          l ≤ (P ∩ supportFinset S a).card}.ncard : ℝ) * b ^ M :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hbM0
    _ ≤ (A * X * (∑ p ∈ P, (primeNorm p)⁻¹) ^ l / l.factorial) * b ^ M :=
        mul_le_mul_of_nonneg_right hc hbM0
    _ = A * X * ((∑ p ∈ P, (primeNorm p)⁻¹) ^ l / l.factorial) * b ^ M := by ring
    _ ≤ A * X * (1 / 4) ^ l * b ^ M := by gcongr
    _ = A * X * (b ^ M * (1 / 4) ^ l) := by ring
    _ ≤ A * X * M.factorial := mul_le_mul_of_nonneg_left hbM hAX
    _ = A * M.factorial * X := by ring

theorem card_many_small_primes_le (S : Finset (PrimeIdeal F))
    (hS : ∀ p : PrimeIdeal F, (2 : 𝓞 F) ∈ p.asIdeal → p ∈ S) :
    ∃ A : ℝ, 0 < A ∧ ∀ M : ℕ, ∀ᶠ X : ℕ in atTop,
      ({a | a ∈ sample (Set.univ : Set (SquareClass F)) X ∧
          Real.log (Real.log X) ^ (1 / 10 : ℝ) <
            (supportFinset S a ∩ primesUpTo F (Real.exp (Real.log (Real.log X) ^ 8))).card}.ncard
        : ℝ) * Real.log (Real.log X) ^ M ≤ A * (10 * M).factorial * X := by
  obtain ⟨A, hA, hcount⟩ := card_sample_intersection_le S hS
  obtain ⟨B, hB, hmer⟩ := mertens_exp_pow F 8 (by norm_num)
  refine ⟨A, hA, fun M => ?_⟩
  have hb : Tendsto (fun X : ℕ => Real.log (Real.log X)) atTop atTop :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp tendsto_natCast_atTop_atTop
  have hroot : Tendsto (fun b : ℝ => b ^ (1 / 10 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have haff := affine_log_le_quarter (4 * Real.exp 1 * B) (4 * Real.exp 1 * 8 * 10)
  filter_upwards [hb.eventually hmer, hb.eventually ((hroot.eventually haff)),
    hb.eventually_ge_atTop 1] with X hmerX haffX hb1
  set b := Real.log (Real.log X) with hbdef
  set x := b ^ (1 / 10 : ℝ) with hxdef
  have hb0 : 0 ≤ b := by linarith
  have hx0 : 0 ≤ x := Real.rpow_nonneg hb0 _
  have hx1 : 1 ≤ x := Real.one_le_rpow hb1 (by norm_num)
  have hbx : b = x ^ (10 : ℕ) := by
    rw [hxdef, ← Real.rpow_natCast, ← Real.rpow_mul hb0]
    norm_num
  set l := ⌊x⌋₊ + 1 with hl
  set P := primesUpTo F (Real.exp (b ^ 8)) with hP
  have hxl : x ≤ l := by
    rw [hl]
    push_cast
    exact (Nat.lt_floor_add_one x).le
  have hsub : {a | a ∈ sample (Set.univ : Set (SquareClass F)) X ∧
      x < (supportFinset S a ∩ P).card} ⊆
      {a | a ∈ sample (Set.univ : Set (SquareClass F)) X ∧ l ≤ (P ∩ supportFinset S a).card} := by
    rintro a ⟨ha, hlt⟩
    refine ⟨ha, ?_⟩
    rw [Finset.inter_comm]
    exact Nat.succ_le_of_lt ((Nat.floor_lt hx0).mpr hlt)
  have hfinB := (sample_finite (F := F) X).subset fun a (ha : a ∈ {a | a ∈ sample
    (Set.univ : Set (SquareClass F)) X ∧ l ≤ (P ∩ supportFinset S a).card}) => ha.1
  have hle := Set.ncard_le_ncard hsub hfinB
  have hσ : ∑ p ∈ P, (primeNorm p)⁻¹ ≤ B + 8 * Real.log b := by
    have e : reciprocalSum (fun _ : PrimeIdeal F => True) (Real.exp (b ^ 8)) =
        ∑ p ∈ P, (primeNorm p)⁻¹ := by
      unfold reciprocalSum
      congr 1
      ext p
      simp only [Finset.mem_filter, and_true, hP]
    rw [← e]
    exact_mod_cast hmerX
  have hσ0 : 0 ≤ ∑ p ∈ P, (primeNorm p)⁻¹ :=
    Finset.sum_nonneg fun p _ => (inv_pos.mpr (primeNorm_pos p)).le
  have hlogb : Real.log b = 10 * Real.log x := by
    rw [hbx, Real.log_pow]
    norm_num
  have hcond : 4 * Real.exp 1 * ∑ p ∈ P, (primeNorm p)⁻¹ ≤ l := by
    have h1 : 4 * Real.exp 1 * ∑ p ∈ P, (primeNorm p)⁻¹ ≤ 4 * Real.exp 1 * (B + 8 * Real.log b) :=
      mul_le_mul_of_nonneg_left hσ (by positivity)
    have h2 : 4 * Real.exp 1 * B + 4 * Real.exp 1 * 8 * 10 * Real.log x ≤ x / 4 := haffX
    rw [hlogb] at h1
    nlinarith
  have htail := pow_div_factorial_le_quarter hσ0 l hcond
  have hc := hcount X P l
  have hbM := pow_mul_quarter_le hx0 (10 * M) l hxl
  have hAX : (0 : ℝ) ≤ A * X := by positivity
  have hbM0 : (0 : ℝ) ≤ b ^ M := pow_nonneg hb0 M
  have hbMx : b ^ M = x ^ (10 * M) := by rw [hbx, ← pow_mul]
  calc _ ≤ ({a | a ∈ sample (Set.univ : Set (SquareClass F)) X ∧
          l ≤ (P ∩ supportFinset S a).card}.ncard : ℝ) * b ^ M :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hbM0
    _ ≤ (A * X * (∑ p ∈ P, (primeNorm p)⁻¹) ^ l / l.factorial) * b ^ M :=
        mul_le_mul_of_nonneg_right hc hbM0
    _ = A * X * ((∑ p ∈ P, (primeNorm p)⁻¹) ^ l / l.factorial) * b ^ M := by ring
    _ ≤ A * X * (1 / 4) ^ l * b ^ M := by gcongr
    _ = A * X * (x ^ (10 * M) * (1 / 4) ^ l) := by rw [hbMx]; ring
    _ ≤ A * X * (10 * M).factorial := mul_le_mul_of_nonneg_left hbM hAX
    _ = A * (10 * M).factorial * X := by ring

end B0198.Moment.Arith
