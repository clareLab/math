module

public import B0198.Moment.Arith.SupportCounts
public import B0198.Moment.Arith.Density
public import B0198.Arithmetic.Mertens
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

namespace B0198.Moment.Arith

open B0198.Arithmetic B0198.Twists NumberField Finset Filter
open scoped Classical

theorem one_add_pow_le (ω m : ℕ) :
    ((1 + ω : ℕ) : ℝ) ^ m ≤ (2 * m) ^ m + 4 ^ m * m.factorial * ω.choose m := by
  have hpos : (0 : ℝ) ≤ 4 ^ m * m.factorial * ω.choose m := by positivity
  rcases Nat.lt_or_ge ω (2 * m) with hω | hω
  · have h1 : ((1 + ω : ℕ) : ℝ) ≤ 2 * m := by exact_mod_cast (show 1 + ω ≤ 2 * m by omega)
    have := pow_le_pow_left₀ (by positivity) h1 m
    linarith
  · have hc : ((ω + 1 - m : ℕ) : ℝ) ^ m / m.factorial ≤ ω.choose m := Nat.pow_le_choose m ω
    have hf : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
    rw [div_le_iff₀ hf] at hc
    have hm : m ≤ ω + 1 := by omega
    have h2 : ((1 + ω : ℕ) : ℝ) ≤ 2 * ((ω + 1 - m : ℕ) : ℝ) := by
      rw [Nat.cast_sub hm]
      push_cast
      have : (2 * m : ℝ) ≤ ω := by exact_mod_cast hω
      linarith
    have h0 : (0 : ℝ) ≤ ((ω + 1 - m : ℕ) : ℝ) := Nat.cast_nonneg _
    have h24 : (2 : ℝ) ^ m ≤ 4 ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
    calc ((1 + ω : ℕ) : ℝ) ^ m ≤ (2 * ((ω + 1 - m : ℕ) : ℝ)) ^ m :=
          pow_le_pow_left₀ (by positivity) h2 m
      _ = 2 ^ m * ((ω + 1 - m : ℕ) : ℝ) ^ m := mul_pow _ _ _
      _ ≤ 2 ^ m * (ω.choose m * m.factorial) := by gcongr
      _ ≤ 4 ^ m * (ω.choose m * m.factorial) := by gcongr
      _ = 4 ^ m * m.factorial * ω.choose m := by ring
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

variable {F : Type} [Field F] [NumberField F]

theorem sum_choose_le (S : Finset (PrimeIdeal F))
    (hS : ∀ p : PrimeIdeal F, (2 : 𝓞 F) ∈ p.asIdeal → p ∈ S) :
    ∃ A : ℝ, 0 < A ∧ ∀ (X : ℕ) (m : ℕ),
      ∑ a ∈ (sample_finite (F := F) X).toFinset, (((supportFinset S a).card.choose m : ℕ) : ℝ) ≤
        A * X * (∑ p ∈ primesUpTo F X, (primeNorm p)⁻¹) ^ m / m.factorial := by
  obtain ⟨A, hA, hcount⟩ := card_sample_supports_le S hS
  refine ⟨A, hA, fun X m => ?_⟩
  set R := (sample_finite (F := F) X).toFinset with hR
  set P := primesUpTo F X with hP
  have hsubP : ∀ a ∈ R, supportFinset S a ⊆ P := by
    intro a ha p hp
    rw [hR, Set.Finite.mem_toFinset] at ha
    rw [hP, mem_primesUpTo (Nat.cast_nonneg X)]
    exact (primeNorm_le_supportNorm hp).trans (supportNorm_supportFinset_le S hS X a ha.2)
  have hdouble : ∑ a ∈ R, (((supportFinset S a).card.choose m : ℕ) : ℝ) =
      ∑ u ∈ P.powersetCard m, ((R.filter fun a => u ⊆ supportFinset S a).card : ℝ) := by
    have h1 : ∀ a ∈ R, (((supportFinset S a).card.choose m : ℕ) : ℝ) =
        ∑ u ∈ P.powersetCard m, if u ⊆ supportFinset S a then (1 : ℝ) else 0 := by
      intro a ha
      rw [← Finset.card_powersetCard, Finset.sum_boole]
      congr 2
      ext u
      rw [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_powersetCard]
      exact ⟨fun h => ⟨⟨h.1.trans (hsubP a ha), h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_boole]
  rw [hdouble]
  have hterm : ∀ u ∈ P.powersetCard m, ((R.filter fun a => u ⊆ supportFinset S a).card : ℝ) ≤
      A * X * ∏ p ∈ u, (primeNorm p)⁻¹ := by
    intro u _
    have he : (↑(R.filter fun a => u ⊆ supportFinset S a) : Set (SquareClass F)) =
        {a | a ∈ sample (Set.univ : Set (SquareClass F)) X ∧ u ⊆ supportFinset S a} := by
      ext a
      rw [Finset.coe_filter]
      show (a ∈ R ∧ _) ↔ (a ∈ sample (Set.univ : Set (SquareClass F)) X ∧ _)
      rw [hR, Set.Finite.mem_toFinset]
    rw [← Set.ncard_coe_finset, he]
    refine (hcount X u).trans_eq ?_
    rw [supportNorm, norm_supportIdeal, Finset.prod_inv_distrib, div_eq_mul_inv]
  have hsym := sum_powersetCard_prod_le P (fun p => (primeNorm p)⁻¹)
    (fun p => (inv_pos.mpr (primeNorm_pos p)).le) m
  have hAX : (0 : ℝ) ≤ A * X := by positivity
  calc _ ≤ ∑ u ∈ P.powersetCard m, A * X * ∏ p ∈ u, (primeNorm p)⁻¹ := Finset.sum_le_sum hterm
    _ = A * X * ∑ u ∈ P.powersetCard m, ∏ p ∈ u, (primeNorm p)⁻¹ := by rw [Finset.mul_sum]
    _ ≤ A * X * ((∑ p ∈ P, (primeNorm p)⁻¹) ^ m / m.factorial) :=
        mul_le_mul_of_nonneg_left hsym hAX
    _ = _ := by ring

theorem average_bound_aux {N X c A σ K B T : ℝ} (m : ℕ) (hN : 0 < N) (hc : 0 < c)
    (hcX : c * X ≤ N) (hA : 0 ≤ A) (hσ0 : 0 ≤ σ) (hσ : σ ≤ K * B) (hB : 1 ≤ B)
    (hT : T ≤ N * (2 * m) ^ m + 4 ^ m * m.factorial * (A * X * σ ^ m / m.factorial)) :
    T / N ≤ ((2 * m) ^ m + 4 ^ m * A * K ^ m / c) * B ^ m := by
  have hf : (m.factorial : ℝ) ≠ 0 := by positivity
  have e1 : 4 ^ m * m.factorial * (A * X * σ ^ m / m.factorial) = 4 ^ m * A * X * σ ^ m := by
    field_simp
  rw [e1] at hT
  have hK : 0 ≤ K := by
    by_contra hneg
    have hneg' : K < 0 := lt_of_not_ge hneg
    nlinarith
  have hσm : σ ^ m ≤ K ^ m * B ^ m := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hσ0 hσ m
  have hBm : 1 ≤ B ^ m := one_le_pow₀ hB
  have hXN : X ≤ N / c := by
    rw [le_div_iff₀ hc]
    linarith
  have h4A : 0 ≤ 4 ^ m * A := by positivity
  have h1 : 4 ^ m * A * X * σ ^ m ≤ 4 ^ m * A * (N / c) * (K ^ m * B ^ m) := by
    have hσm0 : 0 ≤ σ ^ m := pow_nonneg hσ0 m
    calc 4 ^ m * A * X * σ ^ m ≤ 4 ^ m * A * (N / c) * σ ^ m :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXN h4A) hσm0
      _ ≤ _ := mul_le_mul_of_nonneg_left hσm (by positivity)
  have h2m : (0 : ℝ) ≤ (2 * m) ^ m := by positivity
  have h2 : N * (2 * m) ^ m ≤ N * ((2 * m) ^ m * B ^ m) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_right h2m hBm) hN.le
  rw [div_le_iff₀ hN]
  calc T ≤ N * (2 * m) ^ m + 4 ^ m * A * X * σ ^ m := hT
    _ ≤ N * ((2 * m) ^ m * B ^ m) + 4 ^ m * A * (N / c) * (K ^ m * B ^ m) := add_le_add h2 h1
    _ = ((2 * m) ^ m + 4 ^ m * A * K ^ m / c) * B ^ m * N := by
        field_simp

theorem support_moment_bound (S : Finset (PrimeIdeal F))
    (hS : ∀ p : PrimeIdeal F, (2 : 𝓞 F) ∈ p.asIdeal → p ∈ S) (h : ℕ) :
    ∃ D : ℝ, ∀ᶠ X : ℕ in atTop,
      average Set.univ (fun a => (1 + (({p | p ∉ S ∧ ¬ Even (ord p (Quotient.out a))}
        : Set (PrimeIdeal F)).ncard : ℝ)) ^ (2 * h)) X ≤
          D * (1 + Real.log (Real.log X)) ^ (2 * h) := by
  obtain ⟨A, hA, hsum⟩ := sum_choose_le S hS
  obtain ⟨c, C, hc, -, hbd⟩ := sample_card_bounds F
  obtain ⟨CM, hCM, hmer⟩ := mertens F
  refine ⟨(2 * ((2 * h : ℕ) : ℝ)) ^ (2 * h) + 4 ^ (2 * h) * A * (CM + 1) ^ (2 * h) / c, ?_⟩
  filter_upwards [hbd, eventually_ge_atTop 3] with X hX hX3
  have hX3' : (3 : ℝ) ≤ X := by exact_mod_cast hX3
  have hsR : sample (Set.univ : Set (SquareClass F)) X = ↑(sample_finite (F := F) X).toFinset :=
    (Set.Finite.coe_toFinset _).symm
  have hN : (Nat.card (sample (Set.univ : Set (SquareClass F)) X) : ℝ) =
      ((sample_finite (F := F) X).toFinset.card : ℝ) := by
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ (sample_finite X)]
  have hcX : (0 : ℝ) < c * X := mul_pos hc (by linarith)
  have hNpos : (0 : ℝ) < ((sample_finite (F := F) X).toFinset.card : ℝ) := by
    rw [← hN]
    linarith [hX.1]
  have hω : ∀ a, (({p | p ∉ S ∧ ¬ Even (ord p (Quotient.out a))} : Set (PrimeIdeal F)).ncard) =
      (supportFinset S a).card := by
    intro a
    rw [← Set.ncard_coe_finset, coe_supportFinset]
    rfl
  unfold average
  rw [hN, finsum_mem_eq_finite_toFinset_sum _ (sample_finite X)]
  simp only [hω]
  have hll : 0 ≤ Real.log (Real.log X) := by
    apply Real.log_nonneg
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hσ : ∑ p ∈ primesUpTo F X, (primeNorm p)⁻¹ ≤ (CM + 1) * (1 + Real.log (Real.log X)) := by
    have h1 := (abs_le.mp (hmer X hX3')).2
    have e : reciprocalSum (fun _ : PrimeIdeal F => True) X =
        ∑ p ∈ primesUpTo F X, (primeNorm p)⁻¹ := by
      unfold reciprocalSum
      congr 1
      ext p
      simp only [Finset.mem_filter, and_true]
    rw [e] at h1
    nlinarith
  have hσ0 : 0 ≤ ∑ p ∈ primesUpTo F X, (primeNorm p)⁻¹ :=
    Finset.sum_nonneg fun p _ => (inv_pos.mpr (primeNorm_pos p)).le
  refine average_bound_aux (2 * h) hNpos hc (hN ▸ hX.1) hA.le hσ0 hσ
    (by linarith) ?_
  have hpt : ∀ a ∈ (sample_finite (F := F) X).toFinset,
      (1 + ((supportFinset S a).card : ℝ)) ^ (2 * h) ≤
        (2 * ((2 * h : ℕ) : ℝ)) ^ (2 * h) + 4 ^ (2 * h) * ((2 * h).factorial : ℝ) *
          (((supportFinset S a).card.choose (2 * h) : ℕ) : ℝ) := by
    intro a _
    have e : (1 + ((supportFinset S a).card : ℝ)) = ((1 + (supportFinset S a).card : ℕ) : ℝ) := by
      push_cast
      ring
    rw [e]
    exact one_add_pow_le (supportFinset S a).card (2 * h)
  have hf : (0 : ℝ) ≤ 4 ^ (2 * h) * ((2 * h).factorial : ℝ) := by positivity
  calc _ ≤ ∑ a ∈ (sample_finite (F := F) X).toFinset,
        ((2 * ((2 * h : ℕ) : ℝ)) ^ (2 * h) + 4 ^ (2 * h) * ((2 * h).factorial : ℝ) *
          (((supportFinset S a).card.choose (2 * h) : ℕ) : ℝ)) := Finset.sum_le_sum hpt
    _ = ((sample_finite (F := F) X).toFinset.card : ℝ) * (2 * ((2 * h : ℕ) : ℝ)) ^ (2 * h) +
        4 ^ (2 * h) * ((2 * h).factorial : ℝ) * ∑ a ∈ (sample_finite (F := F) X).toFinset,
          (((supportFinset S a).card.choose (2 * h) : ℕ) : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    _ ≤ _ := add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (hsum X (2 * h)) hf)

end B0198.Moment.Arith
