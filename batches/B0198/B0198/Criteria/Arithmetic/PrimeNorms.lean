module

public import B0198.Corollaries
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Mathlib.Analysis.PSeries
public import B0198.Arithmetic.Mertens
public import B0198.Arithmetic.LocalMass
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

@[expose] public section

noncomputable section

namespace B0198.Criteria

open B0198.Arithmetic NumberField Finset Filter Topology
open scoped Classical

variable {F : Type} [Field F] [NumberField F]

theorem exists_liesOver_int (q : PrimeIdeal F) :
    ∃ r : ℤ, Prime r ∧ q.asIdeal.LiesOver (Ideal.span {r}) := by
  let I : Ideal ℤ := q.asIdeal.under ℤ
  have := q.isPrime
  have hI : I.IsPrime := Ideal.IsPrime.comap _
  have hmem : ((Ideal.absNorm q.asIdeal : ℕ) : ℤ) ∈ I := by
    change algebraMap ℤ (𝓞 F) _ ∈ q.asIdeal
    simpa using Ideal.absNorm_mem q.asIdeal
  have hne : I ≠ ⊥ := by
    intro h
    have h1 : ((Ideal.absNorm q.asIdeal : ℕ) : ℤ) ∈ (⊥ : Ideal ℤ) := h ▸ hmem
    rw [Ideal.mem_bot] at h1
    have h2 : Ideal.absNorm q.asIdeal = 0 := by exact_mod_cast h1
    exact q.ne_bot (Ideal.absNorm_eq_zero_iff.1 h2)
  have hspan := Ideal.span_singleton_generator I
  have h0 : Submodule.IsPrincipal.generator I ≠ 0 := by
    intro h
    apply hne
    rw [← hspan, h, Ideal.span_singleton_eq_bot.2 rfl]
  refine ⟨Submodule.IsPrincipal.generator I, (Ideal.span_singleton_prime h0).1 ?_, ⟨hspan⟩⟩
  rw [hspan]
  exact hI

theorem absNorm_eq_pow (q : PrimeIdeal F) {r : ℤ} (h : q.asIdeal.LiesOver (Ideal.span {r})) :
    r.natAbs ^ q.asIdeal.inertiaDeg ℤ = Ideal.absNorm q.asIdeal :=
  Ideal.natAbs_pow_inertiaDeg r q.asIdeal

theorem not_isSquare_of_prime {m : ℕ} (hm : m.Prime) : ¬ IsSquare m := by
  rintro ⟨k, rfl⟩
  rcases Nat.prime_mul_iff.1 hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Nat.not_prime_one (h2 ▸ h1)
  · exact Nat.not_prime_one (h2 ▸ h1)

theorem sq_le_absNorm (q : PrimeIdeal F) {r : ℤ} (hr : Prime r)
    (h : q.asIdeal.LiesOver (Ideal.span {r})) (hsq : IsSquare (Ideal.absNorm q.asIdeal)) :
    r.natAbs ^ 2 ≤ Ideal.absNorm q.asIdeal := by
  have hp : r.natAbs.Prime := Int.prime_iff_natAbs_prime.1 hr
  have hf : 0 < q.asIdeal.inertiaDeg ℤ := Ideal.inertiaDeg_pos q.asIdeal ℤ
  have hf1 : q.asIdeal.inertiaDeg ℤ ≠ 1 := by
    intro h1
    rw [← absNorm_eq_pow q h, h1, pow_one] at hsq
    exact not_isSquare_of_prime hp hsq
  rw [← absNorm_eq_pow q h]
  exact Nat.pow_le_pow_right hp.pos (by omega)

theorem card_liesOver_le (s : Finset (PrimeIdeal F)) {r : ℤ} (hr : Prime r) :
    (s.filter fun q => q.asIdeal.LiesOver (Ideal.span {r})).card ≤ Module.finrank ℚ F := by
  have hP : (Ideal.span {r}).IsPrime := (Ideal.span_singleton_prime hr.ne_zero).2 hr
  have hM : (Ideal.span {r}).IsMaximal :=
    hP.isMaximal (by rw [Ne, Ideal.span_singleton_eq_bot]; exact hr.ne_zero)
  have h1 : (s.filter fun q => q.asIdeal.LiesOver (Ideal.span {r})).card ≤
      ((Ideal.span {r}).primesOver (𝓞 F)).toFinset.card := by
    refine Finset.card_le_card_of_injOn (fun q => q.asIdeal) (fun q hq => ?_) ?_
    · have hq' : q ∈ s.filter fun q => q.asIdeal.LiesOver (Ideal.span {r}) := by simpa using hq
      exact Set.mem_toFinset.2 ⟨q.isPrime, (Finset.mem_filter.1 hq').2⟩
    · intro q _ q' _ e
      exact IsDedekindDomain.HeightOneSpectrum.ext e
  rw [Set.toFinset_card] at h1
  have h2 : Fintype.card ((Ideal.span {r}).primesOver (𝓞 F)) ≤
      ∑ q : (Ideal.span {r}).primesOver (𝓞 F), q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ := by
    rw [Fintype.card_eq_sum_ones]
    refine Finset.sum_le_sum fun q _ => ?_
    have := q.2.1
    exact Nat.mul_pos (Ideal.ramificationIdx_pos ℤ q.1) (Ideal.inertiaDeg_pos q.1 ℤ)
  rw [Ideal.sum_ramification_inertia_eq_finrank, RingOfIntegers.rank] at h2
  exact h1.trans h2


theorem reciprocalSum_bounded (S : Finset (PrimeIdeal F))
    (h : ∀ q ∉ S, IsSquare (Ideal.absNorm q.asIdeal)) :
    ∃ B : ℝ, ∀ Y : ℝ, reciprocalSum (fun _ : PrimeIdeal F => True) Y ≤ B := by
  choose rq hrq hlies using fun q : PrimeIdeal F => exists_liesOver_int q
  have hZ0 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) := Real.summable_one_div_nat_pow.2 one_lt_two
  have hZ : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) := by simpa only [one_div] using hZ0
  refine ⟨∑ q ∈ S, (primeNorm q)⁻¹ + Module.finrank ℚ F * ∑' n : ℕ, ((n : ℝ) ^ 2)⁻¹,
    fun Y => ?_⟩
  let n : PrimeIdeal F → ℕ := fun q => (rq q).natAbs
  have hn : ∀ q, (n q).Prime := fun q => Int.prime_iff_natAbs_prime.1 (hrq q)
  rw [reciprocalSum, Finset.filter_true,
    ← Finset.sum_filter_add_sum_filter_not (primesUpTo F Y) (· ∈ S)]
  have h1 : ∑ q ∈ (primesUpTo F Y).filter (· ∈ S), (primeNorm q)⁻¹ ≤ ∑ q ∈ S, (primeNorm q)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => (Finset.mem_filter.1 hq).2)
      fun q _ _ => (inv_pos.2 (primeNorm_pos q)).le
  have h2 : ∑ q ∈ (primesUpTo F Y).filter (· ∉ S), (primeNorm q)⁻¹ ≤
      ∑ q ∈ (primesUpTo F Y).filter (· ∉ S), (((n q : ℕ) : ℝ) ^ 2)⁻¹ := by
    refine Finset.sum_le_sum fun q hq => ?_
    have hsq := h q (Finset.mem_filter.1 hq).2
    have hle := sq_le_absNorm q (hrq q) (hlies q) hsq
    have hpos : (0 : ℝ) < ((n q : ℕ) : ℝ) ^ 2 := by
      have := (hn q).pos
      positivity
    refine inv_anti₀ hpos ?_
    change ((n q : ℕ) : ℝ) ^ 2 ≤ (Ideal.absNorm q.asIdeal : ℝ)
    exact_mod_cast hle
  have h3 : ∑ q ∈ (primesUpTo F Y).filter (· ∉ S), (((n q : ℕ) : ℝ) ^ 2)⁻¹ ≤
      Module.finrank ℚ F * ∑' m : ℕ, ((m : ℝ) ^ 2)⁻¹ := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := ((primesUpTo F Y).filter (· ∉ S)).image n) (g := n)
      (fun q hq => Finset.mem_image_of_mem n hq)]
    have hfib : ∀ m ∈ ((primesUpTo F Y).filter (· ∉ S)).image n,
        ∑ q ∈ (primesUpTo F Y).filter (· ∉ S) with n q = m, (((n q : ℕ) : ℝ) ^ 2)⁻¹ ≤
        Module.finrank ℚ F * ((m : ℝ) ^ 2)⁻¹ := by
      intro m hm
      obtain ⟨q0, -, hq0⟩ := Finset.mem_image.1 hm
      have hpm : Prime (m : ℤ) := by
        rw [Int.prime_iff_natAbs_prime, Int.natAbs_natCast, ← hq0]
        exact hn q0
      rw [Finset.sum_congr rfl (g := fun _ => ((m : ℝ) ^ 2)⁻¹) fun q hq => by
          show (((n q : ℕ) : ℝ) ^ 2)⁻¹ = ((m : ℝ) ^ 2)⁻¹
          rw [(Finset.mem_filter.1 hq).2],
        Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hsub : (((primesUpTo F Y).filter (· ∉ S)).filter fun q => n q = m) ⊆
          ((primesUpTo F Y).filter (· ∉ S)).filter fun q =>
            q.asIdeal.LiesOver (Ideal.span {(m : ℤ)}) := by
        intro q hq
        obtain ⟨hqU, hqm⟩ := Finset.mem_filter.1 hq
        refine Finset.mem_filter.2 ⟨hqU, ?_⟩
        have e : Ideal.span {rq q} = Ideal.span {(m : ℤ)} := by
          rcases Int.natAbs_eq (rq q) with e | e
          · rw [e]
            change Ideal.span {((n q : ℕ) : ℤ)} = _
            rw [hqm]
          · rw [e, Ideal.span_singleton_neg]
            change Ideal.span {((n q : ℕ) : ℤ)} = _
            rw [hqm]
        have := hlies q
        rw [e] at this
        exact this
      exact_mod_cast (Finset.card_le_card hsub).trans (card_liesOver_le _ hpm)
    refine (Finset.sum_le_sum hfib).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hZ.sum_le_tsum _ fun _ _ => by positivity) (by positivity)
  linarith

theorem exists_prime_not_isSquare (S : Finset (PrimeIdeal F)) :
    ∃ q ∉ S, ¬ IsSquare (Nat.card (𝓞 F ⧸ q.asIdeal)) := by
  by_contra hcon
  have h : ∀ q ∉ S, IsSquare (Ideal.absNorm q.asIdeal) := fun q hq => by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    by_contra hns
    exact hcon ⟨q, hq, hns⟩
  obtain ⟨B, hB⟩ := reciprocalSum_bounded S h
  obtain ⟨C, hC, hM⟩ := mertens F
  set x := |B| + C + 1
  have hx : 1 ≤ x := by
    have := abs_nonneg B
    linarith
  have hY : (3 : ℝ) ≤ Real.exp (Real.exp x) := by
    have e1 := Real.add_one_le_exp x
    have e2 := Real.add_one_le_exp (Real.exp x)
    linarith
  have hm := hM _ hY
  rw [Real.log_exp, Real.log_exp, abs_le] at hm
  obtain ⟨hm1, -⟩ := hm
  have := hB (Real.exp (Real.exp x))
  have := le_abs_self B
  linarith

end B0198.Criteria
