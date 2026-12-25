module

public import SelbergOrthogonality.Boundary.Traces
public import SelbergOrthogonality.Prescription.PrimeSum
public import SelbergOrthogonality.ShortPrimes.Mertens

@[expose] public section

noncomputable section

open Filter Topology Finset
open scoped ComplexConjugate

namespace Selberg.Boundary

theorem sum_primesTo_eq (G : ℕ → ℂ) (x : ℝ) :
    ∑ p ∈ primesTo x, G p = ∑ k ∈ range (⌊x⌋₊ + 1), if k.Prime then G k else 0 := by
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext k
  simp only [primesTo, mem_filter, mem_Icc, mem_range]
  constructor
  · rintro ⟨⟨_, h⟩, hp⟩
    exact ⟨by omega, hp⟩
  · rintro ⟨h, hp⟩
    exact ⟨⟨hp.one_lt.le, by omega⟩, hp⟩

theorem tendsto_primesTo {G : ℕ → ℂ} {l : ℂ}
    (h : Tendsto (fun N => ∑ k ∈ range N, if k.Prime then G k else 0) atTop (𝓝 l)) :
    Tendsto (fun x : ℝ => ∑ p ∈ primesTo x, G p) atTop (𝓝 l) := by
  have e : (fun x : ℝ => ∑ p ∈ primesTo x, G p) =
      (fun N => ∑ k ∈ range N, if k.Prime then G k else 0) ∘ (fun x : ℝ => ⌊x⌋₊ + 1) := by
    funext x
    exact sum_primesTo_eq G x
  rw [e]
  exact h.comp ((tendsto_add_atTop_nat 1).comp tendsto_nat_floor_atTop)

theorem summable_prime_inv_mul_sqrt_log :
    Summable (fun p : ℕ => if p.Prime then 1 / ((p : ℝ) * Real.sqrt (Real.log p)) else 0) := by
  let g (p : ℕ) : ℝ := 1 / ((p : ℝ) * Real.sqrt (Real.log p))
  let H (x : ℝ) : ℝ := ∑ p ∈ primesTo x, g p
  have hnonneg (p : ℕ) : 0 ≤ g p :=
    one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg p) (Real.sqrt_nonneg _))
  let D := 2 * Real.log 4 / (Real.log 2 * Real.sqrt (Real.log 2))
  have hband (j : ℕ) (hj : 0 < j) :
      H ((2 : ℝ) ^ (j + 1)) - H ((2 : ℝ) ^ j) ≤ D / ((j : ℝ) * Real.sqrt j) := by
    let x : ℝ := (2 : ℝ) ^ j
    have hx : 1 < x := one_lt_pow₀ one_lt_two hj.ne'
    have hxlog : 0 < Real.log x := Real.log_pos hx
    have hxe : (2 : ℝ) ^ (j + 1) = 2 * x := by rw [pow_succ]; exact mul_comm _ _
    change H ((2 : ℝ) ^ (j + 1)) - H x ≤ _
    rw [hxe]
    simp only [H]
    rw [← Prescription.sum_window_aux g (by linarith)]
    calc
      ∑ p ∈ (primesTo (2 * x) \ primesTo x), g p ≤
          ∑ p ∈ (primesTo (2 * x) \ primesTo x),
            Real.log p * (1 / (x * (Real.log x * Real.sqrt (Real.log x)))) := by
        apply sum_le_sum
        intro p hp
        have hp' := (Prescription.mem_window_aux.mp hp).2.1
        have hplog : 0 < Real.log (p : ℝ) := Real.log_pos (hx.trans hp')
        have hlogle : Real.log x ≤ Real.log p := Real.log_le_log (by linarith) hp'.le
        have hden : x * (Real.log x * Real.sqrt (Real.log x)) ≤
            (p : ℝ) * (Real.log p * Real.sqrt (Real.log p)) := by
          have h1 : Real.sqrt (Real.log x) ≤ Real.sqrt (Real.log p) := Real.sqrt_le_sqrt hlogle
          have h2 : Real.log x * Real.sqrt (Real.log x) ≤ Real.log p * Real.sqrt (Real.log p) :=
            mul_le_mul hlogle h1 (Real.sqrt_nonneg _) hplog.le
          exact mul_le_mul hp'.le h2 (by positivity) (by linarith)
        have hsp : 0 < Real.sqrt (Real.log p) := Real.sqrt_pos.mpr hplog
        calc
          g p = Real.log p * (1 / ((p : ℝ) * (Real.log p * Real.sqrt (Real.log p)))) := by
            dsimp [g]
            have hp0 : (0 : ℝ) < p := by linarith
            field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (one_div_le_one_div_of_le (by positivity) hden) hplog.le
      _ ≤ Chebyshev.theta (2 * x) * (1 / (x * (Real.log x * Real.sqrt (Real.log x)))) := by
        rw [← sum_mul, Chebyshev.theta_eq_sum_Icc]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply sum_le_sum_of_subset_of_nonneg
        · intro p hp
          obtain ⟨hpr, _, hpx⟩ := Prescription.mem_window_aux.mp hp
          exact mem_filter.mpr ⟨mem_Icc.mpr ⟨p.zero_le, Nat.le_floor hpx⟩, hpr⟩
        · exact fun p _ _ => Real.log_natCast_nonneg p
      _ ≤ (Real.log 4 * (2 * x)) * (1 / (x * (Real.log x * Real.sqrt (Real.log x)))) := by
        apply mul_le_mul_of_nonneg_right (Chebyshev.theta_le_log4_mul_x (by positivity))
          (by positivity)
      _ = D / ((j : ℝ) * Real.sqrt j) := by
        rw [show Real.log x = (j : ℝ) * Real.log 2 by exact Real.log_pow _ _,
          Real.sqrt_mul (Nat.cast_nonneg j)]
        dsimp [D]
        have hj' : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
        have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
        have hs1 : 0 < Real.sqrt (j : ℝ) := Real.sqrt_pos.mpr hj'
        have hs2 : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr h2
        have hx0 : 0 < x := by linarith
        field_simp
  have hjterm (j : ℕ) : 0 ≤ D / (((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ)) := by
    have : 0 ≤ D := by dsimp [D]; positivity
    positivity
  have hs : Summable (fun j : ℕ => D / (((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ))) := by
    have h := (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left D
    have h' := (summable_nat_add_iff 1).mpr h
    refine h'.congr fun j => ?_
    have hpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one,
      ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  let C := ∑' j : ℕ, D / (((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ))
  have hC (j : ℕ) : H ((2 : ℝ) ^ (j + 1)) ≤ H 2 + C := by
    have h := sum_le_sum (s := range j) (fun i _ => hband (i + 1) (Nat.succ_pos _))
    have ht := sum_range_sub (fun i : ℕ => H ((2 : ℝ) ^ (i + 1))) j
    rw [ht, zero_add, pow_one] at h
    exact sub_le_iff_le_add'.mp (h.trans (hs.sum_le_tsum _ (fun i _ => hjterm i)))
  apply summable_of_sum_range_le (c := H 2 + C)
  · intro n
    split <;> first | exact hnonneg n | exact le_rfl
  · intro n
    have hsub : (range n).filter Nat.Prime ⊆ primesTo ((2 : ℝ) ^ (n + 1)) := by
      intro p hp
      obtain ⟨hp', hpr⟩ := mem_filter.mp hp
      apply Prescription.mem_primesTo_aux.mpr
      have hn : p ≤ 2 ^ (n + 1) := (mem_range.mp hp').le.trans
        ((Nat.le_succ n).trans (n + 1).lt_two_pow_self.le)
      exact ⟨hpr, by exact_mod_cast hn⟩
    rw [← sum_filter]
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hnonneg p)).trans (hC n)

theorem uval_div_le {n : ℕ} (hn : n.Prime) :
    uval n / n ≤ 1 / 5 * (1 / ((n : ℝ) * Real.sqrt (Real.log n))) := by
  have hL : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn.one_lt)
  have hsL : 0 < Real.sqrt (Real.log n) := Real.sqrt_pos.mpr hL
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.pos
  have hW := Wfun_pos (Real.log n)
  have hu : uval n * Real.sqrt (Real.log n) ≤ 1 / 5 := by
    unfold uval
    rw [← Real.sqrt_mul (div_nonneg hW.le hL.le), div_mul_cancel₀ _ hL.ne',
      Real.sqrt_le_left (by norm_num)]
    linarith [Wfun_lt (Real.log n)]
  rw [div_le_iff₀ hn0]
  calc uval n = uval n * Real.sqrt (Real.log n) / Real.sqrt (Real.log n) := by field_simp
    _ ≤ 1 / 5 / Real.sqrt (Real.log n) := div_le_div_of_nonneg_right hu hsL.le
    _ = _ := by field_simp

theorem summable_uval_div :
    Summable fun n : ℕ => if n.Prime then uval n / n else 0 := by
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
    (summable_prime_inv_mul_sqrt_log.mul_left (1 / 5))
  · split_ifs
    · exact div_nonneg (uval_nonneg n) (Nat.cast_nonneg n)
    · exact le_rfl
  · split_ifs with hp
    · exact uval_div_le hp
    · simp

theorem summable_uval_sq_div :
    Summable fun n : ℕ => if n.Prime then uval n ^ 2 / n else 0 := by
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
    (Prescription.summable_prime_inv_mul_log.mul_left (3 / 100))
  · split_ifs
    · exact div_nonneg (sq_nonneg _) (Nat.cast_nonneg n)
    · exact le_rfl
  · split_ifs with hp
    · have hL : 0 < Real.log n := Real.log_pos (by exact_mod_cast hp.one_lt)
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hp.pos
      have h := uval_sq_mul_log hp.two_le
      have hu : uval n ^ 2 = Wfun (Real.log n) / Real.log n := by
        rw [← h]; field_simp
      rw [hu, div_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have := Wfun_lt (Real.log n)
      nlinarith [mul_pos hn0 hL]
    · simp

theorem tval_mul_sub (i j n : ℕ) :
    |tval i n * tval j n - etaSeq i (Nat.count Nat.Prime n) * etaSeq j (Nat.count Nat.Prime n)| ≤
      2 * uval n + uval n ^ 2 := by
  unfold tval
  have hi := abs_etaSeq i (Nat.count Nat.Prime n)
  have hj := abs_etaSeq j (Nat.count Nat.Prime n)
  have hu := uval_nonneg n
  rw [show (etaSeq i (Nat.count Nat.Prime n) + uval n) * (etaSeq j (Nat.count Nat.Prime n) +
      uval n) - etaSeq i (Nat.count Nat.Prime n) * etaSeq j (Nat.count Nat.Prime n) =
      (etaSeq i (Nat.count Nat.Prime n) + etaSeq j (Nat.count Nat.Prime n)) * uval n +
        uval n ^ 2 by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hu, abs_of_nonneg (sq_nonneg (uval n))]
  have := abs_add_le (etaSeq i (Nat.count Nat.Prime n)) (etaSeq j (Nat.count Nat.Prime n))
  nlinarith

theorem etaPair_partial (i j : ℕ) (hij : i ≠ j) :
    ∃ l : ℂ, Tendsto (fun N => ∑ k ∈ range N, if k.Prime then
      ((etaSeq i (Nat.count Nat.Prime k) * etaSeq j (Nat.count Nat.Prime k) : ℝ) : ℂ) / k
        else 0) atTop (𝓝 l) := by
  have hB : ∃ B, ∀ M, |∑ n ∈ range M, etaSeq i n * etaSeq j n| ≤ B := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨_, etaSeq_mul_sum_bound h⟩
    · refine ⟨2 ^ j * 1 + 2 ^ j, fun M => ?_⟩
      have := etaSeq_mul_sum_bound h M
      simp only [mul_comm (etaSeq j _) (etaSeq i _)] at this
      exact this
  obtain ⟨B, hB⟩ := hB
  have hf : Tendsto (fun k : ℕ => ((k : ℂ))⁻¹) atTop (𝓝 0) := by
    have := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have h2 := (Complex.continuous_ofReal.tendsto 0).comp this
    simp only [Complex.ofReal_zero] at h2
    refine h2.congr fun k => ?_
    simp
  have hg : Summable fun k : ℕ => 2 / ((k : ℝ) + 1) ^ 2 := by
    have h := (summable_nat_add_iff 1).mpr
      ((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left 2)
    refine h.congr fun k => ?_
    push_cast
    ring
  have hfg : ∀ k : ℕ, ‖((((k + 1 : ℕ) : ℂ))⁻¹ - ((k : ℂ))⁻¹)‖ ≤ 2 / ((k : ℝ) + 1) ^ 2 := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · norm_num
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
      have hk1' : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
      rw [inv_sub_inv hk1' hk0, norm_div, norm_mul]
      push_cast
      rw [show (k : ℂ) - (k + 1) = -1 by ring, norm_neg, norm_one]
      have e1 : ‖((k : ℂ) + 1)‖ = (k : ℝ) + 1 := by
        rw [show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      rw [e1, Complex.norm_natCast, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
  obtain ⟨l, hl, -⟩ := abel_tendsto (z := primeIndexed fun n => etaSeq i n * etaSeq j n)
    (primeIndexed_bound hB) hf hg hfg
  refine ⟨l, hl.congr fun N => sum_congr rfl fun k _ => ?_⟩
  unfold primeIndexed
  split_ifs
  · rw [div_eq_mul_inv]
  · simp

theorem corr_tendsto {F G : Coeff} (i j : ℕ)
    (hE : Summable fun n : ℕ => if n.Prime then
      ‖F n * conj (G n) - ((tval i n * tval j n : ℝ) : ℂ)‖ / n else 0) :
    ∃ c : ℂ, Tendsto (fun x => corr F G x - (if i = j then 1 else 0) * loglog x) atTop (𝓝 c) := by
  set e : ℕ → ℂ := fun n =>
    ((etaSeq i (Nat.count Nat.Prime n) * etaSeq j (Nat.count Nat.Prime n) : ℝ) : ℂ) / n
  set r : ℕ → ℂ := fun n => (F n * conj (G n) -
    ((etaSeq i (Nat.count Nat.Prime n) * etaSeq j (Nat.count Nat.Prime n) : ℝ) : ℂ)) / n
  have hr : Summable fun n : ℕ => if n.Prime then r n else 0 := by
    have hmaj := (hE.add (summable_uval_div.mul_left 2)).add summable_uval_sq_div
    refine Summable.of_norm_bounded hmaj fun n => ?_
    split_ifs with hp
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast hp.pos
      simp only [r, norm_div, Complex.norm_natCast]
      rw [div_le_iff₀ hn0]
      have h1 := norm_sub_le_norm_sub_add_norm_sub (F n * conj (G n))
        ((tval i n * tval j n : ℝ) : ℂ)
        ((etaSeq i (Nat.count Nat.Prime n) * etaSeq j (Nat.count Nat.Prime n) : ℝ) : ℂ)
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h1
      have h2 := tval_mul_sub i j n
      have e1 : (‖F n * conj (G n) - ((tval i n * tval j n : ℝ) : ℂ)‖ / n +
          2 * (uval n / n) + uval n ^ 2 / n) * n =
          ‖F n * conj (G n) - ((tval i n * tval j n : ℝ) : ℂ)‖ + 2 * uval n + uval n ^ 2 := by
        field_simp
      rw [e1]
      linarith
    · simp
  have hR : Tendsto (fun x : ℝ => ∑ p ∈ primesTo x, r p) atTop
      (𝓝 (∑' n : ℕ, if n.Prime then r n else 0)) :=
    tendsto_primesTo hr.hasSum.tendsto_sum_nat
  have hsplit : ∀ x, corr F G x = ∑ p ∈ primesTo x, e p + ∑ p ∈ primesTo x, r p := by
    intro x
    rw [← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    simp only [e, r]
    ring
  by_cases hij : i = j
  · subst hij
    obtain ⟨B₁, hB⟩ := ShortPrimes.mertens_second
    have hB' := (Complex.continuous_ofReal.tendsto B₁).comp hB
    refine ⟨B₁ + ∑' n : ℕ, if n.Prime then r n else 0, ?_⟩
    refine (hB'.add hR).congr fun x => ?_
    simp only [Function.comp_apply, hsplit]
    have he : ∑ p ∈ primesTo x, e p = ∑ p ∈ primesTo x, ((1 : ℝ) / p : ℂ) := by
      refine sum_congr rfl fun p _ => ?_
      simp only [e, etaSeq_sq]
    rw [he]
    unfold loglog primesTo
    push_cast
    ring
  · obtain ⟨l, hl⟩ := etaPair_partial i j hij
    refine ⟨l + ∑' n : ℕ, if n.Prime then r n else 0, ?_⟩
    refine ((tendsto_primesTo hl).add hR).congr fun x => ?_
    simp only [ite_eq_right hij, zero_mul, sub_zero, hsplit]
    rfl

end Selberg.Boundary
