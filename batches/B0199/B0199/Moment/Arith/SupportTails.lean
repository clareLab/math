module

public import B0199.Moment.Arith.SupportMoments
public import B0198.Moment.Arith.WindowCounts
public import B0198.Arithmetic.ModulusLog

@[expose] public section

noncomputable section

namespace B0199.Moment.Arith

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField Filter Topology
open scoped Classical

variable (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F] (L : Type) [Field L]
  [Algebra F L] [IsAlgClosure F L]

def RapidlyDecreasing (S : Finset (PrimeIdeal F)) (Q : ℝ → PChar p F L → Prop) : Prop :=
  ∀ M : ℕ, ∃ A : ℝ, ∀ᶠ H : ℝ in atTop,
    ({χ | χ ∈ charSample p L S H ∧ Q H χ}.ncard : ℝ) * Real.log (Real.log H) ^ M ≤
      A * scale p F L H

omit [Fact p.Prime] [NumberField F] [IsAlgClosure F L] in
theorem scale_nonneg {H : ℝ} (hH : 1 ≤ H) : 0 ≤ scale p F L H :=
  mul_nonneg (by linarith) (Real.rpow_nonneg (Real.log_nonneg hH) _)

theorem loglog_nonneg' {H : ℝ} (hH : 3 ≤ H) : 0 ≤ Real.log (Real.log H) := by
  apply Real.log_nonneg
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

variable {p L} in
theorem charSample_finite {S : Finset (PrimeIdeal F)}
    (hS : ∀ q : PrimeIdeal F, (p : 𝓞 F) ∈ q.asIdeal → q ∈ S) (H : ℝ) (Q : PChar p F L → Prop) :
    {χ | χ ∈ charSample p L S H ∧ Q χ}.Finite := by
  obtain ⟨E, C, -, hfin, -⟩ := characterFibres p F L S hS
  exact (hfin H).subset fun χ h => h.1

variable {p L}

theorem RapidlyDecreasing.mono {S : Finset (PrimeIdeal F)}
    (hS : ∀ q : PrimeIdeal F, (p : 𝓞 F) ∈ q.asIdeal → q ∈ S) {Q Q' : ℝ → PChar p F L → Prop}
    (h : RapidlyDecreasing p L S Q)
    (hQ : ∀ᶠ H : ℝ in atTop, ∀ χ, χ ∈ charSample p L S H → Q' H χ → Q H χ) :
    RapidlyDecreasing p L S Q' := by
  intro M
  obtain ⟨A, hA⟩ := h M
  refine ⟨A, ?_⟩
  filter_upwards [hA, hQ, eventually_ge_atTop 3] with H hH hH' h3
  have hb := pow_nonneg (loglog_nonneg' h3) M
  have hsub : {χ | χ ∈ charSample p L S H ∧ Q' H χ} ⊆ {χ | χ ∈ charSample p L S H ∧ Q H χ} :=
    fun χ hχ => ⟨hχ.1, hH' χ hχ.1 hχ.2⟩
  have hle := Set.ncard_le_ncard hsub (charSample_finite hS H _)
  exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hb) hH

omit [IsAlgClosure F L] in
theorem RapidlyDecreasing.or {S : Finset (PrimeIdeal F)} {Q Q' : ℝ → PChar p F L → Prop}
    (h : RapidlyDecreasing p L S Q) (h' : RapidlyDecreasing p L S Q') :
    RapidlyDecreasing p L S fun H χ => Q H χ ∨ Q' H χ := by
  intro M
  obtain ⟨A, hA⟩ := h M
  obtain ⟨A', hA'⟩ := h' M
  refine ⟨A + A', ?_⟩
  filter_upwards [hA, hA', eventually_ge_atTop 3] with H hH hH' h3
  have hb := pow_nonneg (loglog_nonneg' h3) M
  have hset : {χ | χ ∈ charSample p L S H ∧ (Q H χ ∨ Q' H χ)} =
      {χ | χ ∈ charSample p L S H ∧ Q H χ} ∪ {χ | χ ∈ charSample p L S H ∧ Q' H χ} := by
    ext χ
    simp only [Set.mem_ofPred_eq, Set.mem_union, and_or_left]
  have hle := Set.ncard_union_le {χ | χ ∈ charSample p L S H ∧ Q H χ}
    {χ | χ ∈ charSample p L S H ∧ Q' H χ}
  rw [hset]
  calc _ ≤ (({χ | χ ∈ charSample p L S H ∧ Q H χ}.ncard : ℝ) +
        {χ | χ ∈ charSample p L S H ∧ Q' H χ}.ncard) * Real.log (Real.log H) ^ M :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hb
    _ ≤ A * scale p F L H + A' * scale p F L H := by rw [add_mul]; exact add_le_add hH hH'
    _ = (A + A') * scale p F L H := by ring

theorem RapidlyDecreasing.exists_mem {S : Finset (PrimeIdeal F)}
    (hS : ∀ q : PrimeIdeal F, (p : 𝓞 F) ∈ q.asIdeal → q ∈ S) {ι : Type*} (l : List ι)
    {Q : ι → ℝ → PChar p F L → Prop} (h : ∀ i ∈ l, RapidlyDecreasing p L S (Q i)) :
    RapidlyDecreasing p L S fun H χ => ∃ i ∈ l, Q i H χ := by
  induction l with
  | nil =>
    intro M
    refine ⟨0, Eventually.of_forall fun H => ?_⟩
    have he : {χ | χ ∈ charSample p L S H ∧ ∃ i ∈ ([] : List ι), Q i H χ} = ∅ := by
      ext χ
      simp
    rw [he, Set.ncard_empty]
    simp
  | cons i l ih =>
    have h1 := h i List.mem_cons_self
    have h2 := ih fun j hj => h j (List.mem_cons_of_mem i hj)
    refine (h1.or h2).mono hS (Eventually.of_forall fun H χ _ hχ => ?_)
    obtain ⟨j, hj, hq⟩ := hχ
    rcases List.mem_cons.mp hj with rfl | hj
    · exact Or.inl hq
    · exact Or.inr ⟨j, hj, hq⟩

variable (p) in
theorem weight_mono (S : Finset (PrimeIdeal F)) {H : ℝ} (hH : 0 ≤ H)
    {R R' : Finset (PrimeIdeal F) → Prop} (hR : ∀ h, setNorm h ≤ H → R h → R' h) :
    ∑ᶠ h ∈ {h : Finset (PrimeIdeal F) | setNorm h ≤ H ∧ R h}, supportWeight p S h ≤
      ∑ᶠ h ∈ {h : Finset (PrimeIdeal F) | setNorm h ≤ H ∧ R' h}, supportWeight p S h := by
  rw [finsum_eq_sum_filter (fun h => supportWeight p S h) (fun h => setNorm h ≤ H ∧ R h) hH
      fun h hh => hh.1,
    finsum_eq_sum_filter (fun h => supportWeight p S h) (fun h => setNorm h ≤ H ∧ R' h) hH
      fun h hh => hh.1]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun h hh => ?_)
    fun h _ _ => supportWeight_nonneg p S h
  rw [Finset.mem_filter] at hh ⊢
  exact ⟨hh.1, hh.2.1, hR h hh.2.1 hh.2.2⟩

theorem rapidlyDecreasing_of_weights {S : Finset (PrimeIdeal F)}
    (hS : ∀ q : PrimeIdeal F, (p : 𝓞 F) ∈ q.asIdeal → q ∈ S) (Q : ℝ → PChar p F L → Prop)
    (R : ℝ → Finset (PrimeIdeal F) → Prop)
    (hQ : ∀ᶠ H : ℝ in atTop, ∀ χ ∈ charSample p L S H, ∀ h : Finset (PrimeIdeal F),
      (↑h : Set (PrimeIdeal F)) = supportSet p L S χ → Q H χ → R H h)
    (hR : ∀ M : ℕ, ∃ A : ℝ, ∀ᶠ H : ℝ in atTop,
      (∑ᶠ h ∈ {h : Finset (PrimeIdeal F) | setNorm h ≤ H ∧ R H h}, supportWeight p S h) *
        Real.log (Real.log H) ^ M ≤ A * scale p F L H) :
    RapidlyDecreasing p L S Q := by
  obtain ⟨E, C, -, hfin, hsupp, -, hcount, -⟩ := characterFibres p F L S hS
  intro M
  obtain ⟨A, hA⟩ := hR M
  refine ⟨E * A, ?_⟩
  filter_upwards [hA, hQ, eventually_ge_atTop 3] with H hH hQH h3
  have hb := pow_nonneg (loglog_nonneg' h3) M
  set 𝒮 : Set (Set (PrimeIdeal F)) := {s | ∃ h : Finset (PrimeIdeal F), ↑h = s ∧ R H h}
    with h𝒮
  have hsub : {χ | χ ∈ charSample p L S H ∧ Q H χ} ⊆
      {χ | χ ∈ charSample p L S H ∧ supportSet p L S χ ∈ 𝒮} := by
    rintro χ ⟨hχ, hq⟩
    exact ⟨hχ, (hsupp χ).1.toFinset, by simp, hQH χ hχ (hsupp χ).1.toFinset (by simp) hq⟩
  have hle := Set.ncard_le_ncard hsub (charSample_finite hS H _)
  have hc := hcount 𝒮 H
  have he : {h : Finset (PrimeIdeal F) | (↑h : Set (PrimeIdeal F)) ∈ 𝒮 ∧ setNorm h ≤ H} =
      {h | setNorm h ≤ H ∧ R H h} := by
    ext h
    simp only [h𝒮, Set.mem_ofPred_eq, Finset.coe_inj, exists_eq_left]
    exact and_comm
  rw [he] at hc
  have hE : (0 : ℝ) ≤ E := Nat.cast_nonneg E
  calc _ ≤ (E * ∑ᶠ h ∈ {h : Finset (PrimeIdeal F) | setNorm h ≤ H ∧ R H h},
        supportWeight p S h) * Real.log (Real.log H) ^ M :=
        mul_le_mul_of_nonneg_right (le_trans (by exact_mod_cast hle) hc) hb
    _ = E * ((∑ᶠ h ∈ {h : Finset (PrimeIdeal F) | setNorm h ≤ H ∧ R H h},
        supportWeight p S h) * Real.log (Real.log H) ^ M) := by ring
    _ ≤ E * (A * scale p F L H) := mul_le_mul_of_nonneg_left hH hE
    _ = E * A * scale p F L H := by ring

variable (p L)

theorem sum_weight_div_le (S P : Finset (PrimeIdeal F)) (H : ℝ) :
    ∑ᶠ q ∈ {q | q ∈ (↑P : Set (PrimeIdeal F)) ∧ primeNorm q ≤ H},
        supportWeight p S {q} / primeNorm q ≤ ((p : ℝ) - 1) * ∑ q ∈ P, (primeNorm q)⁻¹ := by
  have hfs : {q | q ∈ (↑P : Set (PrimeIdeal F)) ∧ primeNorm q ≤ H} =
      ↑(P.filter fun q => primeNorm q ≤ H) := by
    ext q
    simp
  rw [hfs, finsum_mem_coe_finset, Finset.mul_sum]
  calc ∑ q ∈ P.filter fun q => primeNorm q ≤ H, supportWeight p S {q} / primeNorm q
      ≤ ∑ q ∈ P.filter fun q => primeNorm q ≤ H, ((p : ℝ) - 1) * (primeNorm q)⁻¹ := by
        refine Finset.sum_le_sum fun q _ => ?_
        rw [supportWeight_singleton, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (allowedWeight_le p S q)
          (inv_nonneg.mpr (primeNorm_pos q).le)
    _ ≤ ∑ q ∈ P, ((p : ℝ) - 1) * (primeNorm q)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun q _ _ => mul_nonneg (p_sub_one_nonneg p) (inv_nonneg.mpr (primeNorm_pos q).le)

theorem weight_intersection_le (S : Finset (PrimeIdeal F))
    (hS : ∀ q : PrimeIdeal F, (p : 𝓞 F) ∈ q.asIdeal → q ∈ S) :
    ∃ A : ℝ, 0 < A ∧ ∀ (H : ℝ) (P : Finset (PrimeIdeal F)) (l : ℕ), 3 ≤ H →
      ∑ᶠ h ∈ {h : Finset (PrimeIdeal F) | setNorm h ≤ H ∧ l ≤ (P ∩ h).card},
          supportWeight p S h ≤
        A * scale p F L H * (((p : ℝ) - 1) * ∑ q ∈ P, (primeNorm q)⁻¹) ^ l / l.factorial := by
  obtain ⟨C, hC, -, -, h3, -⟩ := weightedSupportCounts p F L S hS
  refine ⟨C, hC, fun H P l hH => ?_⟩
  have hs := sum_weight_div_le p S P H
  have hs0 : 0 ≤ ∑ᶠ q ∈ {q | q ∈ (↑P : Set (PrimeIdeal F)) ∧ primeNorm q ≤ H},
      supportWeight p S {q} / primeNorm q :=
    finsum_nonneg fun q => finsum_nonneg fun _ =>
      div_nonneg (supportWeight_nonneg p S {q}) (primeNorm_pos q).le
  have hCs : 0 ≤ C * scale p F L H := mul_nonneg hC.le (scale_nonneg p L (by linarith))
  have key := (h3 ↑P l H hH).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0 hs l) hCs) (Nat.cast_nonneg _))
  refine le_trans (le_of_eq (finsum_mem_congr ?_ fun _ _ => rfl)) key
  ext h
  simp only [Set.mem_ofPred_eq]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩ <;> convert h2 using 2 <;> ext q <;>
    simp [and_comm]

theorem weight_many_primes (S : Finset (PrimeIdeal F))
    (hS : ∀ q : PrimeIdeal F, (p : 𝓞 F) ∈ q.asIdeal → q ∈ S) :
    ∀ M : ℕ, ∃ A : ℝ, ∀ᶠ H : ℝ in atTop,
      (∑ᶠ h ∈ {h : Finset (PrimeIdeal F) | setNorm h ≤ H ∧
          12 * (p : ℝ) * Real.log (Real.log H) < h.card}, supportWeight p S h) *
        Real.log (Real.log H) ^ M ≤ A * scale p F L H := by
  obtain ⟨A, hA, hcount⟩ := weight_intersection_le p L S hS
  obtain ⟨CM, hCM, hmer⟩ := mertens F
  intro M
  refine ⟨A * M.factorial, ?_⟩
  have hb : Tendsto (fun H : ℝ => Real.log (Real.log H)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [eventually_ge_atTop 3, hb.eventually_ge_atTop (11 * CM)] with H hH3 hbH
  set b := Real.log (Real.log H) with hbdef
  have hb0 : 0 ≤ b := loglog_nonneg' hH3
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  set l := ⌈12 * (p : ℝ) * b⌉₊ with hl
  set P := primesUpTo F H with hP
  have hmono := weight_mono p S (H := H) (by linarith)
    (R := fun h => 12 * (p : ℝ) * b < h.card) (R' := fun h => l ≤ (P ∩ h).card)
    (fun h hN hlt => by
      have hsP : h ⊆ P := fun q hq => by
        rw [hP, mem_primesUpTo (by linarith)]
        exact (primeNorm_le_setNorm hq).trans hN
      rw [Finset.inter_eq_right.mpr hsP]
      exact Nat.ceil_le.mpr hlt.le)
  have hσ : ∑ q ∈ P, (primeNorm q)⁻¹ ≤ b + CM := by
    have h1 := (abs_le.mp (hmer H hH3)).2
    rw [B0198.Moment.Arith.reciprocalSum_true] at h1
    linarith
  have hσ0 : 0 ≤ ∑ q ∈ P, (primeNorm q)⁻¹ :=
    Finset.sum_nonneg fun q _ => (inv_pos.mpr (primeNorm_pos q)).le
  have hl12 : 12 * (p : ℝ) * b ≤ l := Nat.le_ceil _
  have hσ' : 0 ≤ ((p : ℝ) - 1) * ∑ q ∈ P, (primeNorm q)⁻¹ :=
    mul_nonneg (p_sub_one_nonneg p) hσ0
  have hcond : 4 * Real.exp 1 * (((p : ℝ) - 1) * ∑ q ∈ P, (primeNorm q)⁻¹) ≤ l := by
    have h4e : 4 * Real.exp 1 ≤ 11 := by
      have := Real.exp_one_lt_d9
      linarith
    have h1 : ((p : ℝ) - 1) * ∑ q ∈ P, (primeNorm q)⁻¹ ≤ ((p : ℝ) - 1) * (b + CM) :=
      mul_le_mul_of_nonneg_left hσ (p_sub_one_nonneg p)
    have h2 : 4 * Real.exp 1 * (((p : ℝ) - 1) * ∑ q ∈ P, (primeNorm q)⁻¹) ≤
        11 * (((p : ℝ) - 1) * (b + CM)) :=
      mul_le_mul h4e h1 hσ' (by norm_num)
    nlinarith
  have htail := B0198.Moment.Arith.pow_div_factorial_le_quarter hσ' l hcond
  have hbM := B0198.Moment.Arith.pow_mul_quarter_le hb0 M l (by nlinarith)
  have hAs : 0 ≤ A * scale p F L H := mul_nonneg hA.le (scale_nonneg p L (by linarith))
  have hbM0 : (0 : ℝ) ≤ b ^ M := pow_nonneg hb0 M
  calc _ ≤ (∑ᶠ h ∈ {h : Finset (PrimeIdeal F) | setNorm h ≤ H ∧ l ≤ (P ∩ h).card},
        supportWeight p S h) * b ^ M := mul_le_mul_of_nonneg_right hmono hbM0
    _ ≤ (A * scale p F L H * (((p : ℝ) - 1) * ∑ q ∈ P, (primeNorm q)⁻¹) ^ l /
        l.factorial) * b ^ M := mul_le_mul_of_nonneg_right (hcount H P l hH3) hbM0
    _ = A * scale p F L H * ((((p : ℝ) - 1) * ∑ q ∈ P, (primeNorm q)⁻¹) ^ l /
        l.factorial) * b ^ M := by ring
    _ ≤ A * scale p F L H * (1 / 4) ^ l * b ^ M := by gcongr
    _ = A * scale p F L H * (b ^ M * (1 / 4) ^ l) := by ring
    _ ≤ A * scale p F L H * M.factorial := mul_le_mul_of_nonneg_left hbM hAs
    _ = A * M.factorial * scale p F L H := by ring

theorem weight_many_small_primes (S : Finset (PrimeIdeal F))
    (hS : ∀ q : PrimeIdeal F, (p : 𝓞 F) ∈ q.asIdeal → q ∈ S) :
    ∀ M : ℕ, ∃ A : ℝ, ∀ᶠ H : ℝ in atTop,
      (∑ᶠ h ∈ {h : Finset (PrimeIdeal F) | setNorm h ≤ H ∧
          Real.log (Real.log H) ^ (1 / 10 : ℝ) < (h.filter fun q =>
            primeNorm q ≤ Real.exp (Real.log (Real.log H) ^ 8)).card}, supportWeight p S h) *
        Real.log (Real.log H) ^ M ≤ A * scale p F L H := by
  obtain ⟨A, hA, hcount⟩ := weight_intersection_le p L S hS
  obtain ⟨B, hB, hmer⟩ := mertens_exp_pow F 8 (by norm_num)
  intro M
  refine ⟨A * (10 * M).factorial, ?_⟩
  have hb : Tendsto (fun H : ℝ => Real.log (Real.log H)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hroot : Tendsto (fun b : ℝ => b ^ (1 / 10 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have haff := affine_log_le_quarter (4 * Real.exp 1 * ((p : ℝ) - 1) * B)
    (4 * Real.exp 1 * ((p : ℝ) - 1) * 8 * 10)
  filter_upwards [eventually_ge_atTop 3, hb.eventually hmer,
    hb.eventually (hroot.eventually haff), hb.eventually_ge_atTop 1] with H hH3 hmerH haffH hb1
  set b := Real.log (Real.log H) with hbdef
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
  have hmono := weight_mono p S (H := H) (by linarith)
    (R := fun h => x < (h.filter fun q => primeNorm q ≤ Real.exp (b ^ 8)).card)
    (R' := fun h => l ≤ (P ∩ h).card)
    (fun h _ hlt => by
      have e : P ∩ h = h.filter fun q => primeNorm q ≤ Real.exp (b ^ 8) := by
        ext q
        rw [Finset.mem_inter, Finset.mem_filter, hP, mem_primesUpTo (Real.exp_pos _).le]
        exact and_comm
      rw [e]
      exact Nat.succ_le_of_lt ((Nat.floor_lt hx0).mpr hlt))
  have hσ : ∑ q ∈ P, (primeNorm q)⁻¹ ≤ B + 8 * Real.log b := by
    rw [← B0198.Moment.Arith.reciprocalSum_true]
    exact_mod_cast hmerH
  have hσ0 : 0 ≤ ∑ q ∈ P, (primeNorm q)⁻¹ :=
    Finset.sum_nonneg fun q _ => (inv_pos.mpr (primeNorm_pos q)).le
  have hσ' : 0 ≤ ((p : ℝ) - 1) * ∑ q ∈ P, (primeNorm q)⁻¹ :=
    mul_nonneg (p_sub_one_nonneg p) hσ0
  have hlogb : Real.log b = 10 * Real.log x := by
    rw [hbx, Real.log_pow]
    norm_num
  have hcond : 4 * Real.exp 1 * (((p : ℝ) - 1) * ∑ q ∈ P, (primeNorm q)⁻¹) ≤ l := by
    have h1 : 4 * Real.exp 1 * (((p : ℝ) - 1) * ∑ q ∈ P, (primeNorm q)⁻¹) ≤
        4 * Real.exp 1 * (((p : ℝ) - 1) * (B + 8 * Real.log b)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hσ (p_sub_one_nonneg p))
        (by positivity)
    have h2 : 4 * Real.exp 1 * ((p : ℝ) - 1) * B +
        4 * Real.exp 1 * ((p : ℝ) - 1) * 8 * 10 * Real.log x ≤ x / 4 := haffH
    rw [hlogb] at h1
    nlinarith
  have htail := B0198.Moment.Arith.pow_div_factorial_le_quarter hσ' l hcond
  have hbM := B0198.Moment.Arith.pow_mul_quarter_le hx0 (10 * M) l hxl
  have hAs : 0 ≤ A * scale p F L H := mul_nonneg hA.le (scale_nonneg p L (by linarith))
  have hbM0 : (0 : ℝ) ≤ b ^ M := pow_nonneg hb0 M
  have hbMx : b ^ M = x ^ (10 * M) := by rw [hbx, ← pow_mul]
  calc _ ≤ (∑ᶠ h ∈ {h : Finset (PrimeIdeal F) | setNorm h ≤ H ∧ l ≤ (P ∩ h).card},
        supportWeight p S h) * b ^ M := mul_le_mul_of_nonneg_right hmono hbM0
    _ ≤ (A * scale p F L H * (((p : ℝ) - 1) * ∑ q ∈ P, (primeNorm q)⁻¹) ^ l /
        l.factorial) * b ^ M := mul_le_mul_of_nonneg_right (hcount H P l hH3) hbM0
    _ = A * scale p F L H * ((((p : ℝ) - 1) * ∑ q ∈ P, (primeNorm q)⁻¹) ^ l /
        l.factorial) * b ^ M := by ring
    _ ≤ A * scale p F L H * (1 / 4) ^ l * b ^ M := by gcongr
    _ = A * scale p F L H * (x ^ (10 * M) * (1 / 4) ^ l) := by rw [hbMx]; ring
    _ ≤ A * scale p F L H * (10 * M).factorial := mul_le_mul_of_nonneg_left hbM hAs
    _ = A * (10 * M).factorial * scale p F L H := by ring

end B0199.Moment.Arith
