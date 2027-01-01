module

public import B0198.Moment.Arith.CellLevels
public import B0198.Moment.Arith.SupportTails

@[expose] public section

namespace B0198.Moment.Arith

open B0198.Arithmetic B0198.Twists NumberField Finset Filter Topology
open scoped Classical

variable {F : Type} [Field F] [NumberField F]

theorem reciprocalSum_true (Y : ℝ) :
    reciprocalSum (fun _ : PrimeIdeal F => True) Y = ∑ p ∈ primesUpTo F Y, (primeNorm p)⁻¹ := by
  unfold reciprocalSum
  simp

theorem log_primeNorm_pos (p : PrimeIdeal F) : 0 < Real.log (primeNorm p) :=
  Real.log_pos (lt_of_lt_of_le one_lt_two (primeNorm_two_le p))

theorem primeNorm_le_of_loglog_le {p : PrimeIdeal F} {x : ℝ}
    (h : Real.log (Real.log (primeNorm p)) ≤ x) : primeNorm p ≤ Real.exp (Real.exp x) := by
  rw [← Real.log_le_iff_le_exp (primeNorm_pos p), ← Real.log_le_iff_le_exp (log_primeNorm_pos p)]
  exact h

theorem loglog_le_of_primeNorm_le {p : PrimeIdeal F} {x : ℝ}
    (h : primeNorm p ≤ Real.exp (Real.exp x)) : Real.log (Real.log (primeNorm p)) ≤ x := by
  rw [Real.log_le_iff_le_exp (log_primeNorm_pos p), Real.log_le_iff_le_exp (primeNorm_pos p)]
  exact h

theorem neg_one_lt_loglog (p : PrimeIdeal F) : -1 < Real.log (Real.log (primeNorm p)) := by
  have h2 : Real.log 2 ≤ Real.log (primeNorm p) :=
    Real.log_le_log two_pos (primeNorm_two_le p)
  have h3 : Real.exp (-1) < Real.log 2 := by
    have := Real.exp_neg_one_lt_d9
    have := Real.log_two_gt_d9
    linarith
  exact (Real.lt_log_iff_exp_lt (log_primeNorm_pos p)).mpr (lt_of_lt_of_le h3 h2)

variable (F) in
theorem sum_inv_window_le : ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ (j : ℤ) (P : Finset (PrimeIdeal F)),
    (∀ p ∈ P, (j : ℝ) ≤ Real.log (Real.log (primeNorm p)) ∧
      Real.log (Real.log (primeNorm p)) ≤ j + 3) →
    ∑ p ∈ P, (primeNorm p)⁻¹ ≤ σ₀ := by
  obtain ⟨C, hC, hmer⟩ := mertens F
  refine ⟨4 + 2 * C, by positivity, fun j P hP => ?_⟩
  have hee : ∀ x : ℝ, 1 ≤ x → (3 : ℝ) ≤ Real.exp (Real.exp x) := by
    intro x hx
    have h1 := Real.add_one_le_exp x
    have h2 := Real.add_one_le_exp (Real.exp x)
    linarith
  have hll : ∀ x : ℝ, Real.log (Real.log (Real.exp (Real.exp x))) = x := fun x => by
    rw [Real.log_exp, Real.log_exp]
  have hnn : ∀ Q : Finset (PrimeIdeal F), 0 ≤ ∑ p ∈ Q, (primeNorm p)⁻¹ := fun Q =>
    Finset.sum_nonneg fun p _ => (inv_pos.mpr (primeNorm_pos p)).le
  rcases le_or_gt j 1 with hj | hj
  · have hj' : (j : ℝ) + 3 ≤ 4 := by
      have : (j : ℝ) ≤ 1 := by exact_mod_cast hj
      linarith
    have hsub : P ⊆ primesUpTo F (Real.exp (Real.exp 4)) := fun p hp => by
      rw [mem_primesUpTo (Real.exp_pos _).le]
      exact primeNorm_le_of_loglog_le ((hP p hp).2.trans hj')
    have h1 := (abs_le.mp (hmer _ (hee 4 (by norm_num)))).2
    rw [reciprocalSum_true, hll] at h1
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun p _ _ => (inv_pos.mpr (primeNorm_pos p)).le) (f := fun p => (primeNorm p)⁻¹)
    linarith
  · have hj1 : (1 : ℝ) ≤ (j : ℝ) - 1 := by
      have : (2 : ℝ) ≤ j := by exact_mod_cast hj
      linarith
    set Y₁ := Real.exp (Real.exp ((j : ℝ) - 1))
    set Y₂ := Real.exp (Real.exp ((j : ℝ) + 3))
    have hY : Y₁ ≤ Y₂ := Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (by linarith))
    have hdisj : Disjoint P (primesUpTo F Y₁) := by
      rw [Finset.disjoint_left]
      intro p hp hp'
      rw [mem_primesUpTo (Real.exp_pos _).le] at hp'
      have := loglog_le_of_primeNorm_le hp'
      linarith [(hP p hp).1]
    have hsub : P ∪ primesUpTo F Y₁ ⊆ primesUpTo F Y₂ := by
      intro p hp
      rw [mem_primesUpTo (Real.exp_pos _).le]
      rcases Finset.mem_union.mp hp with hp | hp
      · exact primeNorm_le_of_loglog_le (hP p hp).2
      · exact ((mem_primesUpTo (Real.exp_pos _).le p).mp hp).trans hY
    have h1 := (abs_le.mp (hmer Y₁ (hee _ hj1))).1
    have h2 := (abs_le.mp (hmer Y₂ (hee _ (by linarith)))).2
    rw [reciprocalSum_true, hll] at h1 h2
    have h3 := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun p _ _ => (inv_pos.mpr (primeNorm_pos p)).le) (f := fun p => (primeNorm p)⁻¹)
    rw [Finset.sum_union hdisj] at h3
    linarith

theorem primeNorm_le_of_mem_support (S : Finset (PrimeIdeal F))
    (hS : ∀ p : PrimeIdeal F, (2 : 𝓞 F) ∈ p.asIdeal → p ∈ S) {X : ℕ} {a : SquareClass F}
    (ha : a ∈ sample (Set.univ : Set (SquareClass F)) X) {p : PrimeIdeal F}
    (hp : p ∈ supportFinset S a) : primeNorm p ≤ X :=
  (primeNorm_le_supportNorm hp).trans (supportNorm_supportFinset_le S hS X a ha.2)

theorem rapidlyDecreasing_window (S : Finset (PrimeIdeal F))
    (hS : ∀ p : PrimeIdeal F, (2 : 𝓞 F) ∈ p.asIdeal → p ∈ S) :
    RapidlyDecreasing fun X a => ¬ ∀ t : ℝ,
      (({p ∈ ({p | p ∉ S ∧ ¬ Even (ord p (Quotient.out a))} : Set (PrimeIdeal F)) |
        t ≤ loglogLevel (Real.exp (Real.log (Real.log X) ^ 8))
          (1 + Real.exp (-Real.log (Real.log X))) p ∧
        loglogLevel (Real.exp (Real.log (Real.log X) ^ 8))
          (1 + Real.exp (-Real.log (Real.log X))) p ≤ t + 1}.ncard : ℕ) : ℝ) ≤
        Real.log (Real.log X) ^ (1 / 5 : ℝ) := by
  obtain ⟨A, hA, hcount⟩ := card_sample_intersection_le S hS
  obtain ⟨σ₀, hσ₀, hwin⟩ := sum_inv_window_le F
  intro M
  refine ⟨5 * A * (5 * (M + 1)).factorial, ?_⟩
  have hb : Tendsto (fun X : ℕ => Real.log (Real.log X)) atTop atTop :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp tendsto_natCast_atTop_atTop
  have hroot : Tendsto (fun b : ℝ => b ^ (1 / 5 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  filter_upwards [eventually_ge_atTop (2 ^ 16),
    hb.eventually (hroot.eventually_ge_atTop (4 * Real.exp 1 * σ₀))] with X hX hroot'
  set b := Real.log (Real.log X) with hbdef
  set Z := Real.exp (b ^ 8) with hZdef
  set ρ := 1 + Real.exp (-b) with hρdef
  have hb2 : 2 ≤ b := two_le_loglog hX
  have hb0 : 0 ≤ b := by linarith
  have hZ : Real.exp 2 ≤ Z := by
    rw [hZdef]
    apply Real.exp_le_exp.mpr
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hb2 8
    linarith
  have hρ1 : 1 < ρ := by
    rw [hρdef]
    linarith [Real.exp_pos (-b)]
  have hρ2 : ρ ≤ 2 := by
    rw [hρdef]
    linarith [Real.exp_le_one_iff.mpr (show -b ≤ 0 by linarith)]
  have hX2 : (2 : ℝ) ≤ X := by
    have : (2 : ℝ) ^ 16 ≤ X := by exact_mod_cast hX
    linarith
  have hlX : 0 < Real.log X := Real.log_pos (by linarith)
  set x := b ^ (1 / 5 : ℝ) with hxdef
  have hx0 : 0 ≤ x := Real.rpow_nonneg hb0 _
  have hbx : b = x ^ (5 : ℕ) := by
    rw [hxdef, ← Real.rpow_natCast, ← Real.rpow_mul hb0]
    norm_num
  set l := ⌊x⌋₊ + 1 with hl
  have hxl : x ≤ l := by
    rw [hl]
    push_cast
    exact (Nat.lt_floor_add_one x).le
  have hx1 : 1 ≤ x := Real.one_le_rpow (by linarith) (by norm_num)
  set J := Finset.Icc (-3 : ℤ) ⌊b⌋ with hJ
  set W : ℤ → Finset (PrimeIdeal F) := fun j => (primesUpTo F X).filter fun p =>
    (j : ℝ) ≤ Real.log (Real.log (primeNorm p)) ∧ Real.log (Real.log (primeNorm p)) ≤ j + 3
    with hW
  set R := (sample_finite (F := F) X).toFinset with hR
  have hlev := fun p : PrimeIdeal F => loglogLevel_bounds (F := F) hZ hρ1 hρ2 p
  have hsub : {a | a ∈ sample (Set.univ : Set (SquareClass F)) X ∧ ¬ ∀ t : ℝ,
      (({p ∈ ({p | p ∉ S ∧ ¬ Even (ord p (Quotient.out a))} : Set (PrimeIdeal F)) |
        t ≤ loglogLevel Z ρ p ∧ loglogLevel Z ρ p ≤ t + 1}.ncard : ℕ) : ℝ) ≤ x} ⊆
      ↑(J.biUnion fun j => R.filter fun a => l ≤ (W j ∩ supportFinset S a).card) := by
    rintro a ⟨ha, hfail⟩
    simp only [not_forall, not_le] at hfail
    obtain ⟨t, ht⟩ := hfail
    set E := {p ∈ ({p | p ∉ S ∧ ¬ Even (ord p (Quotient.out a))} : Set (PrimeIdeal F)) |
      t ≤ loglogLevel Z ρ p ∧ loglogLevel Z ρ p ≤ t + 1} with hE
    have hmemE : ∀ p ∈ E, p ∈ supportFinset S a ∧ primeNorm p ≤ X := by
      intro p hp
      have h1 : p ∈ supportFinset S a := (mem_supportFinset S a p).mpr hp.1
      exact ⟨h1, primeNorm_le_of_mem_support S hS ha h1⟩
    have hEsub : E ⊆ ↑(W ⌊t⌋ ∩ supportFinset S a) := by
      intro p hp
      obtain ⟨h1, h2⟩ := hmemE p hp
      have hf := Int.floor_le t
      have hf' := Int.lt_floor_add_one t
      refine Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩, h1⟩)
      · exact (mem_primesUpTo (Nat.cast_nonneg X) p).mpr h2
      · linarith [hp.2.1, (hlev p).2]
      · linarith [hp.2.2, (hlev p).1]
    have hEfin : (↑(W ⌊t⌋ ∩ supportFinset S a) : Set (PrimeIdeal F)).Finite :=
      Finset.finite_toSet _
    have hEcard := Set.ncard_le_ncard hEsub hEfin
    rw [Set.ncard_coe_finset] at hEcard
    have hEpos : E.Nonempty := by
      apply Set.nonempty_of_ncard_ne_zero
      intro h0
      rw [h0] at ht
      push_cast at ht
      linarith
    obtain ⟨p, hp⟩ := hEpos
    obtain ⟨h1, h2⟩ := hmemE p hp
    have hpX : Real.log (Real.log (primeNorm p)) ≤ b := by
      rw [hbdef]
      exact Real.log_le_log (log_primeNorm_pos p)
        (Real.log_le_log (primeNorm_pos p) h2)
    have hp1 := neg_one_lt_loglog p
    refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨⌊t⌋, ?_, ?_⟩)
    · rw [hJ, Finset.mem_Icc]
      constructor
      · apply Int.le_floor.mpr
        push_cast
        linarith [hp.2.2, (hlev p).1]
      · apply Int.floor_mono
        linarith [hp.2.1, (hlev p).2]
    · refine Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ha, ?_⟩
      have : x < ((W ⌊t⌋ ∩ supportFinset S a).card : ℝ) :=
        lt_of_lt_of_le ht (by exact_mod_cast hEcard)
      exact Nat.succ_le_of_lt ((Nat.floor_lt hx0).mpr this)
  have hle := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at hle
  have hterm : ∀ j ∈ J, ((R.filter fun a => l ≤ (W j ∩ supportFinset S a).card).card : ℝ) ≤
      A * X * (1 / 4) ^ l := by
    intro j _
    have he : (↑(R.filter fun a => l ≤ (W j ∩ supportFinset S a).card) : Set (SquareClass F)) =
        {a | a ∈ sample (Set.univ : Set (SquareClass F)) X ∧
          l ≤ (W j ∩ supportFinset S a).card} := by
      ext a
      rw [Finset.coe_filter]
      show (a ∈ R ∧ _) ↔ (a ∈ sample (Set.univ : Set (SquareClass F)) X ∧ _)
      rw [hR, Set.Finite.mem_toFinset]
    rw [← Set.ncard_coe_finset, he]
    have hσ : ∑ p ∈ W j, (primeNorm p)⁻¹ ≤ σ₀ :=
      hwin j (W j) fun p hp => (Finset.mem_filter.mp hp).2
    have hσ0 : 0 ≤ ∑ p ∈ W j, (primeNorm p)⁻¹ :=
      Finset.sum_nonneg fun p _ => (inv_pos.mpr (primeNorm_pos p)).le
    have hq := pow_div_factorial_le_quarter hσ₀.le l (by linarith)
    have hf : (0 : ℝ) < l.factorial := by exact_mod_cast Nat.factorial_pos l
    have hAX : (0 : ℝ) ≤ A * X := by positivity
    calc _ ≤ A * X * (∑ p ∈ W j, (primeNorm p)⁻¹) ^ l / l.factorial := hcount X (W j) l
      _ = A * X * ((∑ p ∈ W j, (primeNorm p)⁻¹) ^ l / l.factorial) := by ring
      _ ≤ A * X * (σ₀ ^ l / l.factorial) := by gcongr
      _ ≤ A * X * (1 / 4) ^ l := mul_le_mul_of_nonneg_left hq hAX
  have hJc : (J.card : ℝ) ≤ b + 4 := by
    rw [hJ, Int.card_Icc]
    have h0 : 0 ≤ ⌊b⌋ + 1 - (-3) := by
      have : 0 ≤ ⌊b⌋ := Int.floor_nonneg.mpr hb0
      omega
    have e : (((⌊b⌋ + 1 - (-3)).toNat : ℕ) : ℝ) = ((⌊b⌋ + 1 - (-3) : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg h0
    rw [e]
    push_cast
    linarith [Int.floor_le b]
  have hsum : (((J.biUnion fun j => R.filter fun a =>
      l ≤ (W j ∩ supportFinset S a).card).card : ℕ) : ℝ) ≤ (b + 4) * (A * X * (1 / 4) ^ l) := by
    calc _ ≤ ∑ j ∈ J, ((R.filter fun a => l ≤ (W j ∩ supportFinset S a).card).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ j ∈ J, A * X * (1 / 4) ^ l := Finset.sum_le_sum hterm
      _ = J.card * (A * X * (1 / 4) ^ l) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (b + 4) * (A * X * (1 / 4) ^ l) := by
          apply mul_le_mul_of_nonneg_right hJc
          positivity
  have hbM := pow_mul_quarter_le hx0 (5 * (M + 1)) l hxl
  have hbM0 : (0 : ℝ) ≤ b ^ M := pow_nonneg hb0 M
  have hb5 : (b + 4) * b ^ M ≤ 5 * x ^ (5 * (M + 1)) := by
    have e : x ^ (5 * (M + 1)) = b ^ (M + 1) := by rw [hbx, ← pow_mul]
    rw [e, pow_succ]
    nlinarith
  have hAX : (0 : ℝ) ≤ A * X := by positivity
  have hq0 : (0 : ℝ) ≤ (1 / 4) ^ l := by positivity
  calc _ ≤ (((J.biUnion fun j => R.filter fun a =>
        l ≤ (W j ∩ supportFinset S a).card).card : ℕ) : ℝ) * b ^ M :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hbM0
    _ ≤ (b + 4) * (A * X * (1 / 4) ^ l) * b ^ M := mul_le_mul_of_nonneg_right hsum hbM0
    _ = A * X * ((b + 4) * b ^ M * (1 / 4) ^ l) := by ring
    _ ≤ A * X * (5 * x ^ (5 * (M + 1)) * (1 / 4) ^ l) := by gcongr
    _ = 5 * A * X * (x ^ (5 * (M + 1)) * (1 / 4) ^ l) := by ring
    _ ≤ 5 * A * X * (5 * (M + 1)).factorial := by gcongr
    _ = 5 * A * (5 * (M + 1)).factorial * X := by ring

end B0198.Moment.Arith
