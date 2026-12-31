module

public import B0198.Moment.Arith.ProductCounts
public import B0198.Moment.Arith.SplitPrimes
public import B0198.Arithmetic.SplitReciprocals

@[expose] public section

namespace B0198.Moment.Arith

open B0198.Arithmetic B0198.Twists NumberField Finset Filter Topology Asymptotics
open scoped Classical

theorem sum_range_pow_div_factorial_le {σ : ℝ} (hσ : 0 ≤ σ) (m : ℕ) :
    ∑ j ∈ Finset.range m, σ ^ j / j.factorial ≤ 2 ^ m * Real.exp (σ / 2) := by
  have h := Real.sum_le_exp_of_nonneg (show 0 ≤ σ / 2 by linarith) m
  calc ∑ j ∈ Finset.range m, σ ^ j / j.factorial
        = ∑ j ∈ Finset.range m, 2 ^ j * ((σ / 2) ^ j / j.factorial) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [div_pow]
          field_simp
    _ ≤ ∑ j ∈ Finset.range m, 2 ^ m * ((σ / 2) ^ j / j.factorial) := by
          apply Finset.sum_le_sum
          intro j hj
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact pow_le_pow_right₀ (by norm_num) (Finset.mem_range.mp hj).le
    _ = 2 ^ m * ∑ j ∈ Finset.range m, (σ / 2) ^ j / j.factorial := by rw [Finset.mul_sum]
    _ ≤ 2 ^ m * Real.exp (σ / 2) := mul_le_mul_of_nonneg_left h (by positivity)

theorem pow_mul_exp_neg_mul_le {x c : ℝ} (hx : 0 ≤ x) (hc : 0 < c) (N : ℕ) :
    x ^ N * Real.exp (-(c * x)) ≤ N.factorial * (1 / c) ^ N := by
  have h := pow_mul_exp_neg_le (mul_nonneg hc.le hx) N
  rw [mul_pow] at h
  have hcN : 0 < c ^ N := pow_pos hc N
  rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ hcN]
  calc x ^ N * Real.exp (-(c * x)) * c ^ N = c ^ N * x ^ N * Real.exp (-(c * x)) := by ring
    _ ≤ N.factorial := h

variable {F : Type} [Field F] [NumberField F]

theorem card_supports_few_le (P V : Finset (PrimeIdeal F)) {X : ℝ} (hX : 1 < X)
    (m : ℕ) (hlog : ∀ s₁ ⊆ V, s₁.card < m → Real.log X / 2 ≤ Real.log (X / supportNorm s₁)) :
    ((P.powerset.filter fun s => supportNorm s ≤ X ∧ (s ∩ V).card < m).card : ℝ) ≤
      2 * (1 + Module.finrank ℚ F * Real.log 4) * X * primeProduct (P \ V) / Real.log X *
        ∑ j ∈ Finset.range m, (∑ p ∈ V, (primeNorm p)⁻¹) ^ j / j.factorial := by
  set c := 2 * (1 + Module.finrank ℚ F * Real.log 4) * X * primeProduct (P \ V) / Real.log X
    with hc
  have hlX : 0 < Real.log X := Real.log_pos hX
  have hX0 : 0 < X := by linarith
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hpp := primeProduct_pos (P \ V)
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  set T₂ : Finset (PrimeIdeal F) → Finset (Finset (PrimeIdeal F)) := fun s₁ =>
    (P \ V).powerset.filter fun s₂ => supportNorm s₂ ≤ X / supportNorm s₁ with hT₂
  have hsub : (P.powerset.filter fun s => supportNorm s ≤ X ∧ (s ∩ V).card < m) ⊆
      (Finset.range m).biUnion fun j => (V.powersetCard j).biUnion fun s₁ =>
        (T₂ s₁).image fun s₂ => s₁ ∪ s₂ := by
    intro s hs
    obtain ⟨hsP, hsX, hsm⟩ := Finset.mem_filter.mp hs
    rw [Finset.mem_powerset] at hsP
    refine Finset.mem_biUnion.mpr ⟨(s ∩ V).card, Finset.mem_range.mpr hsm,
      Finset.mem_biUnion.mpr ⟨s ∩ V, Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, rfl⟩,
        Finset.mem_image.mpr ⟨s \ V, ?_, ?_⟩⟩⟩
    · show s \ V ∈ (P \ V).powerset.filter fun s₂ => supportNorm s₂ ≤ X / supportNorm (s ∩ V)
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.sdiff_subset_sdiff hsP (Finset.Subset.refl V)), ?_⟩
      rw [le_div_iff₀ (supportNorm_pos _)]
      have e : supportNorm (s \ V) * supportNorm (s ∩ V) = supportNorm s := by
        rw [supportNorm, supportNorm, supportNorm, norm_supportIdeal, norm_supportIdeal,
          norm_supportIdeal, ← Finset.sdiff_inter_self_left s V,
          Finset.prod_sdiff Finset.inter_subset_left]
      rw [e]
      exact hsX
    · ext p
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
  have hT₂card : ∀ s₁ ⊆ V, s₁.card < m → ((T₂ s₁).card : ℝ) ≤ c * (supportNorm s₁)⁻¹ := by
    intro s₁ hs₁ hcard
    have hN := supportNorm_pos s₁
    have hy : 0 < X / supportNorm s₁ := div_pos hX0 hN
    have h := support_count_log_le (P \ V) (T₂ s₁) (Finset.filter_subset _ _) hy
      (fun s hs => (Finset.mem_filter.mp hs).2)
    have hl := hlog s₁ hs₁ hcard
    have h2 : ((T₂ s₁).card : ℝ) * (Real.log X / 2) ≤
        (1 + Module.finrank ℚ F * Real.log 4) * (X / supportNorm s₁) * primeProduct (P \ V) :=
      le_trans (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)) h
    have e : c * (supportNorm s₁)⁻¹ = (1 + Module.finrank ℚ F * Real.log 4) *
        (X / supportNorm s₁) * primeProduct (P \ V) / (Real.log X / 2) := by
      rw [hc]
      field_simp
    rw [e, le_div_iff₀ (by positivity)]
    exact h2
  have hσ0 : ∀ p : PrimeIdeal F, 0 ≤ (primeNorm p)⁻¹ := fun p => (inv_pos.mpr (primeNorm_pos p)).le
  calc ((P.powerset.filter fun s => supportNorm s ≤ X ∧ (s ∩ V).card < m).card : ℝ)
        ≤ (((Finset.range m).biUnion fun j => (V.powersetCard j).biUnion fun s₁ =>
          (T₂ s₁).image fun s₂ => s₁ ∪ s₂).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ j ∈ Finset.range m, (((V.powersetCard j).biUnion fun s₁ =>
          (T₂ s₁).image fun s₂ => s₁ ∪ s₂).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ j ∈ Finset.range m, ∑ s₁ ∈ V.powersetCard j, c * (supportNorm s₁)⁻¹ := by
          apply Finset.sum_le_sum
          intro j hj
          calc _ ≤ ∑ s₁ ∈ V.powersetCard j, (((T₂ s₁).image fun s₂ => s₁ ∪ s₂).card : ℝ) := by
                exact_mod_cast Finset.card_biUnion_le
            _ ≤ ∑ s₁ ∈ V.powersetCard j, ((T₂ s₁).card : ℝ) := by
                apply Finset.sum_le_sum
                intro s₁ _
                exact_mod_cast Finset.card_image_le
            _ ≤ _ := by
                apply Finset.sum_le_sum
                intro s₁ hs₁
                obtain ⟨h1, h2⟩ := Finset.mem_powersetCard.mp hs₁
                exact hT₂card s₁ h1 (h2 ▸ Finset.mem_range.mp hj)
    _ = c * ∑ j ∈ Finset.range m, ∑ s₁ ∈ V.powersetCard j, ∏ p ∈ s₁, (primeNorm p)⁻¹ := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro s₁ _
          rw [supportNorm, norm_supportIdeal, Finset.prod_inv_distrib]
    _ ≤ c * ∑ j ∈ Finset.range m, (∑ p ∈ V, (primeNorm p)⁻¹) ^ j / j.factorial := by
          apply mul_le_mul_of_nonneg_left _ hc0
          exact Finset.sum_le_sum fun j _ => sum_powersetCard_prod_le V _ hσ0 j

theorem rapidlyDecreasing_split {L : Type} [Field L] [Algebra F L] [IsAlgClosure F L]
    (S : Finset (PrimeIdeal F)) (hS : ∀ p : PrimeIdeal F, (2 : 𝓞 F) ∈ p.asIdeal → p ∈ S)
    (K : IntermediateField F L) (hK : FiniteDimensional F K ∧ IsGalois F K)
    (I : ℝ → ℝ × ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hI : ∀ᶠ b : ℝ in atTop, b ^ (0.35 : ℝ) ≤ (I b).1 ∧ (I b).2 ≤ 0.9 * b ∧
      δ * b ^ (0.35 : ℝ) ≤ (I b).2 - (I b).1) :
    RapidlyDecreasing fun X a => ¬ ((({p ∈ {p ∈ ({p | p ∉ S ∧ ¬ Even (ord p (Quotient.out a))}
        : Set (PrimeIdeal F)) | Real.exp (Real.log (Real.log X) ^ 8) < primeNorm p} |
      (I (Real.log (Real.log X))).1 ≤ loglogLevel (Real.exp (Real.log (Real.log X) ^ 8))
          (1 + Real.exp (-Real.log (Real.log X))) p ∧
      loglogLevel (Real.exp (Real.log (Real.log X) ^ 8))
          (1 + Real.exp (-Real.log (Real.log X))) p ≤ (I (Real.log (Real.log X))).2 ∧
      ∀ g ∈ decomposition L (.inl p), g ∈ K.fixingSubgroup}.ncard : ℕ) : ℝ) ≥
        ((I (Real.log (Real.log X))).2 - (I (Real.log (Real.log X))).1) /
          (8 * Module.finrank F K)) := by
  obtain ⟨hfd, hgal⟩ := hK
  have : NumberField K := NumberField.of_module_finite F K
  obtain ⟨CK, hCK, hsplit⟩ := splitReciprocals F K
  obtain ⟨CM, hCM, hmer⟩ := mertens F
  obtain ⟨C', hC'⟩ := oddPrimes_fibre_bound S
  set D := (Module.finrank F K : ℝ) with hD
  have hD1 : 1 ≤ D := Nat.one_le_cast.mpr (Module.finrank_pos (R := F) (M := K))
  set c₁ := 1 + (Module.finrank ℚ F : ℝ) * Real.log 4 with hc₁
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hc₁0 : 0 < c₁ := by positivity
  set s0 := (S.card : ℝ) with hs0
  have hs00 : 0 ≤ s0 := Nat.cast_nonneg _
  set E := 2 + CK + s0 with hE
  intro M
  refine ⟨C' * (2 * c₁ * Real.exp CM) * Real.exp E * ((3 * M).factorial * (1 / (δ / (4 * D))) ^
    (3 * M)), ?_⟩
  have hb : Tendsto (fun X : ℕ => Real.log (Real.log X)) atTop atTop :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp tendsto_natCast_atTop_atTop
  have hE3 : ∀ᶠ b : ℝ in atTop, 8 * Real.log b ≤ b ^ (0.35 : ℝ) := by
    have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 0.35)).bound
      (by norm_num : (0 : ℝ) < 1 / 8)
    filter_upwards [h, eventually_ge_atTop 1] with b hb hb1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hb1),
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hb
    linarith
  have hE4 : ∀ᶠ b : ℝ in atTop, 2 * (b + 1) ≤ Real.exp (0.1 * b) := by
    filter_upwards [eventually_ge_atTop 402] with b hb
    have h := Real.pow_div_factorial_le_exp (0.1 * b) (by linarith) 2
    norm_num [Nat.factorial] at h
    nlinarith
  filter_upwards [eventually_ge_atTop (2 ^ 16), hb.eventually hI, hb.eventually hE3,
    hb.eventually hE4] with X hX hIX hE3X hE4X
  obtain ⟨hb2, hZ, hρ1, hρ2, hexpb⟩ := scale_bounds hX
  set b := Real.log (Real.log X) with hbdef
  set Z := Real.exp (b ^ 8) with hZdef
  set ρ := 1 + Real.exp (-b) with hρdef
  set u := (I b).1 with hu
  set v := (I b).2 with hv
  obtain ⟨hub, hvb, hvu⟩ := hIX
  have hb0 : 0 ≤ b := by linarith
  have hX3 : (3 : ℝ) ≤ X := by
    have : (2 : ℝ) ^ 16 ≤ X := by exact_mod_cast hX
    linarith
  have hX1 : (1 : ℝ) < X := by linarith
  have hlX : 0 < Real.log X := Real.log_pos hX1
  set xx := b ^ (0.35 : ℝ) with hxx
  have hxx1 : 1 ≤ xx := Real.one_le_rpow (by linarith) (by norm_num)
  have hu1 : 1 ≤ u := le_trans hxx1 hub
  have hvu0 : 0 ≤ v - u := le_trans (by positivity) hvu
  set Y₁ := Real.exp (Real.exp (u + 1)) with hY₁
  set Y₂ := Real.exp (Real.exp v) with hY₂
  have hee : ∀ t : ℝ, 1 ≤ t → (3 : ℝ) ≤ Real.exp (Real.exp t) := by
    intro t ht
    have h1 := Real.add_one_le_exp t
    have h2 := Real.add_one_le_exp (Real.exp t)
    linarith
  have hY₁3 : (3 : ℝ) ≤ Y₁ := hee _ (by linarith)
  have hY₂3 : (3 : ℝ) ≤ Y₂ := hee _ (by linarith)
  have hZY₁ : Z ≤ Y₁ := by
    rw [hZdef, hY₁]
    apply Real.exp_le_exp.mpr
    have hb8 : b ^ 8 = Real.exp (8 * Real.log b) := by
      rw [show (8 : ℝ) * Real.log b = Real.log (b ^ 8) by rw [Real.log_pow]; norm_num,
        Real.exp_log (by positivity)]
    rw [hb8]
    apply Real.exp_le_exp.mpr
    linarith
  have hY₂X : Y₂ ≤ X := by
    rw [hY₂]
    have h1 : Real.exp v ≤ Real.log X := by
      rw [← hexpb]
      exact Real.exp_le_exp.mpr (by linarith)
    calc Real.exp (Real.exp v) ≤ Real.exp (Real.log X) := Real.exp_le_exp.mpr h1
      _ = X := Real.exp_log (by linarith)
  set P := primesUpTo F X with hP
  set V := (primesUpTo F Y₂).filter fun p => p ∉ S ∧ splitsCompletely K p ∧ Y₁ < primeNorm p
    with hV
  have hVP : V ⊆ P := by
    intro p hp
    have h1 := (Finset.mem_filter.mp hp).1
    rw [mem_primesUpTo (by linarith)] at h1
    rw [hP, mem_primesUpTo (Nat.cast_nonneg X)]
    exact h1.trans hY₂X
  have hnn : ∀ p : PrimeIdeal F, 0 ≤ (primeNorm p)⁻¹ := fun p => (inv_pos.mpr (primeNorm_pos p)).le
  set σ := ∑ p ∈ V, (primeNorm p)⁻¹ with hσdef
  have hσ0 : 0 ≤ σ := Finset.sum_nonneg fun p _ => hnn p
  have hσ : (v - u - 1) / D - 2 * CK - s0 ≤ σ := by
    set A := (primesUpTo F Y₂).filter fun p => splitsCompletely K p with hA
    have h1 := Finset.sum_filter_add_sum_filter_not A (fun p => p ∈ S) (fun p => (primeNorm p)⁻¹)
    set B := A.filter fun p => p ∉ S with hB
    have h2 := Finset.sum_filter_add_sum_filter_not B (fun p => Y₁ < primeNorm p)
      (fun p => (primeNorm p)⁻¹)
    have h3 : ∑ p ∈ A.filter (fun p => p ∈ S), (primeNorm p)⁻¹ ≤ s0 := by
      calc _ ≤ ∑ p ∈ S, (primeNorm p)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => (Finset.mem_filter.mp hp).2)
              (fun p _ _ => hnn p)
        _ ≤ ∑ p ∈ S, (1 : ℝ) := Finset.sum_le_sum fun p _ =>
            inv_le_one_of_one_le₀ (le_trans (by norm_num) (primeNorm_two_le p))
        _ = s0 := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have h4 : ∑ p ∈ B.filter (fun p => Y₁ < primeNorm p), (primeNorm p)⁻¹ ≤ σ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => hnn p)
      intro p hp
      obtain ⟨hpB, hp1⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpA, hpS⟩ := Finset.mem_filter.mp hpB
      obtain ⟨hp2, hpsc⟩ := Finset.mem_filter.mp hpA
      exact Finset.mem_filter.mpr ⟨hp2, hpS, hpsc, hp1⟩
    have h5 : ∑ p ∈ B.filter (fun p => ¬ Y₁ < primeNorm p), (primeNorm p)⁻¹ ≤
        reciprocalSum (K := F) (splitsCompletely K) Y₁ := by
      unfold reciprocalSum
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => hnn p)
      intro p hp
      obtain ⟨hpB, hp1⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpA, -⟩ := Finset.mem_filter.mp hpB
      obtain ⟨-, hpsc⟩ := Finset.mem_filter.mp hpA
      exact Finset.mem_filter.mpr ⟨(mem_primesUpTo (by linarith) p).mpr (not_lt.mp hp1), hpsc⟩
    have h6 : reciprocalSum (K := F) (splitsCompletely K) Y₂ = ∑ p ∈ A, (primeNorm p)⁻¹ := rfl
    have h7 := (abs_le.mp (hsplit Y₂ hY₂3)).1
    have h8 := (abs_le.mp (hsplit Y₁ hY₁3)).2
    rw [hY₂, Real.log_exp, Real.log_exp] at h7
    rw [hY₁, Real.log_exp, Real.log_exp] at h8
    have h9 : (v - u - 1) / D = v / D - (u + 1) / D := by ring
    rw [← hY₂] at h7
    rw [← hY₁] at h8
    linarith
  set m := ⌈(v - u) / (8 * D)⌉₊ with hm
  have hm1 : (m : ℝ) < (v - u) / (8 * D) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hmb : (v - u) / (8 * D) ≤ b := by
    calc (v - u) / (8 * D) ≤ v - u := div_le_self hvu0 (by linarith)
      _ ≤ b := by linarith
  have hlog : ∀ s₁ ⊆ V, s₁.card < m → Real.log X / 2 ≤ Real.log (X / supportNorm s₁) := by
    intro s₁ hs₁ hcard
    have hcard' : (s₁.card : ℝ) ≤ b := by
      have : (s₁.card : ℝ) + 1 ≤ m := by exact_mod_cast hcard
      linarith
    have hNs : Real.log (supportNorm s₁) ≤ s₁.card * Real.exp v := by
      rw [supportNorm, norm_supportIdeal, Real.log_prod (fun p _ => (primeNorm_pos p).ne')]
      calc ∑ p ∈ s₁, Real.log (primeNorm p) ≤ ∑ p ∈ s₁, Real.exp v := by
            apply Finset.sum_le_sum
            intro p hp
            have h1 := (Finset.mem_filter.mp (hs₁ hp)).1
            rw [mem_primesUpTo (by linarith)] at h1
            rw [Real.log_le_iff_le_exp (primeNorm_pos p)]
            exact h1
        _ = s₁.card * Real.exp v := by rw [Finset.sum_const, nsmul_eq_mul]
    have hev : Real.exp v ≤ Real.exp (0.9 * b) := Real.exp_le_exp.mpr hvb
    have hsplitb : Real.exp b = Real.exp (0.9 * b) * Real.exp (0.1 * b) := by
      rw [← Real.exp_add]
      ring_nf
    have hkey : b * Real.exp (0.9 * b) ≤ Real.log X / 2 := by
      rw [← hexpb, hsplitb]
      have h0 : 0 < Real.exp (0.9 * b) := Real.exp_pos _
      nlinarith
    rw [Real.log_div (by linarith) (supportNorm_pos s₁).ne']
    have h1 : (s₁.card : ℝ) * Real.exp v ≤ b * Real.exp (0.9 * b) :=
      mul_le_mul hcard' hev (Real.exp_pos _).le hb0
    linarith
  set T := P.powerset.filter fun s => supportNorm s ≤ X ∧ (s ∩ V).card < m with hT
  have hTcard := card_supports_few_le P V hX1 m hlog
  rw [← hσdef, ← hT] at hTcard
  have hpp : primeProduct (P \ V) ≤ Real.log X * Real.exp (CM - σ) := by
    have h1 := (log_primeProduct_bounds (P \ V)).1
    have h2 := Finset.sum_sdiff hVP (f := fun p => (primeNorm p)⁻¹)
    have h3 := (abs_le.mp (hmer X hX3)).2
    rw [reciprocalSum_true] at h3
    rw [← hexpb, ← Real.exp_add, ← Real.log_le_log_iff (primeProduct_pos _) (Real.exp_pos _),
      Real.log_exp]
    rw [← hP] at h3
    linarith
  have hgeom := sum_range_pow_div_factorial_le hσ0 m
  have hexp : (2 : ℝ) ^ m * Real.exp (-(σ / 2)) ≤
      Real.exp E * Real.exp (-((v - u) / (4 * D))) := by
    rw [← Real.exp_add, show (2 : ℝ) ^ m = Real.exp (m * Real.log 2) by
      rw [← Real.log_pow, Real.exp_log (by positivity)], ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hl2 := Real.log_two_lt_d9
    have hl20 : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
    set w := (v - u) / D with hw
    have hw0 : 0 ≤ w := div_nonneg hvu0 (by linarith)
    have e1 : (v - u) / (8 * D) = w / 8 := by rw [hw]; field_simp
    have e2 : (v - u) / (4 * D) = w / 4 := by rw [hw]; field_simp
    have e3 : (v - u - 1) / D = w - 1 / D := by rw [hw]; field_simp
    have hD' : 1 / D ≤ 1 := by rw [div_le_one (by linarith)]; exact hD1
    rw [e1] at hm1
    rw [e3] at hσ
    rw [e2, hE]
    have hm2 : (m : ℝ) * Real.log 2 ≤ (w / 8 + 1) * 0.7 := by
      apply mul_le_mul hm1.le (by linarith) hl20 (by positivity)
    linarith
  have hcT : (T.card : ℝ) ≤ 2 * c₁ * Real.exp CM * X *
      (Real.exp E * Real.exp (-((v - u) / (4 * D)))) := by
    have hX0 : (0 : ℝ) < X := by linarith
    calc (T.card : ℝ) ≤ 2 * c₁ * X * primeProduct (P \ V) / Real.log X *
          ∑ j ∈ Finset.range m, σ ^ j / j.factorial := hTcard
      _ ≤ 2 * c₁ * X * (Real.log X * Real.exp (CM - σ)) / Real.log X *
          (2 ^ m * Real.exp (σ / 2)) := by
          gcongr
      _ = 2 * c₁ * Real.exp CM * X * (2 ^ m * Real.exp (-(σ / 2))) := by
          rw [sub_eq_add_neg, Real.exp_add]
          field_simp
          rw [show Real.exp (-σ) * Real.exp (σ / 2) = Real.exp (-(σ / 2)) by
            rw [← Real.exp_add]; ring_nf]
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left hexp
          positivity
  have hsub : {a | a ∈ sample (Set.univ : Set (SquareClass F)) X ∧ ¬ ((({p ∈ {p ∈
      ({p | p ∉ S ∧ ¬ Even (ord p (Quotient.out a))} : Set (PrimeIdeal F)) | Z < primeNorm p} |
      u ≤ loglogLevel Z ρ p ∧ loglogLevel Z ρ p ≤ v ∧
      ∀ g ∈ decomposition L (.inl p), g ∈ K.fixingSubgroup}.ncard : ℕ) : ℝ) ≥
        (v - u) / (8 * D))} ⊆ ↑(T.biUnion fun s => (hC' ↑s).1.toFinset) := by
    rintro a ⟨ha, hfail⟩
    rw [ge_iff_le, not_le] at hfail
    set sF := supportFinset S a with hsF
    set R := {p ∈ {p ∈ ({p | p ∉ S ∧ ¬ Even (ord p (Quotient.out a))} : Set (PrimeIdeal F)) |
      Z < primeNorm p} | u ≤ loglogLevel Z ρ p ∧ loglogLevel Z ρ p ≤ v ∧
      ∀ g ∈ decomposition L (.inl p), g ∈ K.fixingSubgroup} with hR
    have hRfin : R.Finite := (Finset.finite_toSet sF).subset fun p hp =>
      Finset.mem_coe.mpr ((mem_supportFinset S a p).mpr hp.1.1)
    have hRsub : (↑(sF ∩ V) : Set (PrimeIdeal F)) ⊆ R := by
      intro p hp
      obtain ⟨hpF, hpV⟩ := Finset.mem_inter.mp (Finset.mem_coe.mp hp)
      obtain ⟨hp2, -, hpsc, hp1⟩ := Finset.mem_filter.mp hpV
      rw [mem_primesUpTo (by linarith)] at hp2
      have hlev := loglogLevel_bounds (F := F) hZ hρ1 hρ2 p
      have hll1 : u + 1 < Real.log (Real.log (primeNorm p)) := by
        by_contra hneg
        have := primeNorm_le_of_loglog_le (not_lt.mp hneg)
        rw [← hY₁] at this
        linarith
      have hll2 : Real.log (Real.log (primeNorm p)) ≤ v := loglog_le_of_primeNorm_le hp2
      refine ⟨⟨(mem_supportFinset S a p).mp hpF, lt_of_le_of_lt hZY₁ hp1⟩, by linarith [hlev.1],
        by linarith [hlev.2], ?_⟩
      exact decomposition_le_of_split K p hpsc
    have hcardR := Set.ncard_le_ncard hRsub hRfin
    rw [Set.ncard_coe_finset] at hcardR
    have hlt : (sF ∩ V).card < m := by
      have h1 : (((sF ∩ V).card : ℕ) : ℝ) < m :=
        lt_of_le_of_lt (by exact_mod_cast hcardR) (lt_of_lt_of_le hfail (Nat.le_ceil _))
      exact_mod_cast h1
    refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨sF, ?_, ?_⟩)
    · refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun p hp =>
        (mem_primesUpTo (Nat.cast_nonneg X) p).mpr (primeNorm_le_of_mem_support S hS ha hp),
          supportNorm_supportFinset_le S hS X a ha.2, hlt⟩
    · rw [Set.Finite.mem_toFinset]
      show oddPrimes S a = ↑sF
      rw [hsF, coe_supportFinset]
  have hle := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at hle
  have hfib : (((T.biUnion fun s => (hC' ↑s).1.toFinset).card : ℕ) : ℝ) ≤ C' * T.card := by
    calc _ ≤ ∑ s ∈ T, ((hC' ↑s).1.toFinset.card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ s ∈ T, (C' : ℝ) := by
          apply Finset.sum_le_sum
          intro s _
          rw [← Set.ncard_eq_toFinset_card _ (hC' ↑s).1]
          exact_mod_cast (hC' _).2
      _ = C' * T.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hbM0 : (0 : ℝ) ≤ b ^ M := pow_nonneg hb0 M
  have hbx : b ^ M ≤ xx ^ (3 * M) := by
    have h1 : b ≤ xx ^ 3 := by
      rw [hxx, ← Real.rpow_natCast, ← Real.rpow_mul hb0]
      calc b = b ^ (1 : ℝ) := (Real.rpow_one b).symm
        _ ≤ b ^ ((0.35 : ℝ) * ((3 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [pow_mul]
    exact pow_le_pow_left₀ hb0 h1 M
  have hdecay : Real.exp (-((v - u) / (4 * D))) ≤ Real.exp (-((δ / (4 * D)) * xx)) := by
    apply Real.exp_le_exp.mpr
    rw [neg_le_neg_iff]
    rw [show δ / (4 * D) * xx = δ * xx / (4 * D) by ring]
    exact div_le_div_of_nonneg_right hvu (by positivity)
  have hfin := pow_mul_exp_neg_mul_le (by positivity : (0 : ℝ) ≤ xx)
    (by positivity : 0 < δ / (4 * D)) (3 * M)
  have hC'0 : (0 : ℝ) ≤ C' := Nat.cast_nonneg _
  have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have hA0 : 0 ≤ 2 * c₁ * Real.exp CM * X :=
    mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hc₁0.le) (Real.exp_pos _).le) hX0
  have hstep : C' * (2 * c₁ * Real.exp CM * X * (Real.exp E * Real.exp (-((v - u) / (4 * D))))) *
      b ^ M ≤ C' * (2 * c₁ * Real.exp CM * X * (Real.exp E * Real.exp (-((δ / (4 * D)) * xx)))) *
        xx ^ (3 * M) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hdecay (Real.exp_pos E).le) hA0) hC'0) hbx hbM0
      (mul_nonneg hC'0 (mul_nonneg hA0 (mul_nonneg (Real.exp_pos E).le (Real.exp_pos _).le)))
  have hK0 : 0 ≤ C' * (2 * c₁ * Real.exp CM) * Real.exp E * X := by
    have h1 : 0 ≤ 2 * c₁ * Real.exp CM :=
      mul_nonneg (mul_nonneg two_pos.le hc₁0.le) (Real.exp_pos _).le
    exact mul_nonneg (mul_nonneg (mul_nonneg hC'0 h1) (Real.exp_pos _).le) hX0
  calc _ ≤ (((T.biUnion fun s => (hC' ↑s).1.toFinset).card : ℕ) : ℝ) * b ^ M :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hbM0
    _ ≤ C' * (2 * c₁ * Real.exp CM * X * (Real.exp E * Real.exp (-((v - u) / (4 * D))))) *
          b ^ M := by
        apply mul_le_mul_of_nonneg_right _ hbM0
        exact hfib.trans (mul_le_mul_of_nonneg_left hcT hC'0)
    _ ≤ C' * (2 * c₁ * Real.exp CM * X * (Real.exp E * Real.exp (-((δ / (4 * D)) * xx)))) *
          xx ^ (3 * M) := hstep
    _ = C' * (2 * c₁ * Real.exp CM) * Real.exp E * X *
          (xx ^ (3 * M) * Real.exp (-((δ / (4 * D)) * xx))) := by ring
    _ ≤ C' * (2 * c₁ * Real.exp CM) * Real.exp E * X *
          ((3 * M).factorial * (1 / (δ / (4 * D))) ^ (3 * M)) :=
        mul_le_mul_of_nonneg_left hfin hK0
    _ = _ := by ring

end B0198.Moment.Arith
