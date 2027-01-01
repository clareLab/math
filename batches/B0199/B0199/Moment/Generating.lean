module

public import B0199.Statements.Main
public import B0199.Moment.Descent
public import B0198.RamifiedCharacters.Core.SupportCounts

public section

namespace B0199.Moment.Assembly

open B0199.Moment B0199.Cyclic B0198.Arithmetic Filter Topology Finset

theorem supportSet_enlarged_subset (D : Datum) (χ : PChar D.p D.F D.L) :
    supportSet D.p D.L (enlargedSet D) χ ⊆ supportSet D.p D.L D.S χ :=
  fun _ hq => ⟨fun h => hq.1 ((Arith.enlargedSetSpec D).1 h), hq.2⟩

theorem supportSet_diff_enlarged (D : Datum) (χ : PChar D.p D.F D.L) :
    supportSet D.p D.L D.S χ \ ↑(enlargedSet D) = supportSet D.p D.L (enlargedSet D) χ := by
  ext q
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨supportSet_enlarged_subset D χ h, h.1⟩⟩

theorem mem_supports_iff (D : Datum) (H : ℝ) (χ : PChar D.p D.F D.L) :
    supportSet D.p D.L D.S χ ∈
      {h : Set (PrimeIdeal D.F) | h \ ↑(enlargedSet D) ∈ lowSupports D H} ↔
      χ ∈ LowGood D H := by
  show supportSet D.p D.L D.S χ \ ↑(enlargedSet D) ∈ lowSupports D H ↔
    supportSet D.p D.L (enlargedSet D) χ ∈ lowSupports D H
  rw [supportSet_diff_enlarged]

theorem supportNorm_enlarged_le (D : Datum) (χ : PChar D.p D.F D.L) :
    supportNorm D.p D.L (enlargedSet D) χ ≤ supportNorm D.p D.L D.S χ := by
  obtain ⟨-, -, -, -, hsupp, -⟩ := Arith.characterFibres D.p D.F D.L D.S D.above
  have hf := (hsupp χ).1
  have hf' := hf.subset (supportSet_enlarged_subset D χ)
  unfold B0199.Cyclic.supportNorm
  rw [finprod_mem_eq_finite_toFinset_prod _ hf, finprod_mem_eq_finite_toFinset_prod _ hf']
  exact Finset.prod_le_prod_of_subset_of_one_le₀
    (Set.Finite.toFinset_subset_toFinset.mpr (supportSet_enlarged_subset D χ))
    (fun q _ => zero_le_one.trans (B0198.Moment.one_le_primeNorm q))
    fun q _ _ => B0198.Moment.one_le_primeNorm q

theorem charSample_subset_enlarged (D : Datum) (H : ℝ) :
    charSample D.p D.L D.S H ⊆ charSample D.p D.L (enlargedSet D) H :=
  fun χ hχ => ⟨hχ.1, (supportNorm_enlarged_le D χ).trans hχ.2⟩

theorem charSample_finite (D : Datum) (H : ℝ) : (charSample D.p D.L D.S H).Finite := by
  obtain ⟨-, -, -, hfin, -⟩ := Arith.characterFibres D.p D.F D.L D.S D.above
  exact hfin H

theorem charSample_enlarged_finite (D : Datum) (H : ℝ) :
    (charSample D.p D.L (enlargedSet D) H).Finite := by
  obtain ⟨-, -, -, hfin, -⟩ := Arith.characterFibres D.p D.F D.L (enlargedSet D) (enlargedSet_above
      D)
  exact hfin H

theorem tendsto_log_log : Tendsto (fun H : ℝ => Real.log (Real.log H)) atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

theorem finsum_mem_eq_sum_subtype {α : Type} (A : Set α) [Fintype A] (f : α → ℝ) :
    ∑ᶠ x ∈ A, f x = ∑ x : A, f x := by
  rw [← finsum_set_coe_eq_finsum_mem (f := f) A, finsum_eq_sum_of_fintype]

theorem finsum_mem_le_of_subset {α : Type} {A B : Set α} (h : A ⊆ B) (hB : B.Finite)
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) : ∑ᶠ x ∈ A, f x ≤ ∑ᶠ x ∈ B, f x := by
  rw [finsum_mem_eq_finite_toFinset_sum _ (hB.subset h), finsum_mem_eq_finite_toFinset_sum _ hB]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Set.Finite.toFinset_subset_toFinset.mpr h)
    fun x _ _ => hf x

theorem mul_indicatorR (a : ℝ) (P : Prop) {_ : Decidable P} :
    a * Algebra.indicatorR P = if P then a else 0 := by
  unfold Algebra.indicatorR
  by_cases hP : P
  · rw [ite_eq_left hP, ite_eq_left hP, mul_one]
  · rw [ite_eq_right hP, ite_eq_right hP, mul_zero]

theorem count_enlarged_not_lowGood (D : Datum) (M : ℕ) : ∃ C : ℝ, ∀ᶠ H in atTop,
    ({χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧ χ ∉ LowGood D H}.ncard : ℝ) *
      Real.log (Real.log H) ^ M ≤ C * sc D H := by
  obtain ⟨hsub, hC⟩ := (firstMomentBoundsP.2 D).1 3 le_rfl
  obtain ⟨C, hC⟩ := hC M
  refine ⟨C, ?_⟩
  filter_upwards [hC, tendsto_log_log.eventually_ge_atTop 0] with H hH hb
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hb M)) hH
  have hs : {χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧ χ ∉ LowGood D H} ⊆
      {χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧ χ ∉ Good D 3 H} :=
    fun χ hχ => ⟨hχ.1, fun hg => hχ.2 (hsub H hg)⟩
  exact_mod_cast Set.ncard_le_ncard hs
    ((charSample_enlarged_finite D H).subset fun χ hχ => hχ.1)

theorem count_not_lowGood (D : Datum) (M : ℕ) : ∃ C : ℝ, ∀ᶠ H in atTop,
    ({χ | χ ∈ charSample D.p D.L D.S H ∧ χ ∉ LowGood D H}.ncard : ℝ) *
      Real.log (Real.log H) ^ M ≤ C * sc D H := by
  obtain ⟨C, hC⟩ := count_enlarged_not_lowGood D M
  refine ⟨C, ?_⟩
  filter_upwards [hC, tendsto_log_log.eventually_ge_atTop 0] with H hH hb
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hb M)) hH
  have hs : {χ | χ ∈ charSample D.p D.L D.S H ∧ χ ∉ LowGood D H} ⊆
      {χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧ χ ∉ LowGood D H} :=
    fun χ hχ => ⟨charSample_subset_enlarged D H hχ.1, hχ.2⟩
  exact_mod_cast Set.ncard_le_ncard hs
    ((charSample_enlarged_finite D H).subset fun χ hχ => hχ.1)

theorem tendsto_enlarged_not_lowGood (D : Datum) :
    Tendsto (fun H => ({χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧
      χ ∉ LowGood D H}.ncard : ℝ) / sc D H) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := count_enlarged_not_lowGood D 1
  have hC' : Tendsto (fun _ : ℝ => C) atTop (𝓝 C) := tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hC'.div_atTop tendsto_log_log) ?_ ?_
  · filter_upwards [sc_pos D] with H hs
    exact div_nonneg (Nat.cast_nonneg _) hs.le
  · filter_upwards [hC, sc_pos D, tendsto_log_log.eventually_gt_atTop 0] with H hH hs hb
    rw [div_le_div_iff₀ hs hb]
    rw [pow_one] at hH
    exact hH

theorem tendsto_generating (hB : BrauerInjectivityP) (D : Datum) :
    Tendsto (fun H => ({χ | χ ∈ charSample D.p D.L D.S H ∧
      IsGeneratingP D.p D.L D.ρ D.Z D.S D.C χ}.ncard : ℝ) / sc D H) atTop (𝓝 0) := by
  classical
  have hlim := (tendsto_enlarged_not_lowGood D).add
    (tendsto_finsetSum (Finset.univ : Finset (LowDatum D))
      fun d _ => tendsto_liftableGenerating hB D d)
  rw [Finset.sum_const_zero, zero_add] at hlim
  obtain ⟨-, -, hcov⟩ := firstMomentBoundsP.2 D
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [sc_pos D] with H hs
    exact div_nonneg (Nat.cast_nonneg _) hs.le
  · filter_upwards [hcov, sc_pos D] with H hH hs
    rw [← Finset.sum_div, ← add_div]
    refine (div_le_div_iff_of_pos_right hs).mpr ?_
    let B := {χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧ χ ∉ LowGood D H}
    let E : LowDatum D → Set (PChar D.p D.F D.L) := fun d =>
      {χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧ liftableGenerating d H χ}
    have hsub : {χ | χ ∈ charSample D.p D.L D.S H ∧ IsGeneratingP D.p D.L D.ρ D.Z D.S D.C χ} ⊆
        B ∪ ⋃ d, E d := by
      intro χ hχ
      by_cases hl : χ ∈ LowGood D H
      · obtain ⟨d, hd⟩ := hH χ hl hχ.2
        exact Or.inr (Set.mem_iUnion.2 ⟨d, charSample_subset_enlarged D H hχ.1, hd⟩)
      · exact Or.inl ⟨charSample_subset_enlarged D H hχ.1, hl⟩
    have hfin : (B ∪ ⋃ d, E d).Finite := (charSample_enlarged_finite D H).subset
      (Set.union_subset (fun χ hχ => hχ.1) (Set.iUnion_subset fun d χ hχ => hχ.1))
    have h1 : ({χ | χ ∈ charSample D.p D.L D.S H ∧
        IsGeneratingP D.p D.L D.ρ D.Z D.S D.C χ}.ncard : ℝ) ≤ ((B ∪ ⋃ d, E d).ncard : ℝ) := by
      exact_mod_cast Set.ncard_le_ncard hsub hfin
    have h2 : ((B ∪ ⋃ d, E d).ncard : ℝ) ≤ (B.ncard : ℝ) + ((⋃ d, E d).ncard : ℝ) := by
      exact_mod_cast Set.ncard_union_le _ _
    have h3 : ((⋃ d, E d).ncard : ℝ) ≤ ∑ d, ((E d).ncard : ℝ) := by
      exact_mod_cast Set.ncard_iUnion_le_of_fintype E
    exact (h1.trans h2).trans (add_le_add (le_refl _) h3)

theorem rank_moment (D : Datum) (h : ℕ) : ∃ C₂ : ℝ, ∀ᶠ H in atTop,
    (∑ᶠ χ ∈ charSample D.p D.L D.S H,
      (1 + (selmerRankP D.p D.L D.ρ D.Z D.S D.C χ : ℝ)) ^ (2 * h)) ≤
      C₂ * (1 + Real.log (Real.log H)) ^ (2 * h) * scale D.p D.F D.L H := by
  obtain ⟨-, C, hC⟩ := Arith.selmerRankBound D
  obtain ⟨-, -, -, -, -, hmom⟩ :=
    Arith.supportMoments D.p D.F D.L D.S D.above [] (by simp) [] 1 one_pos (by simp)
  obtain ⟨Cm, hCm⟩ := hmom h
  refine ⟨(1 + |C|) ^ (2 * h) * Cm, ?_⟩
  filter_upwards [hCm] with H hH
  have hfin := charSample_finite D H
  have hpt : ∀ χ : PChar D.p D.F D.L,
      (1 + (selmerRankP D.p D.L D.ρ D.Z D.S D.C χ : ℝ)) ^ (2 * h) ≤
        (1 + |C|) ^ (2 * h) * (1 + ((supportSet D.p D.L D.S χ).ncard : ℝ)) ^ (2 * h) := by
    intro χ
    rw [← mul_pow]
    have h1 := hC χ
    have h2 : (0 : ℝ) ≤ ((supportSet D.p D.L D.S χ).ncard : ℝ) := Nat.cast_nonneg _
    have h3 : C * (1 + ((supportSet D.p D.L D.S χ).ncard : ℝ)) ≤
        |C| * (1 + ((supportSet D.p D.L D.S χ).ncard : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
    have h4 : (0 : ℝ) ≤ |C| := abs_nonneg C
    refine pow_le_pow_left₀ (by positivity) ?_ _
    nlinarith
  calc (∑ᶠ χ ∈ charSample D.p D.L D.S H,
        (1 + (selmerRankP D.p D.L D.ρ D.Z D.S D.C χ : ℝ)) ^ (2 * h))
      ≤ ∑ᶠ χ ∈ charSample D.p D.L D.S H, (1 + |C|) ^ (2 * h) *
          (1 + ((supportSet D.p D.L D.S χ).ncard : ℝ)) ^ (2 * h) := by
        rw [finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin]
        exact Finset.sum_le_sum fun χ _ => hpt χ
    _ = (1 + |C|) ^ (2 * h) * ∑ᶠ χ ∈ charSample D.p D.L D.S H,
          (1 + ((supportSet D.p D.L D.S χ).ncard : ℝ)) ^ (2 * h) := (mul_finsum_mem _ _).symm
    _ ≤ (1 + |C|) ^ (2 * h) *
          (Cm * (1 + Real.log (Real.log H)) ^ (2 * h) * scale D.p D.F D.L H) :=
        mul_le_mul_of_nonneg_left hH (by positivity)
    _ = (1 + |C|) ^ (2 * h) * Cm * (1 + Real.log (Real.log H)) ^ (2 * h) *
          scale D.p D.F D.L H := by ring

theorem rpow_selmer_nonneg (D : Datum) (P : Prop) {_ : Decidable P} (χ : PChar D.p D.F D.L) :
    0 ≤ if P then (D.p : ℝ) ^ ((selmerRankP D.p D.L D.ρ D.Z D.S D.C χ : ℝ) / (D.p - 1))
      else 0 := by
  split_ifs
  · exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  · exact le_rfl

open scoped Classical in
theorem generating_moment (hB : BrauerInjectivityP) (D : Datum) (h : ℕ) :
    Tendsto (fun H => (∑ᶠ χ ∈ charSample D.p D.L D.S H,
      if IsGeneratingP D.p D.L D.ρ D.Z D.S D.C χ then
        (1 + (selmerRankP D.p D.L D.ρ D.Z D.S D.C χ : ℝ)) ^ h else 0) / scale D.p D.F D.L H)
      atTop (𝓝 0) := by
  let _ : ∀ H, Fintype (charSample D.p D.L D.S H) := fun H => (charSample_finite D H).fintype
  obtain ⟨Ce, hCe⟩ := count_not_lowGood D (2 * h + 1)
  obtain ⟨Cm, hCm⟩ := rank_moment D h
  obtain ⟨-, ⟨Cf, hCf⟩, -⟩ := firstMomentBoundsP.2 D
  refine Tendsto.congr (fun H => ?_) (Algebra.scaledRestrictedMoments D.p (fun H => charSample D.p
      D.L D.S H)
    (fun _ χ => IsGeneratingP D.p D.L D.ρ D.Z D.S D.C χ.1) (fun H χ => χ.1 ∈ LowGood D H)
    (fun _ χ => selmerRankP D.p D.L D.ρ D.Z D.S D.C χ.1) (fun H => Real.log (Real.log H))
    (sc D) h (sc_pos D) ?_ tendsto_log_log ?_ ?_ ?_)
  · rw [finsum_mem_eq_sum_subtype]
    exact congrArg (· / sc D H) (Finset.sum_congr rfl fun χ _ => mul_indicatorR _ _)
  · refine (tendsto_generating hB D).congr fun H => ?_
    rw [eventCount_subtype (fun H => charSample D.p D.L D.S H)
      (fun _ χ => IsGeneratingP D.p D.L D.ρ D.Z D.S D.C χ) H]
  · refine ⟨Ce, ?_⟩
    filter_upwards [hCe, sc_pos D] with H hH hs
    rw [eventCount_subtype (fun H => charSample D.p D.L D.S H) (fun H χ => χ ∉ LowGood D H) H,
      div_mul_eq_mul_div, div_le_iff₀ hs]
    exact hH
  · refine ⟨Cm, ?_⟩
    filter_upwards [hCm, sc_pos D] with H hH hs
    rw [div_le_iff₀ hs]
    refine le_trans (le_of_eq ?_) hH
    rw [finsum_mem_eq_sum_subtype]
  · refine ⟨Cf, ?_⟩
    filter_upwards [hCf, sc_pos D] with H hH hs
    rw [div_le_iff₀ hs]
    refine le_trans (le_of_eq ?_) ((finsum_mem_le_of_subset (charSample_subset_enlarged D H)
      (charSample_enlarged_finite D H) fun χ => rpow_selmer_nonneg D _ χ).trans hH)
    rw [finsum_mem_eq_sum_subtype]
    exact Finset.sum_congr rfl fun χ _ => mul_indicatorR _ _

open scoped Classical in
theorem supports_moment (D : Datum) : ∃ (G : ℝ → Set (Set (PrimeIdeal D.F))) (K : ℝ),
    (∀ M : ℕ, ∃ C₁ : ℝ, ∀ᶠ H in atTop,
      ({χ | χ ∈ charSample D.p D.L D.S H ∧ supportSet D.p D.L D.S χ ∉ G H}.ncard : ℝ) *
        Real.log (Real.log H) ^ M ≤ C₁ * scale D.p D.F D.L H) ∧
    ∀ᶠ H in atTop, (∑ᶠ χ ∈ charSample D.p D.L D.S H,
      if supportSet D.p D.L D.S χ ∈ G H ∧ IsGeneratingP D.p D.L D.ρ D.Z D.S D.C χ then
        (D.p : ℝ) ^ ((selmerRankP D.p D.L D.ρ D.Z D.S D.C χ : ℝ) / (D.p - 1)) else 0) ≤
        K * scale D.p D.F D.L H := by
  obtain ⟨-, ⟨Cf, hCf⟩, -⟩ := firstMomentBoundsP.2 D
  refine ⟨fun H => {h | h \ ↑(enlargedSet D) ∈ lowSupports D H}, Cf, fun M => ?_, ?_⟩
  · obtain ⟨C, hC⟩ := count_not_lowGood D M
    refine ⟨C, ?_⟩
    filter_upwards [hC] with H hH
    have e : {χ | χ ∈ charSample D.p D.L D.S H ∧ supportSet D.p D.L D.S χ ∉
        {h : Set (PrimeIdeal D.F) | h \ ↑(enlargedSet D) ∈ lowSupports D H}} =
        {χ | χ ∈ charSample D.p D.L D.S H ∧ χ ∉ LowGood D H} := by
      ext χ
      exact and_congr_right fun _ => not_congr (mem_supports_iff D H χ)
    calc ({χ | χ ∈ charSample D.p D.L D.S H ∧ supportSet D.p D.L D.S χ ∉
          {h : Set (PrimeIdeal D.F) | h \ ↑(enlargedSet D) ∈ lowSupports D H}}.ncard : ℝ) *
          Real.log (Real.log H) ^ M =
        ({χ | χ ∈ charSample D.p D.L D.S H ∧ χ ∉ LowGood D H}.ncard : ℝ) *
          Real.log (Real.log H) ^ M := by rw [e]
      _ ≤ C * sc D H := hH
  · filter_upwards [hCf] with H hH
    refine le_trans (le_of_eq ?_) ((finsum_mem_le_of_subset (charSample_subset_enlarged D H)
      (charSample_enlarged_finite D H) fun χ => rpow_selmer_nonneg D _ χ).trans hH)
    refine finsum_mem_congr rfl fun χ _ => ?_
    by_cases h1 : χ ∈ LowGood D H ∧ IsGeneratingP D.p D.L D.ρ D.Z D.S D.C χ
    · rw [ite_eq_left ⟨(mem_supports_iff D H χ).2 h1.1, h1.2⟩, ite_eq_left h1]
    · rw [ite_eq_right fun h2 => h1 ⟨(mem_supports_iff D H χ).1 h2.1, h2.2⟩, ite_eq_right h1]

theorem sign_symm {p n : ℕ} [Fact p.Prime] (β : LinearMap.BilinForm ℚ_[p] (SpaceP p n))
    (h : (∀ x y, β x y = β y x) ∨ ∀ x y, β x y = -β y x)
    [Decidable (∀ x y, β x y = β y x)] (x y : SpaceP p n) :
    β y x = ((if ∀ x y, β x y = β y x then 1 else -1 : ℤˣ) : ℤ) • β x y := by
  split_ifs with hs
  · rw [Units.val_one, one_smul]
    exact hs y x
  · rcases h with h | h
    · exact absurd h hs
    · rw [Units.val_neg, Units.val_one, neg_smul, one_smul]
      exact h y x

theorem generatingClassesOdd : Statements.GeneratingClassesOdd := by
  classical
  intro hB p _ hp hI F L _ _ _ _ _ n ρ Z S C β hc hZ hcyc habove hss hun hnr hst hne hsym
    hinv hcy hiso r gen b
  let D : Datum :=
    { p := p, odd := hp, inputs := hI, F := F, L := L, n := n, ρ := ρ, Z := Z, S := S, C := C,
      β := β, cont := hc, commute := hZ, cyclotomic := hcyc, above := habove,
      semisimple := hss, unram := hun, noRoot := hnr, stable := hst, ne := hne,
      sign := if ∀ x y, β x y = β y x then 1 else -1, symm := sign_symm β hsym,
      invariant := hinv, cyc := hcy, iso := hiso }
  exact ⟨(Arith.selmerRankBound D).1, charSample_finite D, generating_moment hB D, supports_moment
      D,
    rank_moment D⟩

end B0199.Moment.Assembly
