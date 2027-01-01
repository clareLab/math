module

public import B0199.Moment.Means.MajorantFacts
public import B0199.Moment.Means.MajorantRectangle
public import B0199.Moment.Means.RayModulusBound
public import B0199.Moment.Means.CompositumDegree
public import B0198.Moment.Means.MajorantSplit
public import B0198.Moment.Means.ColumnTransfer

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment B0199.Moment.Cube B0198.Sums
open NumberField Finset
open B0198.Moment.Means (vertex flips majorant_add majorant_congr majorant_mono majorant_of_rows
  frobenius_under)

def rectangleBound (K₀ A B Δ : ℝ) (n : ℕ) (C₀ : ℝ) : ℝ :=
  K₀ * A * B * ((1 + Real.log B) ^ n / Real.sqrt A +
    (Δ * A) ^ (20 * (n + 1 : ℝ) * (1 + C₀)) / B ^ (1 / 4 : ℝ))

theorem rectangleBound_nonneg {K₀ A B Δ : ℝ} (n : ℕ) {C₀ : ℝ} (hK₀ : 0 ≤ K₀) (hA : 0 ≤ A)
    (hB : 1 ≤ B) (hΔ : 0 ≤ Δ) : 0 ≤ rectangleBound K₀ A B Δ n C₀ := by
  unfold rectangleBound
  have hlog : 0 ≤ 1 + Real.log B := by linarith [Real.log_nonneg hB]
  refine mul_nonneg (mul_nonneg (mul_nonneg hK₀ hA) (by linarith)) (add_nonneg ?_ ?_)
  · exact div_nonneg (pow_nonneg hlog n) (Real.sqrt_nonneg A)
  · exact div_nonneg (Real.rpow_nonneg (mul_nonneg hΔ hA) _)
      (Real.rpow_nonneg (by linarith) _)

def columnPrime {D : Datum} (T : IntermediateField D.F D.L) [NumberField T]
    (e : PrimeIdeal D.F) : PrimeIdeal T :=
  ⟨(primeAbove D.L e).under (𝓞 T), inferInstance,
    Ideal.ne_bot_of_liesOver_of_ne_bot e.ne_bot _⟩

theorem eq_primeUnder_columnPrime {D : Datum} (T : IntermediateField D.F D.L) [NumberField T]
    (e : PrimeIdeal D.F) : e = primeUnder (F := D.F) (columnPrime T e) := by
  ext1
  change e.asIdeal = ((primeAbove D.L e).under (𝓞 T)).under (𝓞 D.F)
  rw [Ideal.under_under]
  exact Ideal.over_def _ _

variable {D : Datum} {d : LowDatum D} {m : ℕ}

theorem mem_candP_of_basePoint {fr : Shape D d m} {x' y : Points fr.prefixAxes}
    {P₀ P₁ : Fin (m - 2) → PrimeIdeal D.F} (hx : prefixPrimes fr x' = some P₀)
    (hy : prefixPrimes fr y = some P₁) (hc : IsControlConfiguration fr P₀ P₁)
    {a : fr.axisA.carrier} {e' : PrimeIdeal D.F} (h : basePoint fr x' y a = some e') :
    e' ∈ candP D m fr.H fr.recordA := by
  have := hc.finiteDimensional
  have : NumberField (controlField fr P₀ P₁) := NumberField.of_module_finite D.F _
  rcases he : padding D m fr.H fr.recordA a with _ | e
  · unfold basePoint at h
    simp [hx, hy, he] at h
  · rw [basePoint_eq hx hy he, configBase_eq hc] at h
    obtain ⟨-, -, a', ha'⟩ := basePrime_spec h
    exact mem_candP_of_padding ha'

set_option maxHeartbeats 1600000 in
open scoped Classical in
theorem derivative_majorant (hrect : Arith.GaloisRectangleP) (hbd : Arith.PrefixFieldBoundsP)
    (htame : Local.TameGeneratorP) (hζ : Main.ZetaSpec) (hbig : Arith.EnlargedSetSpec)
    (hlat : Main.LowLatticesSpec) (hcol : Main.LowColumnsSpec) (hunif : Main.UniformiserSpec)
    (hsec : ∀ (D : Datum) (d : LowDatum D), IsSectionData d (sectionData d))
    (hsep : Algebra.SeparatingElement) (d : LowDatum D) (m : ℕ) (hm : 3 ≤ m) :
    ∃ (n : ℕ) (Cd : ℝ) (J : ℕ) (K₀ : ℝ), 1 ≤ n ∧ 0 ≤ Cd ∧ 0 < K₀ ∧
    ∀ (fr : Shape D d m) (spec : fr.Specification) (w : ZMod D.p) (x y z : Points fr.prefixAxes)
      (A B Y : ℝ), 1 < Real.log (Real.log fr.H) → fr.IsFirstEligible spec.column →
      (∀ s, fr.γ s ≠ 0) → w ≠ 0 → apart fr.prefixAxes x y → apart fr.prefixAxes z y →
      apart fr.prefixAxes x z → 2 ≤ A → 2 ≤ B → 1 ≤ Y → Y ≤ A →
      (Ideal.absNorm (Ideal.span {(D.p : 𝓞 D.F)}) : ℝ) ^ 2 * ∏ q ∈ enlargedSet D, primeNorm q ≤
        A →
      (∀ i, ∀ q ∈ candP D m fr.H (fr.prefixRecords i), primeNorm q ≤ Y) →
      (∀ q ∈ candP D m fr.H fr.recordA, primeNorm q ≤ 2 * A) →
      (∀ q ∈ candP D m fr.H fr.recordB, primeNorm q ∈ Set.Icc B (2 * B)) →
      (Fintype.card fr.axisA.carrier : ℝ) ≤ (4 * Module.finrank ℚ D.F + 1) * A →
      (Fintype.card fr.axisB.carrier : ℝ) ≤ (4 * Module.finrank ℚ D.F + 1) * B →
      majorant (derivative fr.prefixAxes (fun x' a b => restrictedValue (endpointCutoff fr x' y a b)
          (endpointPhase fr spec w (endpointControl fr (endpointVector fr spec (posA m))
            fr.recordA) x' y a b)) x z)
        (rectangleBound K₀ A B (Real.exp (Cd * (1 + 3 * (m - 2 : ℕ) * Real.log Y))) n
            ((n * (1 + 2 * (3 * (m - 2) + 1 + 2 ^ (m - 2))) : ℕ) : ℝ) /
          ((Fintype.card fr.axisA.carrier : ℝ) * Fintype.card fr.axisB.carrier) +
          ((2 ^ (m - 2) * J : ℕ) : ℝ) / Fintype.card fr.axisA.carrier) := by
  obtain ⟨n₀, Cd₀, hcomp⟩ := compositum_bounds hbd d m
  obtain ⟨J, hJ⟩ := classBound_of hbd d m
  have hcpos : (0 : ℝ) < 4 * Module.finrank ℚ D.F + 1 := by positivity
  obtain ⟨K₀, hK₀, hR⟩ := rectangle_majorant hrect D.p D.odd D.inputs (max n₀ 1) _ hcpos
  refine ⟨max n₀ 1, max Cd₀ 0, J, K₀, le_max_right _ _, le_max_right _ _, hK₀, ?_⟩
  intro fr spec w x y z A B Y hb hfirst hγ hw hxy hzy hxz hA hB hY hYA hS hnP hnA hnB hα hβ
  have hn1 : 1 ≤ max n₀ 1 := le_max_right _ _
  have hk0 : 0 < m - 2 := by omega
  have hF : ∀ a b, derivative fr.prefixAxes (fun x' a b => restrictedValue (endpointCutoff fr x' y a
      b)
      (endpointPhase fr spec w (endpointControl fr (endpointVector fr spec (posA m))
        fr.recordA) x' y a b)) x z a b =
      if h : (∀ ε, RowCutoff fr (vertex fr.prefixAxes ε x z) y a) ∧
      (∀ ε, ColumnCutoff fr (vertex fr.prefixAxes ε x z) y b) ∧
      (padding D m fr.H fr.recordB b).isSome then
        toComplex (zmodCircle D.p (rowPhase fr spec w x z y a
          (selPhi D ((padding D m fr.H fr.recordB b).get h.2.2)))) else 0 :=
    fun a b => derivative_restrictedPhase fr spec w x z y a b
  have hF1 : ∀ a b, ‖derivative fr.prefixAxes (fun x' a b => restrictedValue (endpointCutoff fr x' y
      a b)
      (endpointPhase fr spec w (endpointControl fr (endpointVector fr spec (posA m))
        fr.recordA) x' y a b)) x z a b‖ ≤ 1 := by
    intro a b
    rw [hF]
    split_ifs
    · rw [norm_toComplex']
    · simp
  have hcardα : (0 : ℝ) < Fintype.card fr.axisA.carrier := by exact_mod_cast Fintype.card_pos
  have hcardβ : (0 : ℝ) < Fintype.card fr.axisB.carrier := by exact_mod_cast Fintype.card_pos
  have hΔ0 : 0 < Real.exp (max Cd₀ 0 * (1 + 3 * (m - 2 : ℕ) * Real.log Y)) := Real.exp_pos _
  have hbound0 : 0 ≤ rectangleBound K₀ A B (Real.exp (max Cd₀ 0 *
      (1 + 3 * (m - 2 : ℕ) * Real.log Y))) (max n₀ 1)
        (((max n₀ 1) * (1 + 2 * (3 * (m - 2) + 1 + 2 ^ (m - 2))) : ℕ) : ℝ) /
      ((Fintype.card fr.axisA.carrier : ℝ) * Fintype.card fr.axisB.carrier) +
      ((2 ^ (m - 2) * J : ℕ) : ℝ) / Fintype.card fr.axisA.carrier :=
    add_nonneg (div_nonneg (rectangleBound_nonneg _ hK₀.le (by linarith) (by linarith) hΔ0.le)
      (mul_pos hcardα hcardβ).le) (div_nonneg (Nat.cast_nonneg _) hcardα.le)
  by_cases hex : ∃ a₀ b₀, IsRow fr x z y a₀ ∧
      (∀ ε, ColumnCutoff fr (vertex fr.prefixAxes ε x z) y b₀) ∧
      (padding D m fr.H fr.recordB b₀).isSome
  swap
  · refine majorant_mono (majorant_of_rows (∅ : Finset fr.axisA.carrier)
      (fun a b _ => ?_) hF1) ?_
    · rw [hF, dite_eq_right_iff]
      exact fun h => absurd ⟨a, b, h⟩ hex
    · rw [card_empty, Nat.cast_zero, zero_div]
      exact hbound0
  obtain ⟨a₀, b₀, ha₀, hb₀, hb₀s⟩ := hex
  have hV := isVertexFamily_of_row ha₀
  obtain ⟨Px, Py, hPx, hPy, -⟩ := hV fun _ => false
  rw [vertex_false] at hPx
  obtain ⟨Pz, -, hPz, -, -⟩ := hV fun _ => true
  rw [vertex_true] at hPz
  obtain ⟨hcP, hcPAB, hcAB⟩ := cells_distinct hfirst hb
  have hne_cell : ∀ {e e' : GridRecord D m}, e.1 ≠ e'.1 → ∀ q q', q ∈ candP D m fr.H e →
      q' ∈ candP D m fr.H e' → q ≠ q' := fun hee q q' hq hq' h =>
    hee (cell_eq_of_candP hq (h ▸ hq'))
  have hdist : ∀ i j, Px i ≠ Py j ∧ Px i ≠ Pz j ∧ (i ≠ j → Px i ≠ Px j) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      exact ⟨prime_ne_of_apart hxy hPx hPy i, prime_ne_of_apart hxz hPx hPz i,
        fun h => absurd rfl h⟩
    · exact ⟨hne_cell (hcP i j hij) _ _ (prefixPrimes_mem hPx i) (prefixPrimes_mem hPy j),
        hne_cell (hcP i j hij) _ _ (prefixPrimes_mem hPx i) (prefixPrimes_mem hPz j),
        fun _ => hne_cell (hcP i j hij) _ _ (prefixPrimes_mem hPx i) (prefixPrimes_mem hPx j)⟩
  have hnorm1 : ∀ {e : GridRecord D m} {q : PrimeIdeal D.F}, q ∈ candP D m fr.H e →
      Ideal.absNorm q.asIdeal ≡ 1 [MOD D.p] := fun hq => hq.2.1
  have hnorm : ∀ i, Ideal.absNorm (Px i).asIdeal ≡ 1 [MOD D.p] ∧
      Ideal.absNorm (Pz i).asIdeal ≡ 1 [MOD D.p] ∧ Ideal.absNorm (Py i).asIdeal ≡ 1 [MOD D.p] :=
    fun i => ⟨hnorm1 (prefixPrimes_mem hPx i), hnorm1 (prefixPrimes_mem hPz i),
      hnorm1 (prefixPrimes_mem hPy i)⟩
  have hptsY : ∀ q ∈ pointPrimes fr x ∪ pointPrimes fr z ∪ pointPrimes fr y,
      primeNorm q ≤ Y ∧ ∃ i, q ∈ candP D m fr.H (fr.prefixRecords i) := by
    intro q hq
    rcases mem_union.mp hq with hq | hq
    · rcases mem_union.mp hq with hq | hq
      · obtain ⟨i, rfl⟩ := (mem_pointPrimes_iff hPx).mp hq
        exact ⟨hnP i _ (prefixPrimes_mem hPx i), i, prefixPrimes_mem hPx i⟩
      · obtain ⟨i, rfl⟩ := (mem_pointPrimes_iff hPz).mp hq
        exact ⟨hnP i _ (prefixPrimes_mem hPz i), i, prefixPrimes_mem hPz i⟩
    · obtain ⟨i, rfl⟩ := (mem_pointPrimes_iff hPy).mp hq
      exact ⟨hnP i _ (prefixPrimes_mem hPy i), i, prefixPrimes_mem hPy i⟩
  have hAout : ∀ q ∈ candP D m fr.H fr.recordA,
      q ∉ pointPrimes fr x ∪ pointPrimes fr z ∪ pointPrimes fr y := by
    intro q hq h
    obtain ⟨-, i, hi⟩ := hptsY q h
    exact hne_cell (hcPAB i).1 _ _ hi hq rfl
  have hBout : ∀ q ∈ candP D m fr.H fr.recordB,
      q ∉ pointPrimes fr x ∪ pointPrimes fr z ∪ pointPrimes fr y := by
    intro q hq h
    obtain ⟨-, i, hi⟩ := hptsY q h
    exact hne_cell (hcPAB i).2 _ _ hi hq rfl
  have hfd : FiniteDimensional D.F (prefixCompositum fr x z y) :=
    finiteDimensional_prefixCompositum hV
  have hnf : NumberField (prefixCompositum fr x z y) := NumberField.of_module_finite D.F _
  have hac : IsAlgClosure (prefixCompositum fr x z y) D.L := isAlgClosure_intermediate _
  obtain ⟨hnT₀, hdisc⟩ := hcomp fr x z y hV
  have hnT : Module.finrank ℚ (prefixCompositum fr x z y) ≤ max n₀ 1 := hnT₀.trans (le_max_left _ _)
  have hnF : Module.finrank D.F (prefixCompositum fr x z y) ≤ max n₀ 1 := by
    refine le_trans ?_ hnT
    rw [← Module.finrank_mul_finrank ℚ D.F (prefixCompositum fr x z y)]
    exact Nat.le_mul_of_pos_left _ Module.finrank_pos
  have hdiscΔ : absoluteDiscriminant (prefixCompositum fr x z y) ≤
      Real.exp (max Cd₀ 0 * (1 + 3 * (m - 2 : ℕ) * Real.log Y)) := by
    have hlogY : 0 ≤ Real.log Y := Real.log_nonneg hY
    have hsum : ∑ q ∈ pointPrimes fr x ∪ pointPrimes fr z ∪ pointPrimes fr y,
        Real.log (primeNorm q) ≤ 3 * (m - 2 : ℕ) * Real.log Y := by
      calc _ ≤ ∑ _q ∈ pointPrimes fr x ∪ pointPrimes fr z ∪ pointPrimes fr y, Real.log Y :=
            sum_le_sum fun q hq => Real.log_le_log (lt_of_lt_of_le one_pos (one_le_primeNorm q))
              (hptsY q hq).1
        _ = (pointPrimes fr x ∪ pointPrimes fr z ∪ pointPrimes fr y).card * Real.log Y := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ 3 * (m - 2 : ℕ) * Real.log Y := by
            refine mul_le_mul_of_nonneg_right ?_ hlogY
            exact_mod_cast card_prefixPoints_le fr x z y
    have hsum0 : 0 ≤ 1 + ∑ q ∈ pointPrimes fr x ∪ pointPrimes fr z ∪ pointPrimes fr y,
        Real.log (primeNorm q) := by
      have : 0 ≤ ∑ q ∈ pointPrimes fr x ∪ pointPrimes fr z ∪ pointPrimes fr y,
          Real.log (primeNorm q) := sum_nonneg fun q _ => Real.log_nonneg (one_le_primeNorm q)
      linarith
    have hl : Real.log (absoluteDiscriminant (prefixCompositum fr x z y)) ≤
        max Cd₀ 0 * (1 + 3 * (m - 2 : ℕ) * Real.log Y) := by
      refine hdisc.trans ?_
      calc _ ≤ max Cd₀ 0 * (1 + ∑ q ∈ pointPrimes fr x ∪ pointPrimes fr z ∪ pointPrimes fr y,
            Real.log (primeNorm q)) := mul_le_mul_of_nonneg_right (le_max_left _ _) hsum0
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (le_max_right _ _)
    have hpos : 0 < absoluteDiscriminant (prefixCompositum fr x z y) := by
      unfold absoluteDiscriminant
      exact abs_pos.mpr (by exact_mod_cast NumberField.discr_ne_zero _)
    calc _ = Real.exp (Real.log (absoluteDiscriminant (prefixCompositum fr x z y))) :=
          (Real.exp_log hpos).symm
      _ ≤ _ := Real.exp_le_exp.mpr hl
  obtain ⟨ζ, hζT⟩ := exists_root_prefixCompositum hV
  set R := univ.filter (fun a => IsRow fr x z y a) with hRdef
  set C := univ.filter (fun b => (∀ ε, ColumnCutoff fr (vertex fr.prefixAxes ε x z) y b) ∧
    (padding D m fr.H fr.recordB b).isSome) with hCdef
  set bases : Finset (PrimeIdeal D.F) := univ.biUnion fun ε : Fin fr.prefixAxes.length → Bool =>
    univ.biUnion fun a'' : fr.axisA.carrier =>
      (basePoint fr (vertex fr.prefixAxes ε x z) y a'').toFinset with hBasesDef
  have hBases : bases.card ≤ 2 ^ (m - 2) * J := by
    refine card_biUnion_le.trans ?_
    calc _ ≤ ∑ _ε : Fin fr.prefixAxes.length → Bool, J := sum_le_sum fun ε _ => by
          obtain ⟨P₀, P₁, hx, hy, hc⟩ := hV ε
          exact card_bases_le (hJ fr) hx hy hc
      _ = 2 ^ (m - 2) * J := by
          rw [sum_const, card_univ, smul_eq_mul, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, length_prefixAxes]
  set eA : fr.axisA.carrier → PrimeIdeal D.F :=
    fun a => (padding D m fr.H fr.recordA a).getD (Px ⟨0, hk0⟩) with heAdef
  set eB : fr.axisB.carrier → PrimeIdeal D.F :=
    fun b => (padding D m fr.H fr.recordB b).getD (Px ⟨0, hk0⟩) with heBdef
  have hrow : ∀ a ∈ R, padding D m fr.H fr.recordA a = some (eA a) := by
    intro a ha
    obtain ⟨P₀, P₁, e, -, -, hae, -, -⟩ := (mem_filter.mp ha).2 fun _ => false
    show padding D m fr.H fr.recordA a = some ((padding D m fr.H fr.recordA a).getD (Px ⟨0, hk0⟩))
    rw [hae]
    rfl
  have hcolE : ∀ b ∈ C, padding D m fr.H fr.recordB b = some (eB b) := by
    intro b hb
    obtain ⟨-, hs⟩ := (mem_filter.mp hb).2
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hs
    show padding D m fr.H fr.recordB b = some ((padding D m fr.H fr.recordB b).getD (Px ⟨0, hk0⟩))
    rw [he]
    rfl
  set R' := R.filter fun a => eA a ∉ bases with hR'def
  set Ra := R.filter fun a => eA a ∈ bases with hRadef
  have hR'R : ∀ a ∈ R', a ∈ R := fun a ha => (mem_filter.mp ha).1
  have hrowR : ∀ a ∈ R', IsRow fr x z y a := fun a ha => (mem_filter.mp (hR'R a ha)).2
  have hRa : (Ra.card : ℝ) ≤ ((2 ^ (m - 2) * J : ℕ) : ℝ) := by
    have h : Ra.card ≤ bases.card := by
      refine card_le_card_of_injOn eA ?_ ?_
      · intro a ha
        exact (mem_filter.mp (Finset.mem_coe.mp ha)).2
      · intro a ha a' ha' h
        exact padding_injective (hrow a (mem_filter.mp (Finset.mem_coe.mp ha)).1)
          ((hrow a' (mem_filter.mp (Finset.mem_coe.mp ha')).1).trans (congrArg some h.symm))
    exact_mod_cast h.trans hBases
  have hnot : ∀ a ∈ R', ∀ ε a'',
      basePoint fr (vertex fr.prefixAxes ε x z) y a'' ≠ some (eA a) := by
    intro a ha ε a'' h
    refine (mem_filter.mp ha).2 (mem_biUnion.mpr ⟨ε, mem_univ _, mem_biUnion.mpr
      ⟨a'', mem_univ _, ?_⟩⟩)
    rw [h]
    simp
  have hpB : ∀ b ∈ C, (D.p : 𝓞 D.F) ∉ (eB b).asIdeal := fun b hb h =>
    (not_mem_of_candP (mem_candP_of_padding (hcolE b hb))) ((hbig D).2.1 _ h)
  have hφT : ∀ b ∈ C, selPhi D (eB b) ∈ (prefixCompositum fr x z y).fixingSubgroup := by
    intro b hb
    refine mem_fixingSubgroup_iSup _ fun ε => ?_
    obtain ⟨P₀, P₁, e, hx, hy, hbe, hc, he⟩ := (mem_filter.mp hb).2.1 ε
    rw [Option.some_injective _ (hbe.symm.trans (hcolE b hb))] at he
    rw [vertexField_eq hx hy]
    exact he.2.2 _ (htame D (eB b) (hpB b hb)).2.1
  have hC₀ : (1 : ℝ) ≤ (((max n₀ 1) * (1 + 2 * (3 * (m - 2) + 1 + 2 ^ (m - 2))) : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have h1 : ∀ a ∈ R', IsLocallyConstant (rowCharacter hlat fr spec w x z y a) :=
    fun a ha => isLocallyConstant_rowCharacter hlat spec w (hrowR a ha)
  have h2 : ∀ a ∈ R', ∀ v : PrimeIdeal (prefixCompositum fr x z y),
      (D.p : 𝓞 (prefixCompositum fr x z y)) ∈ v.asIdeal →
      v ∈ primesOver (prefixCompositum fr x z y) (enlargedSet D ∪ rowPrimes fr x z y a) :=
    fun a _ v hv => mem_primesOver.mpr ⟨primeUnder v,
      mem_union_left _ ((hbig D).2.1 _ (natCast_mem_primeUnder hv)), liesOver_primeUnder v⟩
  have h3 : ∀ a ∈ R', ∀ v : PrimeIdeal (prefixCompositum fr x z y),
      v ∉ primesOver (prefixCompositum fr x z y) (enlargedSet D ∪ rowPrimes fr x z y a) →
      ∀ Q : Ideal (𝓞 D.L), Q.IsPrime → Q.LiesOver v.asIdeal →
      ∀ g ∈ Q.inertia Gal(D.L/prefixCompositum fr x z y),
        rowCharacter hlat fr spec w x z y a g = 1 := by
    intro a ha v hv Q hQ hl g hg
    obtain ⟨g', rfl⟩ := (prefixCompositum fr x z y).fixingSubgroupEquiv.surjective g
    have hU := primeUnder_not_mem (F := D.F) hv
    rw [mem_union, not_or] at hU
    have hlv := liesOver_primeUnder (F := D.F) v
    have hl' : Q.LiesOver (primeUnder (F := D.F) v).asIdeal :=
      Ideal.LiesOver.trans Q v.asIdeal _
    have hpq : (D.p : 𝓞 D.F) ∉ (primeUnder (F := D.F) v).asIdeal :=
      fun h => hU.1 ((hbig D).2.1 _ h)
    have hgI := restriction_mem_inertia (prefixCompositum fr x z y) Q hg
    rw [MulEquiv.symm_apply_apply] at hgI
    have e := rowCharacter_apply hlat spec w (hrowR a ha) g'.1 g'.2
    simp only [Subtype.coe_eta] at e
    rw [e, rowPhase_eq_zero hlat spec w (hrowR a ha) hU.1 hpq hU.2 Q hgI g'.2, ofAdd_zero]
  have h4 : ∀ a ∈ R', (Ideal.absNorm (Arith.rayModulusP D.p (primesOver (prefixCompositum fr x z y)
      (enlargedSet D ∪ rowPrimes fr x z y a))) : ℝ) ≤
      A ^ ((((max n₀ 1) * (1 + 2 * (3 * (m - 2) + 1 + 2 ^ (m - 2))) : ℕ) : ℝ)) := by
    intro a ha
    refine rowModulus_le D.p (enlargedSet D) (rowPrimes fr x z y a) _
      (fun P hP => mem_primesOver.mp hP) hA hS (fun q hq => ?_) (card_rowPrimes_le a) hnF
    unfold rowPrimes at hq
    rcases mem_union.mp hq with hq | hq
    · rcases mem_union.mp hq with hq | hq
      · linarith [(hptsY q hq).1]
      · rw [hrow a (hR'R a ha)] at hq
        have hqe : q = eA a := by simpa using hq
        rw [hqe]
        exact hnA _ (mem_candP_of_padding (hrow a (hR'R a ha)))
    · obtain ⟨ε, -, hε⟩ := mem_biUnion.mp hq
      obtain ⟨P₀, P₁, hx, hy, hc⟩ := hV ε
      exact hnA _ (mem_candP_of_basePoint hx hy hc (Option.mem_toFinset.mp hε))
  have h5 : ∀ a ∈ R', ∀ a' ∈ R', a ≠ a' →
      rowCharacter hlat fr spec w x z y a ≠ rowCharacter hlat fr spec w x z y a' := by
    intro a ha a' ha' hne
    have hae := hrow a (hR'R a ha)
    have hae' := hrow a' (hR'R a' ha')
    refine rowCharacter_ne hsep htame hζ hbig hlat hcol hunif hsec hm spec hw hγ hfirst hPx hPz
      hPy hdist hnorm (hrowR a ha) (hrowR a' ha') hae hae' (fun h => hne ?_) (hnot a ha)
      (hAout _ (mem_candP_of_padding hae))
    exact padding_injective hae (hae'.trans (congrArg some h.symm))
  have h6 : Set.InjOn (fun b => columnPrime (prefixCompositum fr x z y) (eB b)) ↑C := by
    intro b hb b' hb' h
    have hB : eB b = eB b' :=
      (eq_primeUnder_columnPrime (prefixCompositum fr x z y) (eB b)).trans
        ((congrArg primeUnder h).trans
          (eq_primeUnder_columnPrime (prefixCompositum fr x z y) (eB b')).symm)
    exact padding_injective (hcolE b (Finset.mem_coe.mp hb))
      ((hcolE b' (Finset.mem_coe.mp hb')).trans (congrArg some hB.symm))
  have h7 : ∀ b ∈ C, (primeAbove D.L (eB b)).IsPrime ∧
      (primeAbove D.L (eB b)).LiesOver (columnPrime (prefixCompositum fr x z y) (eB b)).asIdeal ∧
      IsFrobenius D.L (columnPrime (prefixCompositum fr x z y) (eB b)) (primeAbove D.L (eB b))
        (if h : b ∈ C then (prefixCompositum fr x z y).fixingSubgroupEquiv
          ⟨selPhi D (eB b), hφT b h⟩ else 1) := by
    intro b hb
    rw [dite_eq_left hb]
    have hfr := frobenius_under (prefixCompositum fr x z y) (eB b) (primeAbove D.L (eB b))
      (selPhi D (eB b)) (htame D (eB b) (hpB b hb)).2.2.1 (hφT b hb)
    exact ⟨inferInstance, hfr.2.1, hfr.2.2⟩
  have h8 : ∀ b ∈ C, ∀ a ∈ R', columnPrime (prefixCompositum fr x z y) (eB b) ∉
      primesOver (prefixCompositum fr x z y) (enlargedSet D ∪ rowPrimes fr x z y a) := by
    intro b hb a ha hmem
    obtain ⟨q₀, hq₀, hl⟩ := mem_primesOver.mp hmem
    have hq : q₀ = eB b :=
      (eq_primeUnder hl).trans (eq_primeUnder_columnPrime (prefixCompositum fr x z y) (eB b)).symm
    subst hq
    have hcB := mem_candP_of_padding (hcolE b hb)
    rcases mem_union.mp hq₀ with hS' | hRp
    · exact not_mem_of_candP hcB hS'
    · unfold rowPrimes at hRp
      rcases mem_union.mp hRp with hRp | hRp
      · rcases mem_union.mp hRp with hRp | hRp
        · exact hBout _ hcB hRp
        · rw [hrow a (hR'R a ha)] at hRp
          have hqe : eB b = eA a := by simpa using hRp
          exact hne_cell hcAB.symm _ _ hcB (mem_candP_of_padding (hrow a (hR'R a ha))) hqe
      · obtain ⟨ε, -, hε⟩ := mem_biUnion.mp hRp
        obtain ⟨P₀, P₁, hx, hy, hc⟩ := hV ε
        exact hne_cell hcAB.symm _ _ hcB
          (mem_candP_of_basePoint hx hy hc (Option.mem_toFinset.mp hε)) rfl
  have h9 : ∀ b ∈ C, primeNorm (columnPrime (prefixCompositum fr x z y) (eB b)) ∈
      Set.Icc B (2 * B) := by
    intro b hb
    have hfr := frobenius_under (prefixCompositum fr x z y) (eB b) (primeAbove D.L (eB b))
      (selPhi D (eB b)) (htame D (eB b) (hpB b hb)).2.2.1 (hφT b hb)
    rw [show primeNorm (columnPrime (prefixCompositum fr x z y) (eB b)) = primeNorm (eB b)
      from hfr.1]
    exact hnB _ (mem_candP_of_padding (hcolE b hb))
  have key := hR (prefixCompositum fr x z y) D.L hnT ⟨ζ, hζT⟩ A B _ hA hB hC₀ R' C
    (fun a => rowCharacter hlat fr spec w x z y a)
    (fun a => primesOver (prefixCompositum fr x z y) (enlargedSet D ∪ rowPrimes fr x z y a))
    (fun b => columnPrime (prefixCompositum fr x z y) (eB b)) (fun b => primeAbove D.L (eB b))
    (fun b => if h : b ∈ C then (prefixCompositum fr x z y).fixingSubgroupEquiv
      ⟨selPhi D (eB b), hφT b h⟩ else 1) h1 h2 h3 h4 h5 h6 h7 h8 h9
    ((Nat.cast_le.mpr (card_le_univ R')).trans hα) ((Nat.cast_le.mpr (card_le_univ C)).trans hβ)
  have hexp : (0 : ℝ) ≤ 20 * ((max n₀ 1 : ℕ) + 1 : ℝ) *
      (1 + (((max n₀ 1) * (1 + 2 * (3 * (m - 2) + 1 + 2 ^ (m - 2))) : ℕ) : ℝ)) := by positivity
  have hle : K₀ * A * B * ((1 + Real.log B) ^ (max n₀ 1) / Real.sqrt A +
      (absoluteDiscriminant (prefixCompositum fr x z y) * A) ^
        (20 * ((max n₀ 1 : ℕ) + 1 : ℝ) *
          (1 + (((max n₀ 1) * (1 + 2 * (3 * (m - 2) + 1 + 2 ^ (m - 2))) : ℕ) : ℝ))) /
        B ^ (1 / 4 : ℝ)) / ((Fintype.card fr.axisA.carrier : ℝ) * Fintype.card fr.axisB.carrier) ≤
      rectangleBound K₀ A B (Real.exp (max Cd₀ 0 * (1 + 3 * (m - 2 : ℕ) * Real.log Y)))
        (max n₀ 1) (((max n₀ 1) * (1 + 2 * (3 * (m - 2) + 1 + 2 ^ (m - 2))) : ℕ) : ℝ) /
      ((Fintype.card fr.axisA.carrier : ℝ) * Fintype.card fr.axisB.carrier) := by
    refine div_le_div_of_nonneg_right ?_ (mul_pos hcardα hcardβ).le
    unfold rectangleBound
    refine mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (mul_nonneg hK₀.le (by linarith)) (by linarith))
    refine add_le_add le_rfl ?_
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith) _)
    refine Real.rpow_le_rpow (mul_nonneg (abs_nonneg _) (by linarith)) ?_ hexp
    exact mul_le_mul_of_nonneg_right hdiscΔ (by linarith)
  have hkey' := majorant_mono key hle
  have hF₁ : ∀ a b, (if a ∈ R' ∧ b ∈ C then Arith.charValue D.p
      (rowCharacter hlat fr spec w x z y a (if h : b ∈ C then
        (prefixCompositum fr x z y).fixingSubgroupEquiv ⟨selPhi D (eB b), hφT b h⟩ else 1))
      else 0) = if a ∈ Ra then 0 else derivative fr.prefixAxes (fun x' a b => restrictedValue
        (endpointCutoff fr x' y a b) (endpointPhase fr spec w (endpointControl fr
          (endpointVector fr spec (posA m)) fr.recordA) x' y a b)) x z a b := by
    intro a b
    by_cases hRa' : a ∈ Ra
    · have hnR' : a ∉ R' := fun h => (mem_filter.mp h).2 (mem_filter.mp hRa').2
      rw [ite_eq_left hRa', ite_eq_right fun h => hnR' h.1]
    · rw [ite_eq_right hRa']
      by_cases hab : a ∈ R ∧ b ∈ C
      · have hR'a : a ∈ R' := mem_filter.mpr ⟨hab.1, fun h => hRa' (mem_filter.mpr ⟨hab.1, h⟩)⟩
        have hcond : (∀ ε, RowCutoff fr (vertex fr.prefixAxes ε x z) y a) ∧
            (∀ ε, ColumnCutoff fr (vertex fr.prefixAxes ε x z) y b) ∧
            (padding D m fr.H fr.recordB b).isSome :=
          ⟨(mem_filter.mp hab.1).2, (mem_filter.mp hab.2).2.1, (mem_filter.mp hab.2).2.2⟩
        have hget : (padding D m fr.H fr.recordB b).get hcond.2.2 = eB b :=
          Option.some_injective _ ((Option.some_get _).trans (hcolE b hab.2))
        rw [ite_eq_left ⟨hR'a, hab.2⟩, dite_eq_left hab.2, hF, dite_eq_left hcond, hget,
          rowCharacter_apply hlat spec w (hrowR a hR'a), charValue_ofAdd]
      · have hR'C : ¬ (a ∈ R' ∧ b ∈ C) := fun h => hab ⟨hR'R a h.1, h.2⟩
        rw [ite_eq_right hR'C, hF, dite_eq_right fun h =>
          hab ⟨mem_filter.mpr ⟨mem_univ _, h.1⟩, mem_filter.mpr ⟨mem_univ _, h.2⟩⟩]
  have hbase : majorant (fun a b => if a ∈ Ra then derivative fr.prefixAxes (fun x' a b =>
      restrictedValue (endpointCutoff fr x' y a b) (endpointPhase fr spec w (endpointControl fr
        (endpointVector fr spec (posA m)) fr.recordA) x' y a b)) x z a b else 0)
      (((2 ^ (m - 2) * J : ℕ) : ℝ) / Fintype.card fr.axisA.carrier) := by
    refine majorant_mono (majorant_of_rows Ra (fun a b ha => ite_eq_right ha) fun a b => ?_)
      (div_le_div_of_nonneg_right hRa hcardα.le)
    split_ifs
    · exact hF1 a b
    · simp
  refine majorant_congr (majorant_add (majorant_congr hkey' hF₁) hbase) fun a b => ?_
  split_ifs <;> simp

end B0199.Moment.Means
