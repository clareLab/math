module

public import B0155.Labelled.Exclusion
public import B0155.Labelled.Semigroup
public import B0155.Chain.WalkComparison
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace B0155

open Matrix Finset

noncomputable section

def RandomTranspositionTraceBound : Prop :=
  ∀ (k : ℕ) (u : ℝ), 0 ≤ u →
    Matrix.trace (transitionMatrix (generator (transpositionRates k)) u) ≤
      Real.exp (k ^ 2 * Real.exp (-(u * k / 2)))

variable {n k : ℕ}

theorem exclusionRates_symm (w : Matrix (Fin n) (Fin n) ℝ)
    (A B : {A : Finset (Fin n) // A.card = k}) :
    exclusionRates k w A B = exclusionRates k w B A := by
  unfold exclusionRates
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hss : ∀ C : Finset (Fin n),
      (C.map (Equiv.swap a b).toEmbedding).map (Equiv.swap a b).toEmbedding = C := by
    intro C
    rw [Finset.map_map]
    convert Finset.map_refl
    ext i
    simp
  have h : B.1 = A.1.map (Equiv.swap a b).toEmbedding ↔
      A.1 = B.1.map (Equiv.swap a b).toEmbedding := by
    constructor
    · intro h
      rw [h, hss]
    · intro h
      rw [h, hss]
  exact if_congr (and_congr_right' (and_congr h ne_comm)) rfl rfl

theorem isReversibleRates_exclusionRates {w : Matrix (Fin n) (Fin n) ℝ}
    (hw : ∀ i j, 0 ≤ w i j) : IsReversibleRates (exclusionRates k w) := by
  refine ⟨exclusionRates_symm w, fun A B => ?_⟩
  unfold exclusionRates
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
  split_ifs
  · exact hw a b
  · exact le_rfl

theorem exp_sub_one_le_sq {k ε : ℝ} (hk : 1 ≤ k) (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) :
    Real.exp (k ^ 2 * Real.exp (-(5 / 2 * Real.log (k / ε)))) - 1 ≤ ε ^ 2 := by
  have hk0 : 0 < k := by linarith
  have hkε : 4 ≤ k / ε := by
    rw [le_div_iff₀ hε]
    linarith
  set y := Real.log (k / ε)
  have hey : Real.exp y = k / ε := Real.exp_log (by positivity)
  have h1 : Real.exp (-(5 / 2 * y)) = Real.exp (-y) ^ 2 * Real.exp (-(y / 2)) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  have h2 : Real.exp (-y) = ε / k := by
    rw [Real.exp_neg, hey, inv_div]
  have h3 : Real.exp (-(y / 2)) ≤ 1 / 2 := by
    have e : Real.exp (y / 2) ^ 2 = k / ε := by
      rw [sq, ← Real.exp_add, add_halves, hey]
    have hpos := Real.exp_pos (y / 2)
    have h4 : 2 ≤ Real.exp (y / 2) := by nlinarith
    rw [Real.exp_neg]
    rw [inv_le_comm₀ hpos (by norm_num)]
    linarith
  have h5 : 0 < Real.exp (-(y / 2)) := Real.exp_pos _
  set X := k ^ 2 * Real.exp (-(5 / 2 * y))
  have hX : X = ε ^ 2 * Real.exp (-(y / 2)) := by
    simp only [X]
    rw [h1, h2]
    field_simp
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hX1 : X ≤ ε ^ 2 / 2 := by
    rw [hX]
    nlinarith [sq_nonneg ε]
  have hε2 : ε ^ 2 ≤ 1 / 16 := by nlinarith
  have habs := Real.abs_exp_sub_one_le (x := X) (by rw [abs_of_nonneg hX0]; linarith)
  rw [abs_of_nonneg hX0] at habs
  have := (le_abs_self _).trans habs
  linarith

theorem sum_mul_transitionMatrix_interchange_le (hT : RandomTranspositionTraceBound)
    {w : Matrix (Fin n) (Fin n) ℝ} (hn : 2 ≤ n) (hw : IsEdgeRates w)
    (hc : IsConnectedEdgeRates w) (hk : 1 ≤ k) (hkn : k ≤ n) {t : ℝ} (ht : 0 ≤ t)
    {f : (Fin k ↪ Fin n) → ℝ} (hf : ∀ x, 0 ≤ f x)
    (horbit : ∀ x, ∑ π : Equiv.Perm (Fin k), f (π.toEmbedding.trans x) = k.factorial) :
    ∑ x, f x * (transitionMatrix (generator (interchangeRates k w)) (2 * t) *ᵥ f) x ≤
      Real.exp (k ^ 2 * Real.exp (-(2 * t * (spectralGap w / (146 ^ 2 * k)) * k / 2))) *
        ∑ x, f x := by
  have hγ := (spectralGap_pos hw hn hc).le
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  set a := spectralGap w / (146 ^ 2 * k)
  have ha : 0 ≤ a := by positivity
  have hL : (generator (interchangeRates k w)).IsSymm :=
    generator_isSymm (isReversibleRates_interchangeRates hw.2.2).1
  have hR : (generator (labelRates n k)).IsSymm :=
    generator_isSymm isReversibleRates_labelRates.1
  have h1 := sum_mul_transitionMatrix_le_of_commute hL hR
    (generator_interchange_labelRates_commute w) (a := a)
    (fun g => labelRates_le_interchangeRates hn hw hc hk hkn g) ht f
  have h2 := sum_mul_transitionMatrix_labelRates_le (2 * t * a) hf
  simp only [horbit] at h2
  have h3 : ∑ x, f x * (transitionMatrix (generator (transpositionRates k)) (2 * t * a) 1 1 *
      (k.factorial : ℝ)) = Matrix.trace (transitionMatrix (generator (transpositionRates k))
        (2 * t * a)) * ∑ x, f x := by
    rw [trace_transitionMatrix_transpositionRates, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  have h4 := hT k (2 * t * a) (by positivity)
  have hsum : 0 ≤ ∑ x, f x := Finset.sum_nonneg fun x _ => hf x
  calc _ ≤ _ := h1
    _ ≤ _ := h2
    _ = _ := h3
    _ ≤ _ := mul_le_mul_of_nonneg_right h4 hsum

theorem worstCaseDistance_interchange_le_of_exclusion (hT : RandomTranspositionTraceBound)
    {w : Matrix (Fin n) (Fin n) ℝ} (hn : 2 ≤ n) (hw : IsEdgeRates w)
    (hc : IsConnectedEdgeRates w) (hk : 1 ≤ k) (hkn : k ≤ n) {ε : ℝ} (hε : 0 < ε)
    (hε4 : ε ≤ 1 / 4) {T₁ : ℝ} (hT₁ : 0 ≤ T₁)
    (hEX : worstCaseDistance (generator (exclusionRates k w)) T₁ ≤ ε / 2) :
    worstCaseDistance (generator (interchangeRates k w))
      (T₁ + 53290 / spectralGap w * Real.log (k / ε)) ≤ ε := by
  have hγ := spectralGap_pos hw hn hc
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hlog : 0 ≤ Real.log (k / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  set s := 53290 / spectralGap w * Real.log (k / ε)
  have hs : 0 ≤ s := by positivity
  set L := generator (interchangeRates k w)
  have hrevL : IsReversibleRates (interchangeRates k w) := isReversibleRates_interchangeRates hw.2.2
  have hrevE : IsReversibleRates (exclusionRates k w) := isReversibleRates_exclusionRates hw.2.2
  set N : ℝ := (Fintype.card (Fin k ↪ Fin n) : ℝ)
  set M : ℝ := (Fintype.card {A : Finset (Fin n) // A.card = k} : ℝ)
  have hNM : N = k.factorial * M := by
    simp only [N, M]
    exact_mod_cast card_embedding_eq_mul n k
  have hM : 0 < M := by
    simp only [M]
    exact_mod_cast Fintype.card_pos_iff.2 ⟨occupiedSet (Fin.castLEEmb hkn)⟩
  have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hN : 0 < N := by rw [hNM]; positivity
  have hN0 : N ≠ 0 := hN.ne'
  refine worstCaseDistance_le hε.le fun x₀ => ?_
  set μ := transitionMatrix L T₁ x₀
  set ν := transitionMatrix (generator (exclusionRates k w)) T₁ (occupiedSet x₀)
  have hμ0 : ∀ z, 0 ≤ μ z := fun z =>
    transitionMatrix_nonneg (fun a b _ => hrevL.2 a b) hT₁ x₀ z
  have hν : ∀ A, ∑ z ∈ univ.filter (fun z => occupiedSet z = A), μ z = ν A := fun A =>
    sum_filter_transitionMatrix (generator_interchange_comp_occupiedSet w) T₁ x₀ A
  set U : ℝ := 1 / M
  set μ' : (Fin k ↪ Fin n) → ℝ := fun z =>
    if ν (occupiedSet z) = 0 then U / k.factorial else U * μ z / ν (occupiedSet z)
  set f : (Fin k ↪ Fin n) → ℝ := fun z => N * μ' z
  have hν0 : ∀ A, 0 ≤ ν A := fun A => by
    rw [← hν A]
    exact Finset.sum_nonneg fun z _ => hμ0 z
  have hμ'0 : ∀ z, 0 ≤ μ' z := fun z => by
    simp only [μ']
    split_ifs
    · positivity
    · exact div_nonneg (mul_nonneg (by positivity) (hμ0 z)) (hν0 _)
  have hfib : ∀ A, ∑ z ∈ univ.filter (fun z => occupiedSet z = A), μ' z = U := by
    intro A
    have hc' := card_occupiedSet_fibre (n := n) A
    rw [Finset.sum_congr rfl fun z hz => by
      rw [show μ' z = if ν A = 0 then U / k.factorial else U * μ z / ν A by
        simp only [μ', (Finset.mem_filter.1 hz).2]]]
    by_cases hA : ν A = 0
    · simp only [hA, ite_true, Finset.sum_const, hc', nsmul_eq_mul]
      field_simp
    · simp only [hA, ite_false]
      rw [← Finset.sum_div, ← Finset.mul_sum, hν A]
      field_simp
  have hsumμ' : ∑ z, μ' z = 1 := by
    rw [← Finset.sum_fiberwise univ occupiedSet μ']
    simp only [hfib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact (mul_one_div _ _).trans (div_self hM.ne')
  have hf0 : ∀ z, 0 ≤ f z := fun z => mul_nonneg hN.le (hμ'0 z)
  have hfsum : ∑ z, f z = Fintype.card (Fin k ↪ Fin n) := by
    simp only [f]
    rw [← Finset.mul_sum, hsumμ', mul_one]
  have horbit : ∀ x, ∑ π : Equiv.Perm (Fin k), f (π.toEmbedding.trans x) = k.factorial := by
    intro x
    rw [sum_rightOrbit]
    simp only [f]
    rw [← Finset.mul_sum, hfib, hNM]
    simp only [U]
    field_simp
  have hTV1 : totalVariation μ μ' ≤ ε / 2 := by
    have e : ∑ z, |μ z - μ' z| = ∑ A, |ν A - U| := by
      rw [← Finset.sum_fiberwise univ occupiedSet fun z => |μ z - μ' z|]
      refine Finset.sum_congr rfl fun A _ => ?_
      have hc' := card_occupiedSet_fibre (n := n) A
      rw [Finset.sum_congr rfl fun z hz => by
        rw [show μ' z = if ν A = 0 then U / k.factorial else U * μ z / ν A by
          simp only [μ', (Finset.mem_filter.1 hz).2]]]
      by_cases hA : ν A = 0
      · have hz0 : ∀ z ∈ univ.filter (fun z => occupiedSet z = A), μ z = 0 := by
          have := hν A
          rw [hA] at this
          exact (Finset.sum_eq_zero_iff_of_nonneg fun z _ => hμ0 z).1 this
        rw [Finset.sum_congr rfl fun z hz => by rw [hz0 z hz, ite_eq_left hA]]
        rw [Finset.sum_const, hc', nsmul_eq_mul, hA, zero_sub, abs_neg, zero_sub, abs_neg,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ U / k.factorial),
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ U)]
        field_simp
      · have hApos : 0 < ν A := lt_of_le_of_ne (hν0 A) (Ne.symm hA)
        have e2 : ∀ z, |μ z - (if ν A = 0 then U / k.factorial else U * μ z / ν A)| =
            |ν A - U| / ν A * μ z := by
          intro z
          rw [ite_eq_right hA]
          rw [show μ z - U * μ z / ν A = (ν A - U) / ν A * μ z by field_simp]
          rw [abs_mul, abs_div, abs_of_pos hApos, abs_of_nonneg (hμ0 z)]
        rw [Finset.sum_congr rfl fun z _ => e2 z, ← Finset.mul_sum, hν A]
        field_simp
    have h2 := totalVariation_le_worstCaseDistance (generator (exclusionRates k w)) T₁
      (occupiedSet x₀)
    unfold totalVariation at h2 ⊢
    rw [e]
    exact h2.trans hEX
  have hμ'f : μ' = fun z => f z / Fintype.card (Fin k ↪ Fin n) := by
    funext z
    show μ' z = N * μ' z / N
    exact (mul_div_cancel_left₀ _ hN0).symm
  have hTV2 : totalVariation (μ' ᵥ* transitionMatrix L s)
      (fun _ => 1 / (Fintype.card (Fin k ↪ Fin n) : ℝ)) ≤ ε / 2 := by
    rw [hμ'f]
    refine (totalVariation_le_sqrt_of_density hrevL s f hfsum).trans ?_
    have hkey := sum_mul_transitionMatrix_interchange_le hT hn hw hc hk hkn hs hf0 horbit
    rw [hfsum] at hkey
    have hu : 2 * s * (spectralGap w / (146 ^ 2 * k)) * k / 2 = 5 / 2 * Real.log (k / ε) := by
      simp only [s]
      field_simp
      ring
    rw [hu] at hkey
    have hb := exp_sub_one_le_sq hkR hε hε4
    have h3 : (∑ x, f x * (transitionMatrix L (2 * s) *ᵥ f) x) /
        Fintype.card (Fin k ↪ Fin n) - 1 ≤ ε ^ 2 := by
      have : (∑ x, f x * (transitionMatrix L (2 * s) *ᵥ f) x) /
          Fintype.card (Fin k ↪ Fin n) ≤
          Real.exp (k ^ 2 * Real.exp (-(5 / 2 * Real.log (k / ε)))) := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < Fintype.card (Fin k ↪ Fin n))]
        exact hkey
      linarith
    have h4 : Real.sqrt ((∑ x, f x * (transitionMatrix L (2 * s) *ᵥ f) x) /
        Fintype.card (Fin k ↪ Fin n) - 1) ≤ ε := by
      calc _ ≤ Real.sqrt (ε ^ 2) := Real.sqrt_le_sqrt h3
        _ = ε := Real.sqrt_sq hε.le
    linarith
  have hTV3 : totalVariation (μ ᵥ* transitionMatrix L s) (μ' ᵥ* transitionMatrix L s) ≤
      ε / 2 :=
    (totalVariation_vecMul_le (fun i j => transitionMatrix_nonneg (fun a b _ => hrevL.2 a b) hs i j)
      (sum_transitionMatrix_row _ s) μ μ').trans hTV1
  have hrow : transitionMatrix L (T₁ + s) x₀ = μ ᵥ* transitionMatrix L s :=
    transitionMatrix_add_apply L T₁ s x₀
  rw [hrow]
  calc _ ≤ totalVariation (μ ᵥ* transitionMatrix L s) (μ' ᵥ* transitionMatrix L s) +
        totalVariation (μ' ᵥ* transitionMatrix L s)
          (fun _ => 1 / (Fintype.card (Fin k ↪ Fin n) : ℝ)) := totalVariation_triangle _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hTV3 hTV2
    _ = ε := by ring

theorem exists_exclusion_le (hT : RandomTranspositionTraceBound)
    {w : Matrix (Fin n) (Fin n) ℝ} (hn : 2 ≤ n) (hw : IsEdgeRates w)
    (hc : IsConnectedEdgeRates w) (hkn : k ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t, 0 ≤ t ∧ worstCaseDistance (generator (exclusionRates k w)) t ≤ δ := by
  set ε := min δ (1 / 4)
  have hε : 0 < ε := lt_min hδ (by norm_num)
  have hε4 : ε ≤ 1 / 4 := min_le_right _ _
  have hγ := spectralGap_pos hw hn hc
  have hnR : (1 : ℝ) ≤ n := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hlog : 0 ≤ Real.log (n / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have h := worstCaseDistance_interchange_le_of_exclusion hT hn hw hc (k := n) (by omega) le_rfl
    hε hε4 le_rfl (by rw [worstCaseDistance_exclusion_full]; positivity)
  refine ⟨0 + 53290 / spectralGap w * Real.log (n / ε), by positivity, ?_⟩
  exact (worstCaseDistance_exclusion_le w _).trans ((worstCaseDistance_interchange_le hkn w _).trans
    (h.trans (min_le_left _ _)))

theorem labelled_cost (hT : RandomTranspositionTraceBound) :
    Statements.InterchangeVersusExclusion := by
  intro n w hn hw hc k hk hkn ε hε hε4
  have hγ := spectralGap_pos hw hn hc
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlog : 0 ≤ Real.log (k / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hex := exists_exclusion_le hT hn hw hc hkn (δ := ε / 2) (by positivity)
  have hT₁ := worstCaseDistance_mixingTime_le (isReversibleRates_exclusionRates hw.2.2)
    (by positivity) hex
  have h := worstCaseDistance_interchange_le_of_exclusion hT hn hw hc hk hkn hε hε4
    (mixingTime_nonneg _ _) hT₁
  exact mixingTime_le (add_nonneg (mixingTime_nonneg _ _) (by positivity)) h

theorem mixingTime_interchange_le_log (hT : RandomTranspositionTraceBound) :
    ∀ (n : ℕ) (w : Matrix (Fin n) (Fin n) ℝ), 2 ≤ n → IsEdgeRates w → IsConnectedEdgeRates w →
      mixingTime (generator (interchangeRates n w)) (1 / 4) ≤
        159870 / spectralGap w * Real.log n := by
  intro n w hn hw hc
  have hγ := spectralGap_pos hw hn hc
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h := worstCaseDistance_interchange_le_of_exclusion hT hn hw hc (k := n) (by omega) le_rfl
    (ε := 1 / 4) (by norm_num) le_rfl le_rfl (by rw [worstCaseDistance_exclusion_full]; norm_num)
  have hlog4 : 0 ≤ Real.log (n / (1 / 4)) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by norm_num)]; linarith)
  refine (mixingTime_le (by positivity) h).trans ?_
  have hl : Real.log (n / (1 / 4)) ≤ 3 * Real.log n := by
    rw [show 3 * Real.log n = Real.log ((n : ℝ) ^ 3) by rw [Real.log_pow]; norm_num]
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_iff₀ (by norm_num)]
    have h0 : 0 ≤ (n : ℝ) * ((n - 2) * (n + 2)) :=
      mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
    nlinarith [h0]
  rw [zero_add]
  have : 53290 / spectralGap w * Real.log (n / (1 / 4)) ≤
      53290 / spectralGap w * (3 * Real.log n) :=
    mul_le_mul_of_nonneg_left hl (by positivity)
  calc _ ≤ 53290 / spectralGap w * (3 * Real.log n) := this
    _ = 159870 / spectralGap w * Real.log n := by ring

end

end B0155
