module

public import B0156.Elementary.AboveThreshold
public import B0156.Elementary.BelowThreshold
public import B0156.Elementary.NonRedundantFamilies
public import B0156.Elementary.ProductAbove
public import B0156.Reduction.UnitSparsification
public import B0156.Structure.Range

@[expose] public section

namespace B0156

open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker

section Matrices

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma exists_mulVec_ne_zero {M : Matrix ι ι ℂ} (hM : M ≠ 0) : ∃ v, M *ᵥ v ≠ 0 := by
  by_contra h
  push Not at h
  exact hM (Matrix.ext_of_mulVec_single fun i => by rw [h, zero_mulVec])

lemma exists_extremeEigenvalues [Nonempty ι] {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    ∃ a b, ExtremeEigenvalues X a b := by
  obtain ⟨i₀, -, hi₀⟩ := exists_min_image univ hX.eigenvalues univ_nonempty
  obtain ⟨i₁, -, hi₁⟩ := exists_max_image univ hX.eigenvalues univ_nonempty
  have hform : ∀ x, hermitianForm X x = ∑ i, hX.eigenvalues i *
      Complex.normSq ((star (hX.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ x) i) := fun x =>
    re_star_dotProduct_mulVec_eq_sum_eigenvalues hX x
  have hnorm : ∀ x, sqNorm x = ∑ i, Complex.normSq
      ((star (hX.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ x) i) := fun x =>
    (sum_normSq_star_mulVec (unitary_mul_star hX) x).symm
  have hcol : ∀ i, (fun j => (hX.eigenvectorUnitary : Matrix ι ι ℂ) j i) ≠ 0 := fun i h => by
    have h1 := sum_normSq_eigenvectorUnitary_column hX i
    have h0 : ∀ j, (hX.eigenvectorUnitary : Matrix ι ι ℂ) j i = 0 := fun j => congrFun h j
    have h2 : ∑ j, Complex.normSq ((hX.eigenvectorUnitary : Matrix ι ι ℂ) j i) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [h0 j, map_zero]
    exact zero_ne_one (h2.symm.trans h1)
  refine ⟨hX.eigenvalues i₀, hX.eigenvalues i₁, ?_, ?_, ⟨_, hcol i₀,
    mulVec_eigenvectorUnitary_column hX i₀⟩, ⟨_, hcol i₁, mulVec_eigenvectorUnitary_column hX i₁⟩⟩
  · refine le_of_hermitianForm_le (isHermitian_ofReal_smul_matrix isHermitian_one _) hX
      fun x => ?_
    rw [hermitianForm_smul, hermitianForm_one, hform, hnorm, mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hi₀ i (mem_univ i))
      (Complex.normSq_nonneg _)
  · refine le_of_hermitianForm_le hX (isHermitian_ofReal_smul_matrix isHermitian_one _)
      fun x => ?_
    rw [hermitianForm_smul, hermitianForm_one, hform, hnorm, mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hi₁ i (mem_univ i))
      (Complex.normSq_nonneg _)

omit [DecidableEq ι] in
lemma exists_mulVec_eq_zero_of_not_posDef {B : Matrix ι ι ℂ} (hB : B.PosSemidef)
    (h : ¬ B.PosDef) : ∃ x, x ≠ 0 ∧ B *ᵥ x = 0 := by
  by_contra hne
  push Not at hne
  refine h (PosDef.of_dotProduct_mulVec_pos hB.isHermitian fun x hx => ?_)
  have h0 := hB.dotProduct_mulVec_nonneg x
  have hz : star x ⬝ᵥ (B *ᵥ x) ≠ 0 := fun hz => hne x hx (hB.dotProduct_mulVec_zero_iff.mp hz)
  exact lt_of_le_of_ne h0 (Ne.symm hz)

end Matrices

variable {n : ℕ}

lemma posSemidef_hamiltonian {M : TwoQubitMatrix} (hM : M.PosSemidef)
    {H : Finset (Fin n × Fin n)} (hH : DistinctPairs H) {w : Fin n × Fin n → ℝ}
    (hw : ∀ T, 0 ≤ w T) : (hamiltonian M H w).PosSemidef :=
  posSemidef_of_expectation_nonneg (isHermitian_hamiltonian hM.isHermitian H w) fun ψ => by
    rw [expectation_hamiltonian]
    exact sum_nonneg fun T hT =>
      mul_nonneg (hw T) (expectation_nonneg (posSemidef_localTerm hM (hH T hT)) ψ)

lemma isSparsifier_indicator {M : TwoQubitMatrix} (hM : M.PosSemidef)
    {H : Finset (Fin n × Fin n)} (hH : DistinctPairs H) {ε : ℝ} (hε : 0 < ε) :
    IsSparsifier M H 1 (fun T => if T ∈ H then 1 else 0) ε := by
  have he : hamiltonian M H (fun T => if T ∈ H then 1 else 0) = hamiltonian M H 1 := by
    unfold hamiltonian
    exact sum_congr rfl fun T hT => by simp only [hT, ↓reduceIte, Pi.one_apply]
  have hP := posSemidef_hamiltonian hM hH (w := 1) fun _ => zero_le_one
  have hh := isHermitian_hamiltonian hM.isHermitian H (1 : Fin n × Fin n → ℝ)
  refine ⟨fun T => ?_, fun T hT => ite_eq_right hT, ?_, ?_⟩
  · by_cases hT : T ∈ H <;> simp [hT]
  · rw [he]
    refine le_of_expectation_le (isHermitian_ofReal_smul hh _) hh fun ψ => ?_
    rw [expectation_smul]
    have := expectation_nonneg hP ψ
    nlinarith
  · rw [he]
    refine le_of_expectation_le hh (isHermitian_ofReal_smul hh _) fun ψ => ?_
    rw [expectation_smul]
    have := expectation_nonneg hP ψ
    nlinarith

lemma supportCard_indicator (H : Finset (Fin n × Fin n)) :
    supportCard H (fun T => if T ∈ H then (1 : ℝ) else 0) = H.card := by
  unfold supportCard
  congr 1
  exact filter_true_of_mem fun T hT => by simp [hT]

lemma one_le_log_two_mul {n : ℕ} (hn : 2 ≤ n) : 1 ≤ Real.log (2 * n) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.le_log_iff_exp_le (by positivity)]
  have := Real.exp_one_lt_d9
  linarith

lemma one_le_log_pow_seven {n : ℕ} (hn : 2 ≤ n) : 1 ≤ Real.log (2 * n) ^ 7 :=
  one_le_pow₀ (one_le_log_two_mul hn)

lemma le_three_mul_half {n : ℕ} (hn : 2 ≤ n) : (n : ℝ) ≤ 3 * ((n / 2 : ℕ) : ℝ) := by
  have h : n ≤ 3 * (n / 2) := by omega
  exact_mod_cast h

lemma sq_le_five_mul_halves {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ 2 ≤ 5 * (((n / 2 : ℕ) : ℝ) * (((n + 1) / 2 : ℕ) : ℝ)) := by
  have h : n ^ 2 ≤ 5 * ((n / 2) * ((n + 1) / 2)) := by
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have h1 : 2 * k / 2 = k := by omega
      have h2 : (2 * k + 1) / 2 = k := by omega
      rw [h1, h2]
      nlinarith
    · have h1 : (2 * k + 1) / 2 = k := by omega
      have h2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      rw [h1, h2]
      have hk : 1 ≤ k := by omega
      nlinarith
  exact_mod_cast h

lemma card_le_sq (H : Finset (Fin n × Fin n)) : (H.card : ℝ) ≤ (n : ℝ) ^ 2 := by
  have h := card_le_univ H
  rw [Fintype.card_prod, Fintype.card_fin] at h
  have h2 : (H.card : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h2
  nlinarith

theorem entangledRange_unit_sparsification {M : TwoQubitMatrix} (hM : M.PosSemidef)
    (he : HasEntangledRange M) :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∀ H : Finset (Fin n × Fin n), DistinctPairs H → ∃ w, IsSparsifier M H 1 w ε ∧
        (supportCard H w : ℝ) ≤ C * n * Real.log (2 * n) ^ 7 / ε ^ 2 := by
  obtain ⟨a, had, hMa⟩ := exists_entangled_decomposition hM he
  choose V W σ α β hV hW hσ hα hβ ha using fun j => exists_frame (a j) (had j)
  set e := (Fintype.equivFin ((Fin 2 × Fin 2) × Fin 2)).symm
  set K : ℝ := ∑ j, (α j + β j) with hK
  have hsum : ∀ j, α j + β j ≤ K := fun j => by
    rw [hK]
    exact single_le_sum (f := fun j => α j + β j)
      (fun j _ => add_nonneg (zero_le_one.trans (hα j)) (zero_le_one.trans (hβ j))) (mem_univ j)
  have hαK : ∀ j, α j ≤ K := fun j => by linarith [hsum j, hβ j]
  have hβK : ∀ j, β j ≤ K := fun j => by linarith [hsum j, hα j]
  have hK1 : 1 ≤ K := (hα ((0, 0), 0)).trans (hαK _)
  have hbd : ∀ ν, 1 ≤ α (e ν) ∧ α (e ν) ≤ K ∧ 1 ≤ β (e ν) ∧ β (e ν) ≤ K := fun ν =>
    ⟨hα _, hαK _, hβ _, hβK _⟩
  obtain ⟨C₁, hC₁⟩ := bipartiteUnitSparsification K hK1 (Fintype.card ((Fin 2 × Fin 2) × Fin 2))
  refine ⟨3 * max C₁ 0, fun n hn ε hε hε1 H hH => ?_⟩
  have hc := fun c : ℕ × Bool => hC₁ n hn ε hε hε1 (partSide c) (fun ν => α (e ν))
    (fun ν => β (e ν)) hbd (H.filter fun T => partIndex T = c) fun T hT =>
      ⟨mem_partSide_of_partIndex (mem_filter.mp hT).2,
        not_mem_partSide_of_partIndex (hH T (mem_filter.mp hT).1) (mem_filter.mp hT).2⟩
  choose wb hwb hcard using hc
  refine ⟨_, isSparsifier_of_parts a V W σ α β hM.isHermitian hMa hV hW ha hH 1 wb
    fun c => ⟨(hwb c).1, (hwb c).2.1, fun j ψ => by
      simpa [e] using (hwb c).2.2 (e.symm j) ψ⟩, ?_⟩
  have hY : ∀ c, (supportCard (H.filter fun T => partIndex T = c) (wb c) : ℝ) ≤
      max C₁ 0 * n * Real.log (2 * n) ^ 6 / ε ^ 2 := fun c => by
    refine (hcard c).trans ?_
    have hC : C₁ ≤ max C₁ 0 := le_max_left _ _
    gcongr
  have := supportCard_bound_of_parts (by omega) hY
  calc _ ≤ _ := this
    _ = 3 * max C₁ 0 * n * Real.log (2 * n) ^ 7 / ε ^ 2 := by ring


lemma vecMulVec_mulVec_self_ne_zero {p : Fin 2 → ℂ} (hp : p ≠ 0) :
    vecMulVec p (star p) *ᵥ p ≠ 0 := by
  rw [vecMulVec_mulVec_self]
  intro h
  rcases smul_eq_zero.mp h with h1 | h1
  · have h2 : (star p ⬝ᵥ p).re = 0 := by exact_mod_cast h1
    rw [re_star_dotProduct_eq_sqNorm] at h2
    exact hp (eq_zero_of_sqNorm_eq_zero h2)
  · exact hp h1

theorem sparsificationVersusNonRedundancy : Statements.SparsificationVersusNonRedundancy := by
  intro M hM hM0 ε hε hε1
  obtain ⟨v, hMv⟩ := exists_mulVec_ne_zero hM0
  refine ⟨fun hnb => ?_, fun hb => ?_⟩
  · rcases (twoQubitRangeClassification M hM hM0).1 with hPD | hL | hR | ⟨hdet, he⟩
    · obtain ⟨a, b, hab⟩ := exists_extremeEigenvalues hPD.isHermitian
      have hth : (1 - ε) * b ^ 2 ≤ (1 + ε) * a ^ 2 := by
        by_contra h
        exact hnb (Or.inl ⟨hPD, a, b, hab, not_le.mp h⟩)
      refine ⟨1, fun n hn H hH => ?_⟩
      obtain ⟨w, hw, hcard⟩ := positiveDefiniteAboveThreshold M a b ε hPD hab hε hε1 hth n H hH 1
        fun _ => zero_le_one
      have hk : 0 < n / 2 := by omega
      refine ⟨w, hw, {(pairFirst ⟨0, hk⟩, pairSecond ⟨0, hk⟩)}, fun T hT => ?_,
        nonRedundant_singleton hMv _, ?_⟩
      · rw [mem_singleton] at hT
        rw [hT]
        exact pairFirst_ne_pairSecond _ _
      · rw [card_singleton, Nat.cast_one, mul_one, one_mul]
        have := one_le_log_pow_seven hn
        have h1 : (supportCard H w : ℝ) ≤ 1 := by exact_mod_cast hcard
        linarith
    · obtain ⟨p, B, hp, hBpsd, hB0, rfl⟩ := hL
      obtain ⟨x, hBx⟩ := exists_mulVec_ne_zero hB0
      by_cases hBpd : B.PosDef
      · obtain ⟨a, b, hab⟩ := exists_extremeEigenvalues hBpd.isHermitian
        have hth : (1 - ε) * b ^ 2 ≤ (1 + ε) * a ^ 2 := by
          by_contra h
          exact hnb (Or.inr ⟨p, B, a, b, hp, hBpd, hab, not_le.mp h, Or.inl rfl⟩)
        refine ⟨3, fun n hn H hH => ?_⟩
        obtain ⟨hup, -⟩ := productAboveThreshold p B a b ε hp hBpd hab hε hε1 hth n hn _
          (Set.mem_insert _ _)
        obtain ⟨w, hw, hcard⟩ := hup H hH 1 fun _ => zero_le_one
        have hu : kronVector (perpVector p) x ≠ 0 :=
          kronVector_ne_zero (perpVector_ne_zero hp) fun h => hBx (by rw [h, mulVec_zero])
        have hMu : (vecMulVec p (star p) ⊗ₖ B) *ᵥ kronVector (perpVector p) x = 0 := by
          rw [kronecker_mulVec_kronVector, vecMulVec_mulVec_perpVector, kronVector_zero_left]
        refine ⟨w, hw, pairSet n, distinctPairs_pairSet, nonRedundant_pairSet hu hMu hMv, ?_⟩
        rw [card_pairSet]
        have h1 : (supportCard H w : ℝ) ≤ n := by exact_mod_cast hcard
        have h2 := le_three_mul_half hn
        have h3 := one_le_log_pow_seven hn
        have h4 : (0 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith [mul_le_mul_of_nonneg_left h3 h4]
      · obtain ⟨y, hy0, hBy⟩ := exists_mulVec_eq_zero_of_not_posDef hBpsd hBpd
        refine ⟨5, fun n hn H hH => ⟨_, isSparsifier_indicator hM hH hε,
          lowerHalf n ×ˢ upperHalf n, distinctPairs_halves,
          nonRedundant_halves (vecMulVec_mulVec_self_ne_zero hp) (perpVector_ne_zero hp)
            (vecMulVec_mulVec_perpVector p) hBx hy0 hBy, ?_⟩⟩
        rw [supportCard_indicator, card_halves]
        push_cast
        have h1 := card_le_sq H
        have h2 := sq_le_five_mul_halves hn
        have h3 := one_le_log_pow_seven hn
        have h4 : (0 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) * (((n + 1) / 2 : ℕ) : ℝ) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h3 h4]
    · obtain ⟨p, B, hp, hBpsd, hB0, rfl⟩ := hR
      obtain ⟨x, hBx⟩ := exists_mulVec_ne_zero hB0
      by_cases hBpd : B.PosDef
      · obtain ⟨a, b, hab⟩ := exists_extremeEigenvalues hBpd.isHermitian
        have hth : (1 - ε) * b ^ 2 ≤ (1 + ε) * a ^ 2 := by
          by_contra h
          exact hnb (Or.inr ⟨p, B, a, b, hp, hBpd, hab, not_le.mp h, Or.inr rfl⟩)
        refine ⟨3, fun n hn H hH => ?_⟩
        obtain ⟨hup, -⟩ := productAboveThreshold p B a b ε hp hBpd hab hε hε1 hth n hn _
          (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        obtain ⟨w, hw, hcard⟩ := hup H hH 1 fun _ => zero_le_one
        have hu : kronVector x (perpVector p) ≠ 0 :=
          kronVector_ne_zero (fun h => hBx (by rw [h, mulVec_zero])) (perpVector_ne_zero hp)
        have hMu : (B ⊗ₖ vecMulVec p (star p)) *ᵥ kronVector x (perpVector p) = 0 := by
          rw [kronecker_mulVec_kronVector, vecMulVec_mulVec_perpVector, kronVector_zero_right]
        refine ⟨w, hw, pairSet n, distinctPairs_pairSet, nonRedundant_pairSet hu hMu hMv, ?_⟩
        rw [card_pairSet]
        have h1 : (supportCard H w : ℝ) ≤ n := by exact_mod_cast hcard
        have h2 := le_three_mul_half hn
        have h3 := one_le_log_pow_seven hn
        have h4 : (0 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith [mul_le_mul_of_nonneg_left h3 h4]
      · obtain ⟨y, hy0, hBy⟩ := exists_mulVec_eq_zero_of_not_posDef hBpsd hBpd
        refine ⟨5, fun n hn H hH => ⟨_, isSparsifier_indicator hM hH hε,
          lowerHalf n ×ˢ upperHalf n, distinctPairs_halves,
          nonRedundant_halves hBx hy0 hBy (vecMulVec_mulVec_self_ne_zero hp)
            (perpVector_ne_zero hp) (vecMulVec_mulVec_perpVector p), ?_⟩⟩
        rw [supportCard_indicator, card_halves]
        push_cast
        have h1 := card_le_sq H
        have h2 := sq_le_five_mul_halves hn
        have h3 := one_le_log_pow_seven hn
        have h4 : (0 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) * (((n + 1) / 2 : ℕ) : ℝ) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h3 h4]
    · obtain ⟨C, hC⟩ := entangledRange_unit_sparsification hM he
      obtain ⟨u, hu, hMu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
      refine ⟨3 * max C 0 / ε ^ 2, fun n hn H hH => ?_⟩
      obtain ⟨w, hw, hcard⟩ := hC n hn ε hε hε1 H hH
      refine ⟨w, hw, pairSet n, distinctPairs_pairSet, nonRedundant_pairSet hu hMu hMv, ?_⟩
      rw [card_pairSet]
      have h2 := le_three_mul_half hn
      have hC0 : 0 ≤ max C 0 := le_max_right _ _
      have hL0 : 0 ≤ Real.log (2 * n) ^ 7 := le_trans zero_le_one (one_le_log_pow_seven hn)
      have h5 : C * n ≤ max C 0 * (3 * ((n / 2 : ℕ) : ℝ)) :=
        mul_le_mul (le_max_left _ _) h2 (Nat.cast_nonneg _) hC0
      have h6 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h5 hL0) (sq_nonneg ε)
      calc (supportCard H w : ℝ) ≤ C * n * Real.log (2 * n) ^ 7 / ε ^ 2 := hcard
        _ ≤ max C 0 * (3 * ((n / 2 : ℕ) : ℝ)) * Real.log (2 * n) ^ 7 / ε ^ 2 := h6
        _ = 3 * max C 0 / ε ^ 2 * Real.log (2 * n) ^ 7 * ((n / 2 : ℕ) : ℝ) := by ring
  · rcases hb with ⟨hPD, a, b, hab, hlt⟩ | ⟨p, B, a, b, hp, hBpd, hab, hlt, hMeq⟩
    · obtain ⟨ha, -, hb0⟩ := eigen_data hPD hab
      have hf₀ : 0 < (1 - ε) * b ^ 2 - (1 + ε) * a ^ 2 := by linarith
      obtain ⟨x₀, hx₀def⟩ : ∃ x₀ : ℝ, x₀ = ((1 - ε) * b ^ 2 - (1 + ε) * a ^ 2) /
          ((1 - ε) * b ^ 2 - (1 + ε) * a ^ 2 + 2 * ε * a * b) := ⟨_, rfl⟩
      have hx₀ : 0 < x₀ := by
        rw [hx₀def]
        have : 0 < 2 * ε * a * b := by positivity
        exact div_pos hf₀ (by linarith)
      refine ⟨x₀ / 3, by positivity, fun n hn => ?_⟩
      obtain ⟨H, hH, hlow⟩ := positiveDefiniteBelowThreshold M a b ε hPD hab hε hε1 hlt n hn
      refine ⟨H, hH, fun w hw H' hH' hN => ?_⟩
      have h1 := hlow w hw
      rw [← hx₀def] at h1
      have h2 := le_three_mul_half hn
      have h3 : (H'.card : ℝ) ≤ 1 := by exact_mod_cast card_le_one_of_nonRedundant hPD hH' hN
      have e1 := mul_le_of_le_one_right (by positivity : (0 : ℝ) ≤ x₀ / 3 * (n : ℝ)) h3
      have e2 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ x₀ / 3)
      linarith
    · obtain ⟨ha, -, hb0⟩ := eigen_data hBpd hab
      have hf₀ : 0 < (1 - ε) * b ^ 2 - (1 + ε) * a ^ 2 := by linarith
      obtain ⟨x₀, hx₀def⟩ : ∃ x₀ : ℝ, x₀ = ((1 - ε) * b ^ 2 - (1 + ε) * a ^ 2) /
          ((1 - ε) * b ^ 2 - (1 + ε) * a ^ 2 + 2 * ε * a * b) := ⟨_, rfl⟩
      have hx₀ : 0 < x₀ := by
        rw [hx₀def]
        have : 0 < 2 * ε * a * b := by positivity
        exact div_pos hf₀ (by linarith)
      refine ⟨x₀ / 5, by positivity, fun n hn => ?_⟩
      have h2 := sq_le_five_mul_halves hn
      rcases hMeq with rfl | rfl
      · obtain ⟨H, hH, hlow⟩ := productBelowThreshold p B a b ε hp hBpd.posSemidef
          (posDef_ne_zero hBpd) hab hε hε1 hlt n hn _ (Set.mem_insert _ _)
        refine ⟨H, hH, fun w hw H' hH' hN => ?_⟩
        have h1 := hlow w hw
        rw [← hx₀def] at h1
        have h3 : (H'.card : ℝ) ≤ n := by exact_mod_cast card_le_of_nonRedundant_left hBpd hH' hN
        have e1 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ x₀ / 5 * (n : ℝ))
        have e2 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ x₀ / 5)
        nlinarith
      · obtain ⟨H, hH, hlow⟩ := productBelowThreshold p B a b ε hp hBpd.posSemidef
          (posDef_ne_zero hBpd) hab hε hε1 hlt n hn _
          (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        refine ⟨H, hH, fun w hw H' hH' hN => ?_⟩
        have h1 := hlow w hw
        rw [← hx₀def] at h1
        have h3 : (H'.card : ℝ) ≤ n := by
          exact_mod_cast card_le_of_nonRedundant_right hBpd hH' hN
        have e1 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ x₀ / 5 * (n : ℝ))
        have e2 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ x₀ / 5)
        nlinarith

end B0156
