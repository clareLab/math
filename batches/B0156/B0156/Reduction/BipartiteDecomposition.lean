module

public import B0156.Basic.Bounds
public import B0156.Comparison.ExchangeComparison
public import B0156.Elementary.PairFamily
public import B0156.Reduction.BipartiteParts
public import B0156.Reduction.FrameExpectation

@[expose] public section

namespace B0156

open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker

variable {n : ℕ}

noncomputable def exchangeForm (s : Fin n → ℝ) (H : Finset (Fin n × Fin n))
    (w : Fin n × Fin n → ℝ) (ψ : Config n → ℂ) : ℝ :=
  ∑ T ∈ H, w T * exchangeEnergy s ψ T.1 T.2

def IsSimultaneousSparsifier {κ : Type*} (s : κ → Fin n → ℝ) (H : Finset (Fin n × Fin n))
    (w₀ w : Fin n × Fin n → ℝ) (ε : ℝ) : Prop :=
  (∀ T, 0 ≤ w T) ∧ (∀ T, T ∉ H → w T = 0) ∧ ∀ ν ψ,
    (1 - ε) * exchangeForm (s ν) H w₀ ψ ≤ exchangeForm (s ν) H w ψ ∧
      exchangeForm (s ν) H w ψ ≤ (1 + ε) * exchangeForm (s ν) H w₀ ψ

def twoValued (L : Finset (Fin n)) (α β : ℝ) : Fin n → ℝ := fun k => if k ∈ L then α else β

def BipartiteUnitSparsification : Prop :=
  ∀ K : ℝ, 1 ≤ K → ∀ k : ℕ, ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∀ (L : Finset (Fin n)) (α β : Fin k → ℝ), (∀ ν, 1 ≤ α ν ∧ α ν ≤ K ∧ 1 ≤ β ν ∧ β ν ≤ K) →
    ∀ H : Finset (Fin n × Fin n), (∀ T ∈ H, T.1 ∈ L ∧ T.2 ∉ L) →
    ∃ w, IsSimultaneousSparsifier (fun ν => twoValued L (α ν) (β ν)) H 1 w ε ∧
      (supportCard H w : ℝ) ≤ C * n * Real.log (2 * n) ^ 6 / ε ^ 2

def BipartiteWeightedSparsification : Prop :=
  ∀ K : ℝ, 1 ≤ K → ∀ k : ℕ, ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∀ (L : Finset (Fin n)) (α β : Fin k → ℝ), (∀ ν, 1 ≤ α ν ∧ α ν ≤ K ∧ 1 ≤ β ν ∧ β ν ≤ K) →
    ∀ H : Finset (Fin n × Fin n), (∀ T ∈ H, T.1 ∈ L ∧ T.2 ∉ L) →
    ∀ w₀ : Fin n × Fin n → ℝ, (∀ T, 0 ≤ w₀ T) →
    ∃ w, IsSimultaneousSparsifier (fun ν => twoValued L (α ν) (β ν)) H w₀ w ε ∧
      (supportCard H w : ℝ) ≤ C * n * Real.log (2 * n) ^ 7 / ε ^ 2

lemma localTerm_zero (i j : Fin n) : localTerm (0 : TwoQubitMatrix) i j = 0 := by
  have h := localTerm_smul (0 : ℂ) (0 : TwoQubitMatrix) i j
  rwa [zero_smul, zero_smul] at h

lemma localTerm_sum {J : Type*} (S : Finset J) (X : J → TwoQubitMatrix) (i j : Fin n) :
    localTerm (∑ k ∈ S, X k) i j = ∑ k ∈ S, localTerm (X k) i j := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [localTerm_zero]
  | insert a S ha ih => rw [sum_insert ha, sum_insert ha, localTerm_add, ih]

lemma isHermitian_hamiltonian {M : TwoQubitMatrix} (hM : M.IsHermitian)
    (H : Finset (Fin n × Fin n)) (w : Fin n × Fin n → ℝ) : (hamiltonian M H w).IsHermitian := by
  unfold hamiltonian
  refine Finset.sum_induction _ (fun A : Operator n => A.IsHermitian)
    (fun A B hA hB => hA.add hB) isHermitian_zero fun T _ => ?_
  exact isHermitian_ofReal_smul (isHermitian_localTerm hM T.1 T.2) _

section Frames

variable {J : Type*} [Fintype J] {M : TwoQubitMatrix} (a : J → Fin 2 × Fin 2 → ℂ)
  (V W : J → Matrix (Fin 2) (Fin 2) ℂ) (σ α β : J → ℝ)

lemma expectation_hamiltonian_eq_sum_parts
    (hMa : M = ∑ j, vecMulVec (a j) (star (a j))) (hV : ∀ j, V j * star (V j) = 1)
    (hW : ∀ j, W j * star (W j) = 1)
    (ha : ∀ j, (V j ⊗ₖ W j) *ᵥ ((σ j : ℂ) • biasedVector (α j) (β j)) = a j)
    {H : Finset (Fin n × Fin n)} (hH : DistinctPairs H) (u : Fin n × Fin n → ℝ)
    (ψ : Config n → ℂ) :
    expectation (hamiltonian M H u) ψ = ∑ c ∈ partSet n, ∑ j, σ j ^ 2 *
      exchangeForm (twoValued (partSide c) (α j) (β j)) (H.filter fun T => partIndex T = c) u
        (star (frameOperator (partSide c) (V j) (W j)) *ᵥ ψ) := by
  rw [expectation_hamiltonian,
    ← sum_fiberwise_of_maps_to (fun T _ => partIndex_mem T)]
  refine sum_congr rfl fun c _ => ?_
  have hT : ∀ T ∈ H.filter (fun T => partIndex T = c),
      u T * expectation (localTerm M T.1 T.2) ψ = ∑ j, σ j ^ 2 * (u T *
        exchangeEnergy (twoValued (partSide c) (α j) (β j))
          (star (frameOperator (partSide c) (V j) (W j)) *ᵥ ψ) T.1 T.2) := fun T hT => by
    obtain ⟨hTH, hTc⟩ := mem_filter.mp hT
    have hi := mem_partSide_of_partIndex hTc
    have hj := not_mem_partSide_of_partIndex (hH T hTH) hTc
    rw [hMa, localTerm_sum, expectation_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [expectation_localTerm_frame (hV j) (hW j) (ha j) (partSide c) hi hj ψ]
    unfold twoValued
    ring
  rw [sum_congr rfl hT, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [exchangeForm, mul_sum]

theorem isSparsifier_of_parts (hM : M.IsHermitian)
    (hMa : M = ∑ j, vecMulVec (a j) (star (a j))) (hV : ∀ j, V j * star (V j) = 1)
    (hW : ∀ j, W j * star (W j) = 1)
    (ha : ∀ j, (V j ⊗ₖ W j) *ᵥ ((σ j : ℂ) • biasedVector (α j) (β j)) = a j)
    {H : Finset (Fin n × Fin n)} (hH : DistinctPairs H) (w₀ : Fin n × Fin n → ℝ)
    (wb : ℕ × Bool → Fin n × Fin n → ℝ) {ε : ℝ}
    (hwb : ∀ c, IsSimultaneousSparsifier (fun j => twoValued (partSide c) (α j) (β j))
      (H.filter fun T => partIndex T = c) w₀ (wb c) ε) :
    IsSparsifier M H w₀ (fun T => if T ∈ H then wb (partIndex T) T else 0) ε := by
  set w : Fin n × Fin n → ℝ := fun T => if T ∈ H then wb (partIndex T) T else 0 with hwdef
  have hform : ∀ c j φ, exchangeForm (twoValued (partSide c) (α j) (β j))
      (H.filter fun T => partIndex T = c) w φ =
      exchangeForm (twoValued (partSide c) (α j) (β j))
        (H.filter fun T => partIndex T = c) (wb c) φ := fun c j φ => by
    unfold exchangeForm
    refine sum_congr rfl fun T hT => ?_
    obtain ⟨hTH, hTc⟩ := mem_filter.mp hT
    simp only [hwdef, hTH, ite_true, hTc]
  have hE := expectation_hamiltonian_eq_sum_parts a V W σ α β hMa hV hW ha hH
  have hb : ∀ c j φ, (1 - ε) * exchangeForm (twoValued (partSide c) (α j) (β j))
        (H.filter fun T => partIndex T = c) w₀ φ ≤
      exchangeForm (twoValued (partSide c) (α j) (β j))
        (H.filter fun T => partIndex T = c) (wb c) φ ∧
      exchangeForm (twoValued (partSide c) (α j) (β j))
        (H.filter fun T => partIndex T = c) (wb c) φ ≤
      (1 + ε) * exchangeForm (twoValued (partSide c) (α j) (β j))
        (H.filter fun T => partIndex T = c) w₀ φ := fun c j φ => (hwb c).2.2 j φ
  refine ⟨fun T => ?_, fun T hT => ?_, ?_, ?_⟩
  · simp only [hwdef]
    split_ifs
    · exact (hwb _).1 T
    · exact le_refl 0
  · simp only [hwdef, hT, ite_false]
  · refine le_of_expectation_le (isHermitian_ofReal_smul (isHermitian_hamiltonian hM H w₀) _)
      (isHermitian_hamiltonian hM H w) fun ψ => ?_
    rw [expectation_smul, hE, hE, mul_sum]
    refine sum_le_sum fun c _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [hform]
    have h1 := (hb c j (star (frameOperator (partSide c) (V j) (W j)) *ᵥ ψ)).1
    have h2 : 0 ≤ σ j ^ 2 := sq_nonneg _
    nlinarith
  · refine le_of_expectation_le (isHermitian_hamiltonian hM H w)
      (isHermitian_ofReal_smul (isHermitian_hamiltonian hM H w₀) _) fun ψ => ?_
    rw [expectation_smul, hE, hE, mul_sum]
    refine sum_le_sum fun c _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [hform]
    have h1 := (hb c j (star (frameOperator (partSide c) (V j) (W j)) *ᵥ ψ)).2
    have h2 : 0 ≤ σ j ^ 2 := sq_nonneg _
    nlinarith

end Frames

lemma supportCard_le_sum_parts (H : Finset (Fin n × Fin n))
    (wb : ℕ × Bool → Fin n × Fin n → ℝ) :
    supportCard H (fun T => if T ∈ H then wb (partIndex T) T else 0) ≤
      ∑ c ∈ partSet n, supportCard (H.filter fun T => partIndex T = c) (wb c) := by
  unfold supportCard
  refine (card_le_card fun T hT => ?_).trans card_biUnion_le
  obtain ⟨hTH, hT0⟩ := mem_filter.mp hT
  refine mem_biUnion.mpr ⟨partIndex T, partIndex_mem T, ?_⟩
  simp only [hTH, ite_true] at hT0
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hTH, rfl⟩, hT0⟩

lemma supportCard_bound_of_parts {H : Finset (Fin n × Fin n)}
    {wb : ℕ × Bool → Fin n × Fin n → ℝ} (hn : 1 ≤ n) {Y : ℝ}
    (hY : ∀ c, (supportCard (H.filter fun T => partIndex T = c) (wb c) : ℝ) ≤ Y) :
    (supportCard H (fun T => if T ∈ H then wb (partIndex T) T else 0) : ℝ) ≤
      3 * Real.log (2 * n) * Y := by
  have hY0 : 0 ≤ Y := (Nat.cast_nonneg _).trans (hY (0, false))
  have h1 : (supportCard H (fun T => if T ∈ H then wb (partIndex T) T else 0) : ℝ) ≤
      ∑ c ∈ partSet n, (supportCard (H.filter fun T => partIndex T = c) (wb c) : ℝ) := by
    exact_mod_cast supportCard_le_sum_parts H wb
  have h2 : ∑ c ∈ partSet n, (supportCard (H.filter fun T => partIndex T = c) (wb c) : ℝ) ≤
      (partSet n).card * Y := by
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun c _ => hY c
  have h3 := card_partSet_le_log hn
  nlinarith

lemma ne_zero_of_hasEntangledRange {M : TwoQubitMatrix} (h : HasEntangledRange M) : M ≠ 0 := by
  rintro rfl
  obtain ⟨x, hx⟩ := h
  apply hx
  simp [det_fin_two]

theorem entangledRangeSparsification_of (h₁ : BipartiteUnitSparsification)
    (h₂ : BipartiteWeightedSparsification) : EntangledRangeSparsification := by
  intro M hM hdet he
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
  obtain ⟨C₁, hC₁⟩ := h₁ K hK1 (Fintype.card ((Fin 2 × Fin 2) × Fin 2))
  obtain ⟨C₂, hC₂⟩ := h₂ K hK1 (Fintype.card ((Fin 2 × Fin 2) × Fin 2))
  have hM0 := ne_zero_of_hasEntangledRange he
  obtain ⟨u, hu, hMu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine ⟨3 * max (max C₁ C₂) 0, fun n hn ε hε hε1 => ⟨fun H hH => ?_, fun H hH w₀ hw₀ => ?_,
    singular_lower_bound hM hM0 hu hMu hε1⟩⟩
  · have hc := fun c : ℕ × Bool => hC₁ n hn ε hε hε1 (partSide c) (fun ν => α (e ν))
      (fun ν => β (e ν)) hbd (H.filter fun T => partIndex T = c) fun T hT =>
        ⟨mem_partSide_of_partIndex (mem_filter.mp hT).2,
          not_mem_partSide_of_partIndex (hH T (mem_filter.mp hT).1) (mem_filter.mp hT).2⟩
    choose wb hwb hcard using hc
    refine ⟨_, isSparsifier_of_parts a V W σ α β hM.isHermitian hMa hV hW ha hH 1 wb
      fun c => ⟨(hwb c).1, (hwb c).2.1, fun j ψ => by
        simpa [e] using (hwb c).2.2 (e.symm j) ψ⟩, ?_⟩
    have hY : ∀ c, (supportCard (H.filter fun T => partIndex T = c) (wb c) : ℝ) ≤
        max (max C₁ C₂) 0 * n * Real.log (2 * n) ^ 6 / ε ^ 2 := fun c => by
      refine (hcard c).trans ?_
      have hC : C₁ ≤ max (max C₁ C₂) 0 := (le_max_left _ _).trans (le_max_left _ _)
      gcongr
    have := supportCard_bound_of_parts (by omega) hY
    calc _ ≤ _ := this
      _ = 3 * max (max C₁ C₂) 0 * n * Real.log (2 * n) ^ 7 / ε ^ 2 := by ring
  · have hc := fun c : ℕ × Bool => hC₂ n hn ε hε hε1 (partSide c) (fun ν => α (e ν))
      (fun ν => β (e ν)) hbd (H.filter fun T => partIndex T = c) (fun T hT =>
        ⟨mem_partSide_of_partIndex (mem_filter.mp hT).2,
          not_mem_partSide_of_partIndex (hH T (mem_filter.mp hT).1) (mem_filter.mp hT).2⟩)
        w₀ hw₀
    choose wb hwb hcard using hc
    refine ⟨_, isSparsifier_of_parts a V W σ α β hM.isHermitian hMa hV hW ha hH w₀ wb
      fun c => ⟨(hwb c).1, (hwb c).2.1, fun j ψ => by
        simpa [e] using (hwb c).2.2 (e.symm j) ψ⟩, ?_⟩
    have hY : ∀ c, (supportCard (H.filter fun T => partIndex T = c) (wb c) : ℝ) ≤
        max (max C₁ C₂) 0 * n * Real.log (2 * n) ^ 7 / ε ^ 2 := fun c => by
      refine (hcard c).trans ?_
      have hC : C₂ ≤ max (max C₁ C₂) 0 := (le_max_right _ _).trans (le_max_left _ _)
      have hl : 0 ≤ Real.log (2 * (n : ℝ)) := Real.log_nonneg (by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn
        linarith)
      gcongr
    have := supportCard_bound_of_parts (by omega) hY
    calc _ ≤ _ := this
      _ = 3 * max (max C₁ C₂) 0 * n * Real.log (2 * n) ^ 8 / ε ^ 2 := by ring

end B0156
