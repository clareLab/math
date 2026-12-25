module

public import B0118.Sparsification.SpectralColouring
public import B0118.Sparsification.HeaviestNeighbours

@[expose] public section

namespace B0118

open Finset Matrix

noncomputable section

variable {n p : ℕ}

theorem dirichletEnergy_neg (h : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → ℝ) :
    dirichletEnergy (-h) f = -dirichletEnergy h f := by
  unfold dirichletEnergy
  simp only [Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_div]

theorem abs_sum_mul_swapEnergy_le (hp : 2 ≤ p)
    {w h : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w) (hh : h.IsSymm)
    {K : ℕ} (hK : 0 < K) {N : Fin n → Finset (Fin n)}
    {A : Fin n → Fin n → Prop} [∀ i j, Decidable (A i j)] (hA : ∀ i j, A i j → A j i)
    (hN : ∀ i j, A i j → (N i).card = K ∧ ∀ k ∈ N i, w i j ≤ w i k)
    (hsupp : ∀ i j, h i j ≠ 0 → A i j) (habs : ∀ i j, |h i j| ≤ w i j) {δ η : ℝ} (hδ : 0 ≤ δ)
    (hspec : ∀ f, |dirichletEnergy h f| ≤ δ * dirichletEnergy (restrictPairs A w) f)
    (hη : 0 < η) (hηδ : 4 * (δ ^ 2 + 1 / K) ≤ η ^ 2) (ψ : (Fin n → Fin p) → ℂ) :
    |∑ i, ∑ j, h i j * swapEnergy p ψ i j| ≤
      (2920 * p + 1) * η * ∑ i, ∑ j, w i j * swapEnergy p ψ i j := by
  have h1 := neg_sum_mul_swapEnergy_le_of_partialColouring hp hw hh hK hA hN hsupp habs hδ
    hspec hη hηδ ψ
  have h2 := neg_sum_mul_swapEnergy_le_of_partialColouring (h := -h) hp hw hh.neg hK hA hN
    (fun i j hij => hsupp i j fun h0 => hij (by rw [Matrix.neg_apply, h0, neg_zero]))
    (fun i j => by rw [Matrix.neg_apply, abs_neg]; exact habs i j) hδ
    (fun f => by rw [dirichletEnergy_neg, abs_neg]; exact hspec f) hη hηδ ψ
  simp only [Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_neg] at h2
  rw [abs_le]
  constructor <;> linarith

theorem supportSize_eq (w : Matrix (Fin n) (Fin n) ℝ) :
    supportSize w = (univ.filter fun e : Fin n × Fin n => e.1 < e.2 ∧ w e.1 e.2 ≠ 0).card :=
  rfl

theorem exists_sparsification_step (hn : 2 ≤ n) {w : Matrix (Fin n) (Fin n) ℝ}
    (hw : IsWeight w) (hm : 64 * n ≤ supportSize w) :
    ∃ (w' : Matrix (Fin n) (Fin n) ℝ) (η : ℝ), IsWeight w' ∧ (∀ i j, w i j = 0 → w' i j = 0) ∧
      32 * supportSize w' ≤ 23 * supportSize w ∧ 0 < η ∧
      η ^ 2 * supportSize w ≤ 5760000 * n ∧
      ∀ p, 2 ≤ p → ∀ ψ : (Fin n → Fin p) → ℂ,
        |∑ i, ∑ j, w' i j * swapEnergy p ψ i j - ∑ i, ∑ j, w i j * swapEnergy p ψ i j| ≤
          (2920 * p + 1) * η * ∑ i, ∑ j, w i j * swapEnergy p ψ i j := by
  classical
  set m := supportSize w with hmdef
  set K := m / (8 * n) with hKdef
  have hn0 : 0 < n := by omega
  obtain ⟨t, ht⟩ : ∃ t, t = 8 * n * K := ⟨_, rfl⟩
  have hdm := Nat.div_add_mod m (8 * n)
  have hmod := Nat.mod_lt m (by omega : 8 * n > 0)
  rw [← hKdef, ← ht] at hdm
  have hK1 : 1 ≤ K := by
    rw [hKdef, Nat.le_div_iff_mul_le (by omega)]
    omega
  have ht8 : 8 * n ≤ t := by
    rw [ht]
    nlinarith
  have hKm : m ≤ 16 * n * K := by
    have : 16 * n * K = 2 * t := by rw [ht]; ring
    omega
  choose N hNsub hNcard hNmax using fun i => exists_heaviest_neighbours w K i
  set A : Fin n → Fin n → Prop := fun i j => w i j ≠ 0 ∧ j ∉ N i ∧ i ∉ N j with hAdef
  have hA : ∀ i j, A i j → A j i := by
    intro i j hij
    show w j i ≠ 0 ∧ i ∉ N j ∧ j ∉ N i
    exact ⟨by rw [hw.1.apply]; exact hij.1, hij.2.2, hij.2.1⟩
  have hN : ∀ i j, A i j → (N i).card = K ∧ ∀ k ∈ N i, w i j ≤ w i k := by
    intro i j hij
    exact hNmax i j (by simp [positiveNeighbours, hij.1]) hij.2.1
  have hcover : (univ.filter fun e : Fin n × Fin n => e.1 < e.2 ∧ w e.1 e.2 ≠ 0) ⊆
      pairSet A w ∪ (univ.filter fun e : Fin n × Fin n => e.2 ∈ N e.1) ∪
        (univ.filter fun e : Fin n × Fin n => e.1 ∈ N e.2) := by
    intro e he
    rw [mem_filter] at he
    simp only [mem_union, mem_filter, mem_univ, true_and, mem_pairSet, hAdef]
    by_cases h1 : e.2 ∈ N e.1
    · exact Or.inl (Or.inr h1)
    · by_cases h2 : e.1 ∈ N e.2
      · exact Or.inr h2
      · exact Or.inl (Or.inl ⟨he.2.1, ⟨he.2.2, h1, h2⟩, he.2.2⟩)
  have hc1 := card_filter_mem_le N (fun i => hNcard i)
  have hc2 := card_filter_mem_le' N (fun i => hNcard i)
  have hcov := (card_le_card hcover).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  rw [← supportSize_eq, ← hmdef] at hcov
  set m' := (pairSet A w).card with hm'def
  have hnK : 8 * (n * K) ≤ m := by
    have : 8 * (n * K) = t := by rw [ht]; ring
    omega
  have hm'm : 3 * m ≤ 4 * m' := by omega
  have hm'48 : 48 ≤ m' := by omega
  obtain ⟨h, hhs, hsupp, habs, hspec, hcount⟩ := exists_spectral_colouring hn0 hw A hA hm'48
  set δ := 1026 * Real.sqrt n / Real.sqrt m' with hδdef
  have hδ : 0 ≤ δ := by rw [hδdef]; positivity
  have hm'0 : (0 : ℝ) < m' := by
    have : 0 < m' := by omega
    exact_mod_cast this
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK1
  set η := Real.sqrt (4 * (δ ^ 2 + 1 / K)) with hηdef
  have hηsq : η ^ 2 = 4 * (δ ^ 2 + 1 / K) := Real.sq_sqrt (by positivity)
  have hK1' : 0 < 1 / (K : ℝ) := one_div_pos.2 hK0
  have hη : 0 < η := Real.sqrt_pos.2 (by nlinarith [sq_nonneg δ])
  have hδsq : δ ^ 2 = 1052676 * n / m' := by
    rw [hδdef, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt hm'0.le]
    norm_num
  set w' := w + h with hw'def
  have hw'apply : ∀ i j, w' i j = w i j + h i j := fun i j => rfl
  have hhw : ∀ i j, w i j = 0 → h i j = 0 := by
    intro i j h0
    have := habs i j
    rw [h0] at this
    exact abs_nonpos_iff.1 this
  refine ⟨w', η, ⟨hw.1.add hhs, fun i => ?_, fun i j => ?_⟩, fun i j h0 => ?_, ?_, hη, ?_,
    fun p hp ψ => ?_⟩
  · rw [hw'apply, hw.2.1 i, hhw i i (hw.2.1 i), add_zero]
  · rw [hw'apply]
    have := (abs_le.1 (habs i j)).1
    linarith
  · rw [hw'apply, h0, hhw i j h0, add_zero]
  · set F := (pairSet A w).filter fun e => h e.1 e.2 = -w e.1 e.2 with hFdef
    have hFsub : F ⊆ univ.filter fun e : Fin n × Fin n => e.1 < e.2 ∧ w e.1 e.2 ≠ 0 := by
      intro e he
      rw [hFdef, mem_filter, mem_pairSet] at he
      exact mem_filter.2 ⟨mem_univ _, he.1.1, he.1.2.2⟩
    have hsub : (univ.filter fun e : Fin n × Fin n => e.1 < e.2 ∧ w' e.1 e.2 ≠ 0) ⊆
        (univ.filter fun e : Fin n × Fin n => e.1 < e.2 ∧ w e.1 e.2 ≠ 0) \ F := by
      intro e he
      rw [mem_filter] at he
      rw [mem_sdiff, mem_filter]
      refine ⟨⟨mem_univ _, he.2.1, fun h0 => he.2.2 ?_⟩, fun heF => he.2.2 ?_⟩
      · rw [hw'apply, h0, hhw _ _ h0, add_zero]
      · rw [hFdef, mem_filter] at heF
        rw [hw'apply, heF.2, add_neg_cancel]
    have hcs := card_sdiff_add_card_eq_card hFsub
    have hle := card_le_card hsub
    rw [← supportSize_eq, ← hmdef] at hcs
    rw [← supportSize_eq] at hle
    omega
  · have hmK : (m : ℝ) / K ≤ 16 * n := by
      rw [div_le_iff₀ hK0]
      exact_mod_cast hKm
    have hmm' : (m : ℝ) / m' ≤ 4 / 3 := by
      rw [div_le_iff₀ hm'0]
      have : (3 * m : ℝ) ≤ 4 * m' := by exact_mod_cast hm'm
      linarith
    have e : η ^ 2 * m = 4 * 1052676 * n * ((m : ℝ) / m') + 4 * ((m : ℝ) / K) := by
      rw [hηsq, hδsq]
      ring
    rw [e]
    have hn0' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [mul_le_mul_of_nonneg_left hmm' hn0']
  · have hsum : ∑ i, ∑ j, w' i j * swapEnergy p ψ i j =
        ∑ i, ∑ j, w i j * swapEnergy p ψ i j + ∑ i, ∑ j, h i j * swapEnergy p ψ i j := by
      simp only [hw'apply, add_mul, Finset.sum_add_distrib]
    rw [hsum, add_sub_cancel_left]
    exact abs_sum_mul_swapEnergy_le hp hw hhs (by omega : 0 < K) hA hN
      (fun i j hij => (hsupp i j hij).1) habs hδ hspec hη hηsq.ge ψ

end

end B0118
