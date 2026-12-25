module

public import B0114.Flag.AdaptedBasis
public import B0114.Flag.BlockRank

@[expose] public section

namespace B0114

open Matrix

def lowerCount {n l : ℕ} (w : Fin l → Fin n) (a : ℕ) : ℕ :=
  (Finset.univ.filter fun t => (w t).val < a).card

def thresholdWords (n l : ℕ) (J : Finset ℕ) : Finset (Fin l → Fin n) :=
  Finset.univ.filter fun w => ∀ a ∈ J, l * a < n * lowerCount w a

theorem exists_lt_lt_of_mem_thresholdWords {n l : ℕ} {J : Finset ℕ} {w w' : Fin l → Fin n}
    (hw : w ∈ thresholdWords n l J) (hw' : w' ∈ thresholdWords n l J) {a a' : ℕ}
    (ha : a ∈ J) (ha' : a' ∈ J) (hsum : a + a' = n) :
    ∃ t, (w t).val < a' ∧ (w' t).val < a := by
  have h1 := (Finset.mem_filter.mp hw).2 a' ha'
  have h2 := (Finset.mem_filter.mp hw').2 a ha
  have hmul : n * l < n * (lowerCount w a' + lowerCount w' a) := by
    calc n * l = l * a' + l * a := by rw [← hsum]; ring
      _ < n * lowerCount w a' + n * lowerCount w' a := Nat.add_lt_add h1 h2
      _ = n * (lowerCount w a' + lowerCount w' a) := by ring
  have hlt : l < lowerCount w a' + lowerCount w' a := Nat.lt_of_mul_lt_mul_left hmul
  obtain ⟨t, ht⟩ := Finset.inter_nonempty_of_card_lt_card_add_card
    (Finset.subset_univ (Finset.univ.filter fun t => (w t).val < a'))
    (Finset.subset_univ (Finset.univ.filter fun t => (w' t).val < a))
    (by rw [Finset.card_univ, Fintype.card_fin]; exact hlt)
  rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at ht
  exact ⟨t, ht.1.2, ht.2.2⟩

theorem sum_mul_prod_card_le {K : Type*} [Field K] {m p : ℕ} {n : Fin p → ℕ}
    {J : Fin p → Finset ℕ} (hJ : ∀ c, ∀ a ∈ J c, 1 ≤ a ∧ a < n c)
    (fl : Fin m → (c : Fin p) → FlagPair K (n c) (J c)) {b : Fin m → ℕ}
    (M : Matrix (Σ i, Fin (b i)) (Σ i, Fin (b i)) K)
    (hunit : ∀ i, IsUnit (M.submatrix (Sigma.mk i) (Sigma.mk i)))
    (hsupp : ∀ i j, i < j → (∃ x y, M ⟨i, x⟩ ⟨j, y⟩ ≠ 0) →
      ∃ c, ∃ a ∈ J c, ∃ a' ∈ J c, (fl j c).P a = (fl i c).Q a') (l : ℕ) :
    (∑ i, b i) * ∏ c, (thresholdWords (n c) l (J c)).card ≤ M.rank * ∏ c, n c ^ l := by
  classical
  let T : Fin m → Matrix ((c : Fin p) → Fin l → Fin (n c)) ((c : Fin p) → Fin l → Fin (n c)) K :=
    fun i => piKronecker fun c => piKronecker fun _ : Fin l => adaptedMatrix (fl i c)
  have hA : ∀ i c, IsUnit (piKronecker fun _ : Fin l => adaptedMatrix (fl i c)) := fun i c =>
    isUnit_piKronecker _ fun _ => isUnit_adaptedMatrix _ (hJ c)
  have hT : ∀ i, IsUnit (T i) := fun i => isUnit_piKronecker _ (hA i)
  have hTT : ∀ i j, (T i)⁻¹ * T j = piKronecker fun c => piKronecker fun _ : Fin l =>
      (adaptedMatrix (fl i c))⁻¹ * adaptedMatrix (fl j c) := by
    intro i j
    change (piKronecker fun c => piKronecker fun _ : Fin l => adaptedMatrix (fl i c))⁻¹ *
      piKronecker (fun c => piKronecker fun _ : Fin l => adaptedMatrix (fl j c)) = _
    rw [inv_piKronecker _ (hA i), piKronecker_mul]
    congr 1
    funext c
    rw [inv_piKronecker _ fun _ => isUnit_adaptedMatrix _ (hJ c), piKronecker_mul]
  have key := sum_mul_card_le_rank_mul_card M hunit
    (Fintype.piFinset fun c => thresholdWords (n c) l (J c)) T hT (by
      intro i j hij hne w hw w' hw'
      obtain ⟨c, a, ha, a', ha', hP⟩ := hsupp i j hij hne
      have hsum := add_eq_of_P_eq_Q (fl i c) (fl j c) ha ha' (hJ c) hP
      obtain ⟨t, ht1, ht2⟩ := exists_lt_lt_of_mem_thresholdWords
        (Fintype.mem_piFinset.mp hw c) (Fintype.mem_piFinset.mp hw' c) ha ha' hsum
      rw [hTT]
      simp only [piKronecker_apply]
      refine Finset.prod_eq_zero (Finset.mem_univ c)
        (Finset.prod_eq_zero (Finset.mem_univ t) ?_)
      exact inv_mul_adaptedMatrix_eq_zero (fl i c) (fl j c) (hJ c) ha ha' hP _ _ ht2 ht1)
  rw [Fintype.card_piFinset] at key
  simpa only [Fintype.card_pi, Fintype.card_fun, Fintype.card_fin, Finset.prod_const,
    Finset.card_univ] using key

end B0114
