module

public import B0157.Product
public import B0061.KroneckerPower
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace B0157

open Finset Matrix B0034.Statements B0061.Statements B0061 B0157.Statements
open scoped Kronecker

variable {K : Type*} [Field K]

theorem sq_sub_le_abs_add {X Y F : ℝ} (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hY0 : 0 ≤ Y)
    (hY1 : Y ≤ 1) : (X - Y) ^ 2 ≤ |F - X| + |F - Y| := by
  have h1 : |X - Y| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  calc (X - Y) ^ 2 = |X - Y| * |X - Y| := by rw [← sq, sq_abs]
    _ ≤ 1 * |X - Y| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ = |(F - Y) - (F - X)| := by rw [one_mul]; congr 1; ring
    _ ≤ |F - Y| + |F - X| := abs_sub _ _
    _ = |F - X| + |F - Y| := add_comm _ _

theorem mul_sub_sq_div_le {n₁ n₂ a b u v : ℝ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hJ : v ^ 2 ≤ n₁ * b) :
    n₁ * n₂ * (a / n₂ - (u / n₂) ^ 2) ≤ n₁ * a + n₂ * b - 2 * (u * v) := by
  have e1 : n₁ * n₂ * (a / n₂ - (u / n₂) ^ 2) = n₁ * a - n₁ * u ^ 2 / n₂ := by
    field_simp
  have h5 : 0 ≤ n₁ * (n₂ ^ 2 * b - 2 * n₂ * u * v + n₁ * u ^ 2) := by
    nlinarith [sq_nonneg (n₂ * v - n₁ * u), mul_le_mul_of_nonneg_left hJ (sq_nonneg n₂)]
  have h6 : 0 ≤ n₂ ^ 2 * b - 2 * n₂ * u * v + n₁ * u ^ 2 :=
    (mul_nonneg_iff_of_pos_left hn₁).mp h5
  have e2 : n₂ * b - 2 * (u * v) + n₁ * u ^ 2 / n₂ =
      (n₂ ^ 2 * b - 2 * n₂ * u * v + n₁ * u ^ 2) / n₂ := by
    field_simp
  have h7 : 0 ≤ n₂ * b - 2 * (u * v) + n₁ * u ^ 2 / n₂ := by
    rw [e2]
    exact div_nonneg h6 hn₂.le
  rw [e1]
  linarith

section Variance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem sq_sum_bern_marginalGain_le (C : Matrix ι ι K) {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (∑ x, bern s univ (marginalGain C t x)) ^ 2 ≤
      Fintype.card ι * ∑ x, bern s univ (fun S => marginalGain C t x S ^ 2) := by
  have h : ∀ c : ℝ, 0 ≤ ∑ x, bern s univ (fun S => (marginalGain C t x S - c) ^ 2) := fun c =>
    Finset.sum_nonneg fun x _ => bern_nonneg hs0 hs1 fun S _ => sq_nonneg _
  have e : ∀ c : ℝ, ∑ x, bern s univ (fun S => (marginalGain C t x S - c) ^ 2) =
      ∑ x, bern s univ (fun S => marginalGain C t x S ^ 2) -
        2 * c * ∑ x, bern s univ (marginalGain C t x) + Fintype.card ι * c ^ 2 := by
    intro c
    have e1 : ∀ x, bern s univ (fun S => (marginalGain C t x S - c) ^ 2) =
        bern s univ (fun S => marginalGain C t x S ^ 2) -
          2 * c * bern s univ (marginalGain C t x) + c ^ 2 := by
      intro x
      have e0 : ∀ S ⊆ (univ : Finset ι), (marginalGain C t x S - c) ^ 2 =
          (marginalGain C t x S ^ 2 - 2 * c * marginalGain C t x S) + c ^ 2 :=
        fun S _ => by ring
      rw [bern_congr e0, bern_add, bern_sub, bern_const_mul, bern_const]
    rw [Finset.sum_congr rfl fun x _ => e1 x, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    have h0 := h ((∑ x, bern s univ (marginalGain C t x)) / Fintype.card ι)
    rw [e] at h0
    have key : ∑ x, bern s univ (fun S => marginalGain C t x S ^ 2) -
        2 * ((∑ x, bern s univ (marginalGain C t x)) / Fintype.card ι) *
          ∑ x, bern s univ (marginalGain C t x) +
        Fintype.card ι * ((∑ x, bern s univ (marginalGain C t x)) / Fintype.card ι) ^ 2 =
        ∑ x, bern s univ (fun S => marginalGain C t x S ^ 2) -
          (∑ x, bern s univ (marginalGain C t x)) ^ 2 / Fintype.card ι := by
      field_simp
      ring
    rw [key] at h0
    have h1 : (∑ x, bern s univ (marginalGain C t x)) ^ 2 / Fintype.card ι ≤
        ∑ x, bern s univ (fun S => marginalGain C t x S ^ 2) := by linarith
    rw [div_le_iff₀ hn] at h1
    linarith

theorem gainVar_le_quarter (C : Matrix ι ι K) {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : gainVar C s t ≤ 1 / 4 := by
  have h := meanGain_mul_one_sub C s t
  have hv := (bernGainVar_mem_Icc C hs0 hs1 ht0 ht1).1
  nlinarith [sq_nonneg (meanGain C s t - 1 / 2)]

end Variance

section Kronecker

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]

theorem expRank_kron_rowSlice_sum_le {P : Matrix ι₁ ι₁ K} (hP : IsUnit P) {Q : Matrix ι₂ ι₂ K}
    (hQ : IsUnit Q) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (S : Finset (ι₁ × ι₂)) :
    ∑ i, expRank Q t (rowSlice S i) ≤ expRank (P ⊗ₖ Q) t S := by
  have h := interpMean_mono (F := fun T : Finset (ι₁ × ι₂) => (cfgRank (P ⊗ₖ Q) S T : ℝ))
    (cfgRank_submodular_right (P ⊗ₖ Q) S) ht0 ht1 (Finset.empty_subset univ)
  rw [interpMean_empty, interpMean_univ] at h
  simp only [cfgRank_kron_rows hP hQ, Nat.cast_sum] at h
  rw [bern_sum] at h
  exact h

theorem integral_abs_grad_sub_rowSlice_le [Nonempty ι₁] [Nonempty ι₂] {P : Matrix ι₁ ι₁ K}
    (hP : IsUnit P) {Q : Matrix ι₂ ι₂ K} (hQ : IsUnit Q) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {η δ : ℝ} (hη : 0 < η) (hη1 : η < 1) (hδ : 0 < δ) (hδη : δ ≤ 1 - η) :
    ∫ s in (0 : ℝ)..1, (∑ x, bern s univ (fun S => |grad (expRank (P ⊗ₖ Q) t) x S -
        marginalGain Q t x.2 (rowSlice S x.1)|)) / Fintype.card (ι₁ × ι₂) ≤
      2 * η + 2 * δ + 2 / (δ * η) * ∫ s in (0 : ℝ)..1, normExpRank (P ⊗ₖ Q) s t -
        normExpRank Q s t := by
  have hn₁ : (0 : ℝ) < Fintype.card ι₁ := Nat.cast_pos.mpr Fintype.card_pos
  have hPQ : IsUnit (P ⊗ₖ Q) := Matrix.IsUnit.kronecker hP hQ
  have hX : ∀ (x : ι₁ × ι₂) (S : Finset (ι₁ × ι₂)),
      grad (fun S => ∑ i, expRank Q t (rowSlice S i)) x S =
        marginalGain Q t x.2 (rowSlice S x.1) :=
    fun x S => grad_sum_rowSlice (expRank Q t) x.1 x.2 S
  have hg : Submodular (fun S : Finset (ι₁ × ι₂) => ∑ i, expRank Q t (rowSlice S i)) :=
    submodular_sum univ fun i _ => submodular_comp_rowSlice (expRank_submodular Q ht0 ht1) i
  have hgrad := integral_grad_diff_le (f := expRank (P ⊗ₖ Q) t)
    (g := fun S => ∑ i, expRank Q t (rowSlice S i)) (expRank_submodular _ ht0 ht1)
    (expRank_monotone _ ht0 ht1) hg (expRank_kron_rowSlice_sum_le hP hQ ht0 ht1)
    (fun x S => by rw [hX]; exact (marginalGain_mem_Icc Q ht0 ht1 _ _).1)
    (fun x S => by rw [hX]; exact (marginalGain_mem_Icc Q ht0 ht1 _ _).2) hη hη1 hδ hδη
  have hend : (expRank (P ⊗ₖ Q) t univ -
      ∑ i, expRank Q t (rowSlice (univ : Finset (ι₁ × ι₂)) i)) -
      (expRank (P ⊗ₖ Q) t ∅ - ∑ i, expRank Q t (rowSlice (∅ : Finset (ι₁ × ι₂)) i)) = 0 := by
    simp only [rowSlice_univ, rowSlice_empty, expRank_univ, expRank_empty hPQ, expRank_empty hQ,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
    ring
  have hint_eq : ∀ s, bern s univ
      (fun S => expRank (P ⊗ₖ Q) t S - ∑ i, expRank Q t (rowSlice S i)) /
      Fintype.card (ι₁ × ι₂) = normExpRank (P ⊗ₖ Q) s t - normExpRank Q s t := by
    intro s
    rw [bern_sub, bern_sum_rowSlice s (fun _ => expRank Q t), Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    unfold normExpRank
    rw [sub_div, Fintype.card_prod, Nat.cast_mul, hn₁.ne'.isUnit.mul_div_mul_left]
  rw [hend, zero_div, zero_add] at hgrad
  simp only [hint_eq, hX] at hgrad
  exact hgrad

omit [Fintype ι₁] [Fintype ι₂] in
theorem grad_map_prodComm' {F : Finset (ι₁ × ι₂) → ℝ} {G : Finset (ι₂ × ι₁) → ℝ}
    (hF : ∀ S, G (S.map (Equiv.prodComm ι₁ ι₂).toEmbedding) = F S) (i : ι₁) (y : ι₂)
    (S : Finset (ι₁ × ι₂)) :
    grad G (y, i) (S.map (Equiv.prodComm ι₁ ι₂).toEmbedding) = grad F (i, y) S := by
  have h1 : insert (y, i) (S.map (Equiv.prodComm ι₁ ι₂).toEmbedding) =
      (insert (i, y) S).map (Equiv.prodComm ι₁ ι₂).toEmbedding := by
    rw [Finset.map_insert]
    rfl
  have h2 : (S.map (Equiv.prodComm ι₁ ι₂).toEmbedding).erase (y, i) =
      (S.erase (i, y)).map (Equiv.prodComm ι₁ ι₂).toEmbedding := by
    rw [Finset.map_erase]
    rfl
  unfold grad
  rw [h1, h2, hF, hF]

theorem sum_bern_abs_grad_colSlice (P : Matrix ι₁ ι₁ K) (Q : Matrix ι₂ ι₂ K) (s t : ℝ) :
    ∑ i, ∑ y, bern s univ (fun S : Finset (ι₁ × ι₂) =>
        |grad (expRank (P ⊗ₖ Q) t) (i, y) S - marginalGain P t i (colSlice S y)|) =
      ∑ x : ι₂ × ι₁, bern s univ (fun S => |grad (expRank (Q ⊗ₖ P) t) x S -
        marginalGain P t x.2 (rowSlice S x.1)|) := by
  have hF : ∀ S : Finset (ι₁ × ι₂),
      expRank (Q ⊗ₖ P) t (S.map (Equiv.prodComm ι₁ ι₂).toEmbedding) = expRank (P ⊗ₖ Q) t S :=
    fun S => by rw [← expRank_submatrix, kronecker_submatrix_prodComm]
  have h1 : ∀ (i : ι₁) (y : ι₂), bern s univ (fun S : Finset (ι₁ × ι₂) =>
      |grad (expRank (P ⊗ₖ Q) t) (i, y) S - marginalGain P t i (colSlice S y)|) =
      bern s univ (fun S : Finset (ι₂ × ι₁) =>
        |grad (expRank (Q ⊗ₖ P) t) (y, i) S - marginalGain P t i (rowSlice S y)|) := by
    intro i y
    calc bern s univ (fun S : Finset (ι₁ × ι₂) =>
          |grad (expRank (P ⊗ₖ Q) t) (i, y) S - marginalGain P t i (colSlice S y)|)
        = bern s univ (fun S : Finset (ι₁ × ι₂) =>
            |grad (expRank (Q ⊗ₖ P) t) (y, i) (S.map (Equiv.prodComm ι₁ ι₂).toEmbedding) -
              marginalGain P t i (rowSlice (S.map (Equiv.prodComm ι₁ ι₂).toEmbedding) y)|) :=
          bern_congr fun S _ => by rw [grad_map_prodComm' hF, rowSlice_map_prodComm]
      _ = bern s univ (fun S : Finset (ι₂ × ι₁) =>
            |grad (expRank (Q ⊗ₖ P) t) (y, i) S - marginalGain P t i (rowSlice S y)|) :=
          (bern_finsetCongr (Equiv.prodComm ι₁ ι₂) s
            (fun S => |grad (expRank (Q ⊗ₖ P) t) (y, i) S -
              marginalGain P t i (rowSlice S y)|)).symm
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ => h1 i y

theorem bern_marginalGain_mul_slice (P : Matrix ι₁ ι₁ K) (Q : Matrix ι₂ ι₂ K) (s t : ℝ)
    (i : ι₁) (y : ι₂) :
    bern s univ (fun S : Finset (ι₁ × ι₂) =>
        marginalGain Q t y (rowSlice S i) * marginalGain P t i (colSlice S y)) =
      bern s univ (marginalGain Q t y) * bern s univ (marginalGain P t i) := by
  have hP' : ∀ S : Finset (ι₁ × ι₂),
      marginalGain Q t y (rowSlice (S ∩ {i} ×ˢ univ.erase y) i) =
        marginalGain Q t y (rowSlice S i) := fun S => by
    rw [rowSlice_inter_erase]
    unfold marginalGain
    exact grad_erase _ _ _
  have hQ' : ∀ S : Finset (ι₁ × ι₂),
      marginalGain P t i (colSlice (S ∩ (univ.erase i) ×ˢ {y}) y) =
        marginalGain P t i (colSlice S y) := fun S => by
    rw [colSlice_inter_erase]
    unfold marginalGain
    exact grad_erase _ _ _
  have hdisj : Disjoint ({i} ×ˢ univ.erase y : Finset (ι₁ × ι₂)) ((univ.erase i) ×ˢ {y}) :=
    Finset.disjoint_product.mpr
      (Or.inl (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase i univ)))
  calc bern s univ (fun S : Finset (ι₁ × ι₂) =>
        marginalGain Q t y (rowSlice S i) * marginalGain P t i (colSlice S y))
      = bern s univ (fun S : Finset (ι₁ × ι₂) =>
          marginalGain Q t y (rowSlice (S ∩ {i} ×ˢ univ.erase y) i) *
            marginalGain P t i (colSlice (S ∩ (univ.erase i) ×ˢ {y}) y)) :=
        bern_congr fun S _ => by rw [hP' S, hQ' S]
    _ = bern s univ (fun S : Finset (ι₁ × ι₂) =>
          marginalGain Q t y (rowSlice (S ∩ {i} ×ˢ univ.erase y) i)) *
        bern s univ (fun S : Finset (ι₁ × ι₂) =>
          marginalGain P t i (colSlice (S ∩ (univ.erase i) ×ˢ {y}) y)) :=
        bern_mul_inter (Finset.subset_univ _) (Finset.subset_univ _) hdisj s
          (fun U => marginalGain Q t y (rowSlice U i)) (fun U => marginalGain P t i (colSlice U y))
    _ = bern s univ (marginalGain Q t y) * bern s univ (marginalGain P t i) := by
        simp only [hP', hQ']
        rw [bern_rowSlice s i (marginalGain Q t y), bern_colSlice s y (marginalGain P t i)]

theorem gainVar_le_sum_sq_slice [Nonempty ι₁] [Nonempty ι₂] (P : Matrix ι₁ ι₁ K)
    (Q : Matrix ι₂ ι₂ K) {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (Fintype.card ι₁ : ℝ) * Fintype.card ι₂ * gainVar Q s t ≤
      ∑ i, ∑ y, bern s univ (fun S : Finset (ι₁ × ι₂) =>
        (marginalGain Q t y (rowSlice S i) - marginalGain P t i (colSlice S y)) ^ 2) := by
  have hn₁ : (0 : ℝ) < Fintype.card ι₁ := Nat.cast_pos.mpr Fintype.card_pos
  have hn₂ : (0 : ℝ) < Fintype.card ι₂ := Nat.cast_pos.mpr Fintype.card_pos
  have hpair : ∀ (i : ι₁) (y : ι₂), bern s univ (fun S : Finset (ι₁ × ι₂) =>
      (marginalGain Q t y (rowSlice S i) - marginalGain P t i (colSlice S y)) ^ 2) =
      bern s univ (fun S => marginalGain Q t y S ^ 2) +
        bern s univ (fun S => marginalGain P t i S ^ 2) -
        2 * (bern s univ (marginalGain Q t y) * bern s univ (marginalGain P t i)) := by
    intro i y
    have e : ∀ S ⊆ (univ : Finset (ι₁ × ι₂)),
        (marginalGain Q t y (rowSlice S i) - marginalGain P t i (colSlice S y)) ^ 2 =
        marginalGain Q t y (rowSlice S i) ^ 2 + marginalGain P t i (colSlice S y) ^ 2 -
          2 * (marginalGain Q t y (rowSlice S i) * marginalGain P t i (colSlice S y)) :=
      fun S _ => by ring
    rw [bern_congr e, bern_sub, bern_add, bern_const_mul, bern_marginalGain_mul_slice,
      bern_rowSlice s i (fun S' => marginalGain Q t y S' ^ 2),
      bern_colSlice s y (fun S' => marginalGain P t i S' ^ 2)]
  have hJ := sq_sum_bern_marginalGain_le P (t := t) hs0 hs1
  simp only [hpair]
  obtain ⟨AQ, hAQ⟩ : ∃ AQ : ι₂ → ℝ, ∀ y, AQ y = bern s univ (fun S => marginalGain Q t y S ^ 2) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨BQ, hBQ⟩ : ∃ BQ : ι₂ → ℝ, ∀ y, BQ y = bern s univ (marginalGain Q t y) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨AP, hAP⟩ : ∃ AP : ι₁ → ℝ, ∀ i, AP i = bern s univ (fun S => marginalGain P t i S ^ 2) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨BP, hBP⟩ : ∃ BP : ι₁ → ℝ, ∀ i, BP i = bern s univ (marginalGain P t i) :=
    ⟨_, fun _ => rfl⟩
  have hq : gainVar Q s t = (∑ y, AQ y) / Fintype.card ι₂ -
      ((∑ y, BQ y) / Fintype.card ι₂) ^ 2 := by
    unfold gainVar meanGain
    simp only [hAQ, hBQ]
  simp only [← hAQ, ← hBQ, ← hAP, ← hBP] at hJ ⊢
  rw [hq]
  have hin : ∀ i, ∑ y, (AQ y + AP i - 2 * (BQ y * BP i)) =
      (∑ y, AQ y) + Fintype.card ι₂ * AP i - 2 * ((∑ y, BQ y) * BP i) := fun i => by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  simp only [hin]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  exact mul_sub_sq_div_le hn₁ hn₂ hJ

theorem integral_gainVar_le_kron [Nonempty ι₁] [Nonempty ι₂] {P : Matrix ι₁ ι₁ K}
    (hP : IsUnit P) {Q : Matrix ι₂ ι₂ K} (hQ : IsUnit Q) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {η δ : ℝ} (hη : 0 < η) (hη1 : η < 1) (hδ : 0 < δ) (hδη : δ ≤ 1 - η) :
    ∫ u in (0 : ℝ)..1, gainVar Q u t ≤
      4 * η + 4 * δ + 2 / (δ * η) *
        ((∫ s in (0 : ℝ)..1, normExpRank (P ⊗ₖ Q) s t - normExpRank Q s t) +
          ∫ s in (0 : ℝ)..1, normExpRank (P ⊗ₖ Q) s t - normExpRank P s t) := by
  have hn₁ : (0 : ℝ) < Fintype.card ι₁ := Nat.cast_pos.mpr Fintype.card_pos
  have hn₂ : (0 : ℝ) < Fintype.card ι₂ := Nat.cast_pos.mpr Fintype.card_pos
  have h1 := integral_abs_grad_sub_rowSlice_le hP hQ ht0 ht1 hη hη1 hδ hδη
  have h2 := integral_abs_grad_sub_rowSlice_le hQ hP ht0 ht1 hη hη1 hδ hδη
  simp only [normExpRank_kronecker_comm P Q] at h2
  set D₁ : ℝ → ℝ := fun s => (∑ x, bern s univ (fun S => |grad (expRank (P ⊗ₖ Q) t) x S -
    marginalGain Q t x.2 (rowSlice S x.1)|)) / Fintype.card (ι₁ × ι₂) with hD₁
  set D₂ : ℝ → ℝ := fun s => (∑ x, bern s univ (fun S => |grad (expRank (Q ⊗ₖ P) t) x S -
    marginalGain P t x.2 (rowSlice S x.1)|)) / Fintype.card (ι₂ × ι₁) with hD₂
  have hc₁ : Continuous D₁ := (continuous_finsetSum _ fun x _ => continuous_bern univ _).div_const _
  have hc₂ : Continuous D₂ := (continuous_finsetSum _ fun x _ => continuous_bern univ _).div_const _
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) 1, gainVar Q s t ≤ D₁ s + D₂ s := by
    intro s hs
    have hV : ∑ i, ∑ y, bern s univ (fun S : Finset (ι₁ × ι₂) =>
          (marginalGain Q t y (rowSlice S i) - marginalGain P t i (colSlice S y)) ^ 2) ≤
        ∑ i, ∑ y, bern s univ (fun S : Finset (ι₁ × ι₂) =>
          |grad (expRank (P ⊗ₖ Q) t) (i, y) S - marginalGain Q t y (rowSlice S i)|) +
        ∑ i, ∑ y, bern s univ (fun S : Finset (ι₁ × ι₂) =>
          |grad (expRank (P ⊗ₖ Q) t) (i, y) S - marginalGain P t i (colSlice S y)|) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [← bern_add]
      refine bern_mono hs.1 hs.2 fun S _ => ?_
      exact sq_sub_le_abs_add (marginalGain_mem_Icc Q ht0 ht1 _ _).1
        (marginalGain_mem_Icc Q ht0 ht1 _ _).2 (marginalGain_mem_Icc P ht0 ht1 _ _).1
        (marginalGain_mem_Icc P ht0 ht1 _ _).2
    have hVq := gainVar_le_sum_sq_slice P Q (t := t) hs.1 hs.2
    rw [sum_bern_abs_grad_colSlice P Q s t] at hV
    have e₁ : D₁ s * ((Fintype.card ι₁ : ℝ) * Fintype.card ι₂) =
        ∑ i, ∑ y, bern s univ (fun S : Finset (ι₁ × ι₂) =>
          |grad (expRank (P ⊗ₖ Q) t) (i, y) S - marginalGain Q t y (rowSlice S i)|) := by
      rw [hD₁]
      simp only
      rw [Fintype.card_prod, Nat.cast_mul, div_mul_cancel₀ _ (mul_pos hn₁ hn₂).ne',
        Fintype.sum_prod_type]
    have e₂ : D₂ s * ((Fintype.card ι₁ : ℝ) * Fintype.card ι₂) =
        ∑ x : ι₂ × ι₁, bern s univ (fun S => |grad (expRank (Q ⊗ₖ P) t) x S -
          marginalGain P t x.2 (rowSlice S x.1)|) := by
      rw [hD₂]
      simp only
      rw [Fintype.card_prod, Nat.cast_mul, mul_comm (Fintype.card ι₂ : ℝ),
        div_mul_cancel₀ _ (mul_pos hn₁ hn₂).ne']
    have hM : (0 : ℝ) < Fintype.card ι₁ * Fintype.card ι₂ := mul_pos hn₁ hn₂
    have key : gainVar Q s t * ((Fintype.card ι₁ : ℝ) * Fintype.card ι₂) ≤
        (D₁ s + D₂ s) * ((Fintype.card ι₁ : ℝ) * Fintype.card ι₂) := by
      rw [add_mul, e₁, e₂]
      linarith
    exact le_of_mul_le_mul_right key hM
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
    ((continuous_gainVar Q t).intervalIntegrable 0 1) ((hc₁.add hc₂).intervalIntegrable 0 1) hpt
  have hadd : ∫ u in (0 : ℝ)..1, (D₁ + D₂) u =
      (∫ u in (0 : ℝ)..1, D₁ u) + ∫ u in (0 : ℝ)..1, D₂ u :=
    intervalIntegral.integral_add (hc₁.intervalIntegrable 0 1) (hc₂.intervalIntegrable 0 1)
  rw [hadd] at hmono
  have h1' : ∫ s in (0 : ℝ)..1, D₁ s ≤ 2 * η + 2 * δ + 2 / (δ * η) *
      ∫ s in (0 : ℝ)..1, normExpRank (P ⊗ₖ Q) s t - normExpRank Q s t := h1
  have h2' : ∫ s in (0 : ℝ)..1, D₂ s ≤ 2 * η + 2 * δ + 2 / (δ * η) *
      ∫ s in (0 : ℝ)..1, normExpRank (P ⊗ₖ Q) s t - normExpRank P s t := h2
  rw [mul_add]
  linarith

theorem integral_gainVar_le_cbrt [Nonempty ι₁] [Nonempty ι₂] {P : Matrix ι₁ ι₁ K}
    (hP : IsUnit P) {Q : Matrix ι₂ ι₂ K} (hQ : IsUnit Q) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hεQ : ∫ s in (0 : ℝ)..1, normExpRank (P ⊗ₖ Q) s t - normExpRank Q s t ≤ Δ)
    (hεP : ∫ s in (0 : ℝ)..1, normExpRank (P ⊗ₖ Q) s t - normExpRank P s t ≤ Δ) :
    ∫ u in (0 : ℝ)..1, gainVar Q u t ≤ 12 * Δ ^ ((1 : ℝ) / 3) := by
  have hb : ∀ η δ : ℝ, 0 < η → η < 1 → 0 < δ → δ ≤ 1 - η →
      ∫ u in (0 : ℝ)..1, gainVar Q u t ≤ 4 * η + 4 * δ + 2 / (δ * η) * (2 * Δ) := by
    intro η δ hη hη1 hδ hδη
    have h := integral_gainVar_le_kron hP hQ ht0 ht1 hη hη1 hδ hδη
    have hc : 0 ≤ 2 / (δ * η) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hεQ hεP) hc]
  rcases hΔ.eq_or_lt with h0 | hpos
  · subst h0
    rw [Real.zero_rpow (by norm_num), mul_zero]
    by_contra hcon
    push Not at hcon
    set q := ∫ u in (0 : ℝ)..1, gainVar Q u t
    have hx : 0 < min (1 / 2) (q / 16) := lt_min (by norm_num) (by linarith)
    have h := hb (min (1 / 2) (q / 16)) (min (1 / 2) (q / 16)) hx
      (lt_of_le_of_lt (min_le_left _ _) (by norm_num)) hx
      (by linarith [min_le_left (1 / 2 : ℝ) (q / 16)])
    have h16 := min_le_right (1 / 2 : ℝ) (q / 16)
    rw [mul_zero, mul_zero, add_zero] at h
    linarith
  · rcases le_or_gt Δ (1 / 8) with hsmall | hlarge
    · set c := Δ ^ ((1 : ℝ) / 3) with hc
      have hc0 : 0 < c := Real.rpow_pos_of_pos hpos _
      have hc3 : c ^ 3 = Δ := by
        rw [hc, ← Real.rpow_natCast, ← Real.rpow_mul hΔ]
        norm_num
      have hc12 : c ≤ 1 / 2 := by
        by_contra hcon
        push Not at hcon
        have : (1 / 2 : ℝ) ^ 3 < c ^ 3 := by
          exact pow_lt_pow_left₀ hcon (by norm_num) (by norm_num)
        rw [hc3] at this
        norm_num at this
        linarith
      have h := hb c c hc0 (by linarith) hc0 (by linarith)
      have e : 2 / (c * c) * (2 * Δ) = 4 * c := by
        rw [← hc3, div_mul_eq_mul_div, div_eq_iff (mul_pos hc0 hc0).ne']
        ring
      rw [e] at h
      linarith
    · have h14 : ∫ u in (0 : ℝ)..1, gainVar Q u t ≤ 1 / 4 := by
        have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
          ((continuous_gainVar Q t).intervalIntegrable 0 1)
          (continuous_const.intervalIntegrable 0 1)
          (fun u hu => gainVar_le_quarter Q hu.1 hu.2 ht0 ht1)
        simpa using h
      have hge : (1 / 2 : ℝ) ≤ Δ ^ ((1 : ℝ) / 3) := by
        have h8 : ((1 / 8 : ℝ)) ^ ((1 : ℝ) / 3) = 1 / 2 := by
          rw [show (1 / 8 : ℝ) = (1 / 2) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]
          norm_num
        rw [← h8]
        exact Real.rpow_le_rpow (by norm_num) hlarge.le (by norm_num)
      linarith

end Kronecker

end B0157
