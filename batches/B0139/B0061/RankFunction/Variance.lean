module

public import B0061.RankFunction.Basic
public import B0061.Gradient
public import B0061.Configuration.Kronecker
public import B0061.Interpolation

@[expose] public section

namespace B0061

open Finset Matrix
open scoped Kronecker

section Slices

variable {ι κ : Type*} [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem rowSlice_insert_self (S : Finset (ι × κ)) (i : ι) (y : κ) :
    rowSlice (insert (i, y) S) i = insert y (rowSlice S i) := by
  ext y'
  simp [mem_rowSlice]

theorem rowSlice_insert_of_ne (S : Finset (ι × κ)) {i j : ι} (h : j ≠ i) (y : κ) :
    rowSlice (insert (i, y) S) j = rowSlice S j := by
  ext y'
  simp [mem_rowSlice, h]

theorem rowSlice_erase_self (S : Finset (ι × κ)) (i : ι) (y : κ) :
    rowSlice (S.erase (i, y)) i = (rowSlice S i).erase y := by
  ext y'
  simp [mem_rowSlice]

theorem rowSlice_erase_of_ne (S : Finset (ι × κ)) {i j : ι} (h : j ≠ i) (y : κ) :
    rowSlice (S.erase (i, y)) j = rowSlice S j := by
  ext y'
  simp [mem_rowSlice, h]

theorem rowSlice_univ [Fintype ι] (i : ι) : rowSlice (univ : Finset (ι × κ)) i = univ := by
  ext y
  simp [mem_rowSlice]

theorem rowSlice_empty (i : ι) : rowSlice (∅ : Finset (ι × κ)) i = ∅ := by
  ext y
  simp [mem_rowSlice]

theorem rowSlice_inter_erase (S : Finset (ι × κ)) (i : ι) (y : κ) :
    rowSlice (S ∩ {i} ×ˢ univ.erase y) i = (rowSlice S i).erase y := by
  ext y'
  simp only [mem_rowSlice, Finset.mem_inter, Finset.mem_product, Finset.mem_singleton,
    Finset.mem_erase, Finset.mem_univ, and_true, true_and]
  tauto

omit [Fintype κ] in
theorem colSlice_inter_erase [Fintype ι] (S : Finset (ι × κ)) (i : ι) (y : κ) :
    colSlice (S ∩ (univ.erase i) ×ˢ {y}) y = (colSlice S y).erase i := by
  ext i'
  simp only [mem_colSlice, Finset.mem_inter, Finset.mem_product, Finset.mem_singleton,
    Finset.mem_erase, Finset.mem_univ, and_true]
  tauto

omit [Fintype κ] in
theorem rowSlice_map_prodComm [Fintype ι] (S : Finset (ι × κ)) (y : κ) :
    rowSlice (S.map (Equiv.prodComm ι κ).toEmbedding) y = colSlice S y := by
  ext i
  simp [mem_rowSlice, mem_colSlice, Finset.mem_map_equiv]

theorem grad_sum_rowSlice [Fintype ι] (φ : Finset κ → ℝ) (i : ι) (y : κ)
    (S : Finset (ι × κ)) :
    grad (fun S => ∑ j, φ (rowSlice S j)) (i, y) S = grad φ y (rowSlice S i) := by
  show ∑ j, φ (rowSlice (insert (i, y) S) j) - ∑ j, φ (rowSlice (S.erase (i, y)) j) =
    φ (insert y (rowSlice S i)) - φ ((rowSlice S i).erase y)
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i, rowSlice_insert_self,
    rowSlice_erase_self]
  · intro j _ hj
    rw [rowSlice_insert_of_ne S hj, rowSlice_erase_of_ne S hj, sub_self]
  · intro h
    exact absurd (Finset.mem_univ i) h

omit [Fintype κ] in
theorem grad_map_prodComm {F : Finset (κ × κ) → ℝ}
    (hF : ∀ S, F (S.map (Equiv.prodComm κ κ).toEmbedding) = F S) (i y : κ)
    (S : Finset (κ × κ)) :
    grad F (y, i) (S.map (Equiv.prodComm κ κ).toEmbedding) = grad F (i, y) S := by
  have h1 : insert (y, i) (S.map (Equiv.prodComm κ κ).toEmbedding) =
      (insert (i, y) S).map (Equiv.prodComm κ κ).toEmbedding := by
    rw [Finset.map_insert]
    rfl
  have h2 : (S.map (Equiv.prodComm κ κ).toEmbedding).erase (y, i) =
      (S.erase (i, y)).map (Equiv.prodComm κ κ).toEmbedding := by
    rw [Finset.map_erase]
    rfl
  unfold grad
  rw [h1, h2, hF, hF]

end Slices

private theorem sq_sub_le_abs_add {X Y F : ℝ} (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hY0 : 0 ≤ Y)
    (hY1 : Y ≤ 1) : (X - Y) ^ 2 ≤ |F - X| + |F - Y| := by
  have h1 := le_abs_self (F - X)
  have h2 := neg_abs_le (F - X)
  have h3 := le_abs_self (F - Y)
  have h4 := neg_abs_le (F - Y)
  rcases le_total Y X with h | h
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hX1),
      mul_nonneg (sub_nonneg.mpr h) hY0]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hY1),
      mul_nonneg (sub_nonneg.mpr h) hX0]

section Variance

variable {κ K : Type*} [Fintype κ] [DecidableEq κ] [Field K]

theorem continuous_gainVar (C : Matrix κ κ K) (t : ℝ) : Continuous fun s => gainVar C s t := by
  unfold gainVar
  exact ((continuous_finsetSum _ fun x _ => continuous_bern univ _).div_const _).sub
    ((continuous_meanGain C t).pow 2)

theorem expRank_kron_self_map_prodComm (Q : Matrix κ κ K) (t : ℝ) (S : Finset (κ × κ)) :
    expRank (Q ⊗ₖ Q) t (S.map (Equiv.prodComm κ κ).toEmbedding) = expRank (Q ⊗ₖ Q) t S := by
  have e : (Q ⊗ₖ Q).submatrix (Equiv.prodComm κ κ) (Equiv.prodComm κ κ) = Q ⊗ₖ Q := by
    ext ⟨i, y⟩ ⟨j, z⟩
    simp [mul_comm]
  rw [← expRank_submatrix, e]

theorem expRank_rowSlice_sum_le {Q : Matrix κ κ K} (hQ : IsUnit Q) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (S : Finset (κ × κ)) :
    ∑ i, expRank Q t (rowSlice S i) ≤ expRank (Q ⊗ₖ Q) t S := by
  have h := interpMean_mono (F := fun T : Finset (κ × κ) => (cfgRank (Q ⊗ₖ Q) S T : ℝ))
    (cfgRank_submodular_right (Q ⊗ₖ Q) S) ht0 ht1 (Finset.empty_subset univ)
  rw [interpMean_empty, interpMean_univ] at h
  simp only [cfgRank_kron_rows hQ hQ, Nat.cast_sum] at h
  rw [bern_sum] at h
  exact h

theorem integral_gainVar_le {Q : Matrix κ κ K} (hQ : IsUnit Q) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {η δ : ℝ} (hη : 0 < η) (hη1 : η < 1) (hδ : 0 < δ) (hδη : δ ≤ 1 - η) :
    ∫ u in (0 : ℝ)..1, gainVar Q u t ≤
      2 * η + 2 * δ + 2 / (δ * η) * ∫ s in (0 : ℝ)..1, normExpRank (Q ⊗ₖ Q) s t -
          normExpRank Q s t := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · have h0 : ∀ u, gainVar Q u t = 0 := fun u => by simp [gainVar, meanGain]
    have h1 : ∀ s, normExpRank (Q ⊗ₖ Q) s t - normExpRank Q s t = 0 := fun s =>
        by simp [normExpRank]
    simp only [h0, h1, intervalIntegral.integral_zero, mul_zero, add_zero]
    linarith
  have hn : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have hQQ : IsUnit (Q ⊗ₖ Q) := Matrix.IsUnit.kronecker hQ hQ
  have hX : ∀ (x : κ × κ) (S : Finset (κ × κ)),
      grad (fun S => ∑ i, expRank Q t (rowSlice S i)) x S = marginalGain Q t x.2 (rowSlice S x.1) :=
    fun x S => grad_sum_rowSlice (expRank Q t) x.1 x.2 S
  have hg : Submodular (fun S : Finset (κ × κ) => ∑ i, expRank Q t (rowSlice S i)) :=
    submodular_sum univ fun i _ => submodular_comp_rowSlice (expRank_submodular Q ht0 ht1) i
  have hgrad := integral_grad_diff_le (f := expRank (Q ⊗ₖ Q) t)
    (g := fun S => ∑ i, expRank Q t (rowSlice S i)) (expRank_submodular _ ht0 ht1)
    (expRank_monotone _ ht0 ht1) hg (expRank_rowSlice_sum_le hQ ht0 ht1)
    (fun x S => by rw [hX]; exact (marginalGain_mem_Icc Q ht0 ht1 _ _).1)
    (fun x S => by rw [hX]; exact (marginalGain_mem_Icc Q ht0 ht1 _ _).2) hη hη1 hδ hδη
  have hend : (expRank (Q ⊗ₖ Q) t univ - ∑ i, expRank Q t (rowSlice (univ : Finset (κ × κ)) i)) -
      (expRank (Q ⊗ₖ Q) t ∅ - ∑ i, expRank Q t (rowSlice (∅ : Finset (κ × κ)) i)) = 0 := by
    simp only [rowSlice_univ, rowSlice_empty, expRank_univ, expRank_empty hQQ, expRank_empty hQ,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
    ring
  have hint_eq : ∀ s, bern s univ
      (fun S => expRank (Q ⊗ₖ Q) t S - ∑ i, expRank Q t (rowSlice S i)) /
      Fintype.card (κ × κ) = normExpRank (Q ⊗ₖ Q) s t - normExpRank Q s t := by
    intro s
    rw [bern_sub, bern_sum_rowSlice s (fun _ => expRank Q t), Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    unfold normExpRank
    rw [sub_div, Fintype.card_prod, Nat.cast_mul, hn.ne'.isUnit.mul_div_mul_left]
  rw [hend, zero_div, zero_add] at hgrad
  simp only [hint_eq] at hgrad
  have hfσ : ∀ S : Finset (κ × κ),
      expRank (Q ⊗ₖ Q) t (S.map (Equiv.prodComm κ κ).toEmbedding) = expRank (Q ⊗ₖ Q) t S :=
    expRank_kron_self_map_prodComm Q t
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) 1, gainVar Q s t ≤
      (∑ x, bern s univ (fun S => |grad (expRank (Q ⊗ₖ Q) t) x S -
        grad (fun S => ∑ i, expRank Q t (rowSlice S i)) x S|)) / Fintype.card (κ × κ) := by
    intro s hs
    simp only [hX, Fintype.sum_prod_type]
    rw [Fintype.card_prod, Nat.cast_mul, le_div_iff₀ (mul_pos hn hn)]
    have hsym1 : ∀ i y : κ,
        bern s univ (fun S => |grad (expRank (Q ⊗ₖ Q) t) (i, y) S - marginalGain Q t i
            (colSlice S y)|) =
        bern s univ (fun S => |grad (expRank (Q ⊗ₖ Q) t) (y, i) S - marginalGain Q t i
            (rowSlice S y)|) := by
      intro i y
      calc bern s univ (fun S => |grad (expRank (Q ⊗ₖ Q) t) (i, y) S - marginalGain Q t i
          (colSlice S y)|)
          = bern s univ (fun S : Finset (κ × κ) =>
              |grad (expRank (Q ⊗ₖ Q) t) (y, i) (S.map (Equiv.prodComm κ κ).toEmbedding) -
                marginalGain Q t i (rowSlice (S.map (Equiv.prodComm κ κ).toEmbedding) y)|) :=
            bern_congr fun S _ => by rw [grad_map_prodComm hfσ, rowSlice_map_prodComm]
        _ = bern s univ (fun S => |grad (expRank (Q ⊗ₖ Q) t) (y, i) S - marginalGain Q t i
            (rowSlice S y)|) :=
            (bern_finsetCongr (Equiv.prodComm κ κ) s
              (fun S => |grad (expRank (Q ⊗ₖ Q) t) (y, i) S - marginalGain Q t i
                  (rowSlice S y)|)).symm
    have hsym : ∑ i, ∑ y,
        bern s univ (fun S => |grad (expRank (Q ⊗ₖ Q) t) (i, y) S - marginalGain Q t i
            (colSlice S y)|) =
        ∑ i, ∑ y,
          bern s univ (fun S => |grad (expRank (Q ⊗ₖ Q) t) (i, y) S - marginalGain Q t y
              (rowSlice S i)|) := by
      calc ∑ i, ∑ y,
            bern s univ (fun S => |grad (expRank (Q ⊗ₖ Q) t) (i, y) S - marginalGain Q t i
                (colSlice S y)|)
          = ∑ i, ∑ y,
            bern s univ (fun S => |grad (expRank (Q ⊗ₖ Q) t) (y, i) S - marginalGain Q t i
                (rowSlice S y)|) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => hsym1 i y
        _ = _ := Finset.sum_comm
    have hV : ∑ i, ∑ y, bern s univ (fun S : Finset (κ × κ) =>
          (marginalGain Q t y (rowSlice S i) - marginalGain Q t i (colSlice S y)) ^ 2) ≤
        ∑ i, ∑ y,
          bern s univ (fun S => |grad (expRank (Q ⊗ₖ Q) t) (i, y) S - marginalGain Q t y
              (rowSlice S i)|) +
        ∑ i, ∑ y,
          bern s univ (fun S => |grad (expRank (Q ⊗ₖ Q) t) (i, y) S - marginalGain Q t i
              (colSlice S y)|) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [← bern_add]
      refine bern_mono hs.1 hs.2 fun S _ => ?_
      exact sq_sub_le_abs_add (marginalGain_mem_Icc Q ht0 ht1 _ _).1
          (marginalGain_mem_Icc Q ht0 ht1 _ _).2
        (marginalGain_mem_Icc Q ht0 ht1 _ _).1 (marginalGain_mem_Icc Q ht0 ht1 _ _).2
    have hind : ∀ i y : κ, bern s univ (fun S : Finset (κ × κ) =>
        marginalGain Q t y (rowSlice S i) * marginalGain Q t i (colSlice S y)) =
        bern s univ (marginalGain Q t y) * bern s univ (marginalGain Q t i) := by
      intro i y
      have hP : ∀ S : Finset (κ × κ),
          marginalGain Q t y (rowSlice (S ∩ {i} ×ˢ univ.erase y) i) = marginalGain Q t y
              (rowSlice S i) :=
        fun S => by
          rw [rowSlice_inter_erase]
          unfold marginalGain
          exact grad_erase _ _ _
      have hQ' : ∀ S : Finset (κ × κ),
          marginalGain Q t i (colSlice (S ∩ (univ.erase i) ×ˢ {y}) y) = marginalGain Q t i
              (colSlice S y) :=
        fun S => by
          rw [colSlice_inter_erase]
          unfold marginalGain
          exact grad_erase _ _ _
      have hdisj : Disjoint ({i} ×ˢ univ.erase y : Finset (κ × κ)) ((univ.erase i) ×ˢ {y}) :=
        Finset.disjoint_product.mpr
          (Or.inl (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase i univ)))
      calc bern s univ (fun S : Finset (κ × κ) =>
            marginalGain Q t y (rowSlice S i) * marginalGain Q t i (colSlice S y))
          = bern s univ (fun S : Finset (κ × κ) =>
              marginalGain Q t y (rowSlice (S ∩ {i} ×ˢ univ.erase y) i) *
                marginalGain Q t i (colSlice (S ∩ (univ.erase i) ×ˢ {y}) y)) :=
            bern_congr fun S _ => by rw [hP S, hQ' S]
        _ = bern s univ (fun S : Finset (κ × κ) =>
              marginalGain Q t y (rowSlice (S ∩ {i} ×ˢ univ.erase y) i)) *
            bern s univ (fun S : Finset (κ × κ) =>
              marginalGain Q t i (colSlice (S ∩ (univ.erase i) ×ˢ {y}) y)) :=
            bern_mul_inter (Finset.subset_univ _) (Finset.subset_univ _) hdisj s
              (fun U => marginalGain Q t y (rowSlice U i))
                  (fun U => marginalGain Q t i (colSlice U y))
        _ = bern s univ (marginalGain Q t y) * bern s univ (marginalGain Q t i) := by
            simp only [hP, hQ']
            rw [bern_rowSlice s i (marginalGain Q t y), bern_colSlice s y (marginalGain Q t i)]
    have hpair : ∀ i y : κ, bern s univ (fun S : Finset (κ × κ) =>
        (marginalGain Q t y (rowSlice S i) - marginalGain Q t i (colSlice S y)) ^ 2) =
        bern s univ (fun S => marginalGain Q t y S ^ 2) + bern s univ
            (fun S => marginalGain Q t i S ^ 2) -
          2 * (bern s univ (marginalGain Q t y) * bern s univ (marginalGain Q t i)) := by
      intro i y
      have e : ∀ S : Finset (κ × κ),
          (marginalGain Q t y (rowSlice S i) - marginalGain Q t i (colSlice S y)) ^ 2 =
          marginalGain Q t y (rowSlice S i) ^ 2 + marginalGain Q t i (colSlice S y) ^ 2 -
            2 * (marginalGain Q t y (rowSlice S i) * marginalGain Q t i (colSlice S y)) :=
                fun S => by ring
      rw [bern_congr fun S _ => e S, bern_sub, bern_add, bern_const_mul, hind i y,
        bern_rowSlice s i (fun S' => marginalGain Q t y S' ^ 2),
        bern_colSlice s y (fun S' => marginalGain Q t i S' ^ 2)]
    have hVq : ∑ i, ∑ y, bern s univ (fun S : Finset (κ × κ) =>
          (marginalGain Q t y (rowSlice S i) - marginalGain Q t i (colSlice S y)) ^ 2) =
        2 * (gainVar Q s t * (Fintype.card κ * Fintype.card κ)) := by
      simp only [hpair]
      obtain ⟨A, hA⟩ : ∃ A : κ → ℝ, ∀ x, A x = bern s univ (fun S => marginalGain Q t x S ^ 2) :=
        ⟨_, fun _ => rfl⟩
      obtain ⟨B, hB⟩ : ∃ B : κ → ℝ, ∀ x, B x = bern s univ (marginalGain Q t x) := ⟨_, fun _ => rfl⟩
      have hq : gainVar Q s t = (∑ x, A x) / Fintype.card κ -
          ((∑ x, B x) / Fintype.card κ) ^ 2 := by
        unfold gainVar meanGain
        simp only [hA, hB]
      simp only [← hA, ← hB]
      rw [hq]
      have hin : ∀ i, ∑ y, (A y + A i - 2 * (B y * B i)) =
          (∑ y, A y) + Fintype.card κ * A i - 2 * ((∑ y, B y) * B i) := fun i => by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      simp only [hin]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      have e : ((∑ x, A x) / Fintype.card κ - ((∑ x, B x) / Fintype.card κ) ^ 2) *
          (Fintype.card κ * Fintype.card κ) =
          Fintype.card κ * (∑ x, A x) - (∑ x, B x) * (∑ x, B x) := by
        rw [sub_mul, div_pow, ← mul_assoc, div_mul_cancel₀ _ hn.ne', ← sq,
          div_mul_cancel₀ _ (pow_ne_zero 2 hn.ne')]
        ring
      rw [e]
      ring
    linarith
  have hDc : Continuous fun s => (∑ x, bern s univ (fun S => |grad (expRank (Q ⊗ₖ Q) t) x S -
      grad (fun S => ∑ i, expRank Q t (rowSlice S i)) x S|)) / Fintype.card (κ × κ) :=
    (continuous_finsetSum _ fun x _ => continuous_bern univ _).div_const _
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
    ((continuous_gainVar Q t).intervalIntegrable 0 1) (hDc.intervalIntegrable 0 1) hpt
  exact hmono.trans hgrad

end Variance

end B0061
