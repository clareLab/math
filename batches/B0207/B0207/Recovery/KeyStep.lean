module

public import B0207.Recovery.LevelMaps

@[expose] public section

namespace B0207

noncomputable section

open scoped RealInnerProductSpace

theorem isNormingFunctional_smul_of_bound {K : ℕ} {D C : ℝ} (hC : 0 ≤ C) {b : BlockHilbert K}
    (hb : ‖b‖ ≤ C) (hF : ∀ x (j : Fin 2), |⟪b, blockVector K x j⟫ / D| ≤ 1 + C) :
    IsNormingFunctional K D ((2 * (1 + C))⁻¹ • b) := by
  intro y
  have hk : 0 < 2 * (1 + C) := by positivity
  simp only [norm_smul, inner_smul_left, Real.norm_eq_abs, abs_inv, abs_of_pos hk,
    conj_trivial]
  have e : ∀ j : Fin 2, ((2 * (1 + C))⁻¹ * ⟪b, blockVector K y j⟫ / D) ^ 2 =
      (2 * (1 + C))⁻¹ ^ 2 * (⟪b, blockVector K y j⟫ / D) ^ 2 := by
    intro j
    ring
  simp only [e, Fin.sum_univ_two]
  have h0 := pow_le_pow_left₀ (abs_nonneg _) (hF y 0) 2
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (hF y 1) 2
  rw [sq_abs] at h0 h1
  have hb2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
  have hinv : (2 * (1 + C))⁻¹ ^ 2 * (2 * (1 + C)) ^ 2 = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hk.ne', one_pow]
  have : ‖b‖ ^ 2 + (⟪b, blockVector K y 0⟫ / D) ^ 2 + (⟪b, blockVector K y 1⟫ / D) ^ 2 ≤
      (2 * (1 + C)) ^ 2 := by nlinarith
  rw [mul_pow]
  have hp : 0 ≤ (2 * (1 + C))⁻¹ ^ 2 := sq_nonneg _
  nlinarith

theorem abs_inner_le_of_bound {K : ℕ} {D C : ℝ} (hC : 0 ≤ C) {b : BlockHilbert K}
    (hb : ‖b‖ ≤ C) (hF : ∀ x (j : Fin 2), |⟪b, blockVector K x j⟫ / D| ≤ 1 + C)
    (u : BlockHilbert K) : |⟪b, u⟫| ≤ 2 * (1 + C) * blockNorm K D u := by
  have hk : 0 < 2 * (1 + C) := by positivity
  have hn := isNormingFunctional_smul_of_bound hC hb hF
  have h1 := inner_le_blockNorm hn u
  have h2 := inner_le_blockNorm hn.neg u
  rw [inner_smul_left, conj_trivial] at h1
  rw [inner_neg_left, inner_smul_left, conj_trivial] at h2
  rw [abs_le]
  constructor
  · have := mul_le_mul_of_nonneg_left h2 hk.le
    rw [neg_mul_eq_mul_neg, ← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul] at this
    linarith
  · have := mul_le_mul_of_nonneg_left h1 hk.le
    rw [← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul] at this
    linarith

theorem abs_sum_sub_inner_le {K : ℕ} {D C : ℝ} {b : BlockHilbert K}
    {φ : ℝ × ℝ × ℝ → ℝ} {j : Fin 2}
    (h1 : ∀ x, |⟪b, blockVector K x j⟫ / D - φ x| ≤ C / D)
    (h2 : ∀ x j', j' ≠ j → |⟪b, blockVector K x j'⟫ / D| ≤ C / D) (w : WeightedPoints) :
    |(w.map fun q => φ q.1 * q.2 j).sum - ⟪b, D⁻¹ • blockSynthesis K w⟫| ≤
      2 * (C / D) * listLOneNorm w := by
  rw [inner_smul_blockSynthesis]
  induction w with
  | nil => simp [listLOneNorm]
  | cons q w ih =>
    simp only [List.map_cons, List.sum_cons, listLOneNorm] at ih ⊢
    have hq : |φ q.1 * q.2 j - ⟪pairingVector K D b q.1, q.2⟫| ≤ 2 * (C / D) * ‖q.2‖ := by
      have hin : ⟪pairingVector K D b q.1, q.2⟫ = ∑ j' : Fin 2,
          ⟪b, blockVector K q.1 j'⟫ / D * q.2 j' := by
        simp only [pairingVector, PiLp.inner_apply]
        refine Finset.sum_congr rfl fun j' _ => ?_
        simp [mul_comm]
      rw [hin, Fin.sum_univ_two]
      have a0 := abs_apply_le_norm q.2 0
      have a1 := abs_apply_le_norm q.2 1
      have hCD : 0 ≤ C / D := (abs_nonneg _).trans (h1 q.1)
      fin_cases j
      · have e1 := h1 q.1
        have e2 := h2 q.1 1 (by decide)
        simp only [Fin.zero_eta, Fin.isValue] at e1 ⊢
        rw [show φ q.1 * q.2 0 - (⟪b, blockVector K q.1 0⟫ / D * q.2 0 +
            ⟪b, blockVector K q.1 1⟫ / D * q.2 1) =
            -((⟪b, blockVector K q.1 0⟫ / D - φ q.1) * q.2 0) -
              ⟪b, blockVector K q.1 1⟫ / D * q.2 1 by ring]
        refine (abs_sub _ _).trans ?_
        rw [abs_neg, abs_mul, abs_mul]
        nlinarith [abs_nonneg (q.2 0), abs_nonneg (q.2 1),
          abs_nonneg (⟪b, blockVector K q.1 0⟫ / D - φ q.1),
          abs_nonneg (⟪b, blockVector K q.1 1⟫ / D)]
      · have e1 := h1 q.1
        have e2 := h2 q.1 0 (by decide)
        simp only [Fin.mk_one, Fin.isValue] at e1 ⊢
        rw [show φ q.1 * q.2 1 - (⟪b, blockVector K q.1 0⟫ / D * q.2 0 +
            ⟪b, blockVector K q.1 1⟫ / D * q.2 1) =
            -((⟪b, blockVector K q.1 1⟫ / D - φ q.1) * q.2 1) -
              ⟪b, blockVector K q.1 0⟫ / D * q.2 0 by ring]
        refine (abs_sub _ _).trans ?_
        rw [abs_neg, abs_mul, abs_mul]
        nlinarith [abs_nonneg (q.2 0), abs_nonneg (q.2 1),
          abs_nonneg (⟪b, blockVector K q.1 1⟫ / D - φ q.1),
          abs_nonneg (⟪b, blockVector K q.1 0⟫ / D)]
    rw [show φ q.1 * q.2 j + (w.map fun q => φ q.1 * q.2 j).sum -
        (⟪pairingVector K D b q.1, q.2⟫ + (w.map fun q => ⟪pairingVector K D b q.1, q.2⟫).sum) =
        (φ q.1 * q.2 j - ⟪pairingVector K D b q.1, q.2⟫) +
          ((w.map fun q => φ q.1 * q.2 j).sum -
            (w.map fun q => ⟪pairingVector K D b q.1, q.2⟫).sum) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [mul_add]
    exact add_le_add hq ih

theorem abs_sum_le_of_linearisation {K : ℕ} {D C : ℝ} (hD : 1 ≤ D) (hC : 0 ≤ C)
    {b : BlockHilbert K} (hb : ‖b‖ ≤ C) {φ : ℝ × ℝ × ℝ → ℝ} (hφ0 : ∀ x, 0 ≤ φ x)
    (hφ1 : ∀ x, φ x ≤ 1) {j : Fin 2}
    (h1 : ∀ x, |⟪b, blockVector K x j⟫ / D - φ x| ≤ C / D)
    (h2 : ∀ x j', j' ≠ j → |⟪b, blockVector K x j'⟫ / D| ≤ C / D) (w : WeightedPoints) :
    |(w.map fun q => φ q.1 * q.2 j).sum| ≤
      2 * (1 + C) * blockNorm K D (D⁻¹ • blockSynthesis K w) + 2 * (C / D) * listLOneNorm w := by
  have hD0 : 0 < D := lt_of_lt_of_le one_pos hD
  have hCD : C / D ≤ C := div_le_self hC hD
  have hF : ∀ x (j' : Fin 2), |⟪b, blockVector K x j'⟫ / D| ≤ 1 + C := by
    intro x j'
    by_cases hj : j' = j
    · subst hj
      have := h1 x
      have h3 : |⟪b, blockVector K x j'⟫ / D| ≤ |⟪b, blockVector K x j'⟫ / D - φ x| + |φ x| := by
        calc _ = |(⟪b, blockVector K x j'⟫ / D - φ x) + φ x| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      rw [abs_of_nonneg (hφ0 x)] at h3
      linarith [hφ1 x]
    · linarith [h2 x j' hj]
  have e1 := abs_inner_le_of_bound hC hb hF (D⁻¹ • blockSynthesis K w)
  have e2 := abs_sum_sub_inner_le h1 h2 w
  calc _ = |((w.map fun q => φ q.1 * q.2 j).sum - ⟪b, D⁻¹ • blockSynthesis K w⟫) +
        ⟪b, D⁻¹ • blockSynthesis K w⟫| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by linarith
theorem gridWeight_le_one {n : ℕ} (h : ℝ) (N : ℕ) (l : Fin n → ℕ) (x : Fin n → ℝ) :
    gridWeight h N l x ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => gridBump_nonneg _ _ _) fun _ _ => gridBump_le_one _ _ _

theorem exists_key_constant (n : ℕ) (h : ℝ) (N : ℕ) {M : ℝ} (hh : 0 < h) (hM : 0 ≤ M) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {ι : Type} [Fintype ι] (κ : ι → ℕ) (δ : ι → ℝ) {Dmin : ℝ}, 1 ≤ Dmin →
      (∀ β, Dmin ≤ δ β) → ∀ (a : Fin n → ∀ β, BlockHilbert (κ β)) (d : Fin n → Fin 2),
      (∀ k β, ‖a k β‖ ≤ M) → ∀ {t : ι → ℝ}, (∀ β, 0 ≤ t β) → ∀ W : ι → WeightedPoints,
      lambdaSize κ δ a d h N t W ≤
        A * (Real.sqrt (∑ β, t β ^ 2) * yNorm κ δ W + weightedEll t W / Dmin) := by
  have hlin : ∀ l : Fin n → ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : ℕ) (D : ℝ), 1 ≤ D →
      ∀ (a : Fin n → BlockHilbert K) (d : Fin n → Fin 2), (∀ k, ‖a k‖ ≤ M) → ∀ j : Fin 2,
        ∃ b : BlockHilbert K, ‖b‖ ≤ C ∧ ∀ x, |⟪b, blockVector K x j⟫ / D -
          (gridWeight h N l (fun k => ⟪a k, blockVector K x (d k)⟫ / D) -
            gridWeight h N l 0)| ≤ C / D ∧
          ∀ j', j' ≠ j → |⟪b, blockVector K x j'⟫ / D| ≤ C / D := by
    intro l
    obtain ⟨γ₁, γ₂, h1, h2⟩ := exists_bounds_gridWeight hh N l
    have hd : fderiv ℝ (fun x => gridWeight h N l x - gridWeight h N l 0) =
        fderiv ℝ (gridWeight h N l) := funext fun x => fderiv_sub_const _
    exact exists_linearisation (Γ := fun x => gridWeight h N l x - gridWeight h N l 0)
      ((contDiff_gridWeight h N l).sub contDiff_const) (sub_self _) (γ₁ := γ₁) (γ₂ := γ₂)
      (fun v => by rw [hd]; exact h1 v) (fun v => by rw [hd]; exact h2 v) hM
  choose C hC0 hC using hlin
  refine ⟨∑ l ∈ partitionIndices n h N, 2 * (2 * (1 + C l) + 2 * C l),
    Finset.sum_nonneg fun l _ => by have := hC0 l; positivity, ?_⟩
  intro ι _ κ δ Dmin hD hδ a d ha t ht W
  have hD0 : 0 < Dmin := lt_of_lt_of_le one_pos hD
  set T := Real.sqrt (∑ β, t β ^ 2)
  set Y := yNorm κ δ W
  set E := weightedEll t W
  have hT : 0 ≤ T := Real.sqrt_nonneg _
  have hY : 0 ≤ Y := Real.sqrt_nonneg _
  have hE : 0 ≤ E := Finset.sum_nonneg fun β _ =>
    mul_nonneg (ht β) (listLOneNorm_nonneg _)
  have hterm : ∀ l ∈ partitionIndices n h N, ∀ j : Fin 2,
      ∑ β, |lambdaMap κ δ a d h N t W (β, l, j)| ≤
        2 * (1 + C l) * (T * Y) + 2 * C l * (E / Dmin) := by
    intro l hl j
    have hl0 : gridWeight h N l 0 = 0 := (Finset.mem_filter.mp hl).2
    choose b hb hb1 hb2 using fun β => hC l (κ β) (δ β) (hD.trans (hδ β)) (fun k => a k β) d
      (fun k => ha k β) j
    have hβ : ∀ β, |lambdaMap κ δ a d h N t W (β, l, j)| ≤
        2 * (1 + C l) * (t β * blockNorm (κ β) (δ β) (synthesisVector κ δ W β)) +
          2 * (C l / Dmin) * (t β * listLOneNorm (W β)) := by
      intro β
      have hδβ : 1 ≤ δ β := hD.trans (hδ β)
      have h1 : ∀ x, |⟪b β, blockVector (κ β) x j⟫ / δ β -
          gridWeight h N l (scaledPairings κ δ a d β x)| ≤ C l / δ β := by
        intro x
        have := hb1 β x
        rwa [hl0, sub_zero] at this
      have key := abs_sum_le_of_linearisation hδβ (hC0 l) (hb β)
        (φ := fun x => gridWeight h N l (scaledPairings κ δ a d β x))
        (fun x => gridWeight_nonneg _ _ _ _) (fun x => gridWeight_le_one _ _ _ _) h1
        (fun x j' hj' => hb2 β x j' hj') (W β)
      have hCD : C l / δ β ≤ C l / Dmin :=
        div_le_div_of_nonneg_left (hC0 l) hD0 (hδ β)
      simp only [lambdaMap]
      rw [abs_mul, abs_of_nonneg (ht β)]
      have hl1 := listLOneNorm_nonneg (W β)
      have hbn := blockNorm_nonneg (κ β) (δ β) (synthesisVector κ δ W β)
      have htb := ht β
      calc t β * _ ≤ t β * (2 * (1 + C l) * blockNorm (κ β) (δ β) (synthesisVector κ δ W β) +
            2 * (C l / δ β) * listLOneNorm (W β)) := mul_le_mul_of_nonneg_left key htb
        _ ≤ _ := by
          have : t β * (2 * (C l / δ β) * listLOneNorm (W β)) ≤
              2 * (C l / Dmin) * (t β * listLOneNorm (W β)) := by
            have := mul_le_mul_of_nonneg_left hCD (mul_nonneg htb hl1)
            nlinarith
          nlinarith
    have hcs : ∑ β, t β * blockNorm (κ β) (δ β) (synthesisVector κ δ W β) ≤ T * Y :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    calc ∑ β, |lambdaMap κ δ a d h N t W (β, l, j)| ≤ ∑ β,
        (2 * (1 + C l) * (t β * blockNorm (κ β) (δ β) (synthesisVector κ δ W β)) +
          2 * (C l / Dmin) * (t β * listLOneNorm (W β))) := Finset.sum_le_sum fun β _ => hβ β
      _ = 2 * (1 + C l) * ∑ β, t β * blockNorm (κ β) (δ β) (synthesisVector κ δ W β) +
          2 * (C l / Dmin) * E := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          rfl
      _ ≤ _ := by
          have := hC0 l
          have : 2 * (C l / Dmin) * E = 2 * C l * (E / Dmin) := by ring
          nlinarith
  rw [lambdaSize, Finset.sum_comm]
  calc ∑ l ∈ partitionIndices n h N, ∑ β, ∑ j : Fin 2, |lambdaMap κ δ a d h N t W (β, l, j)|
      = ∑ l ∈ partitionIndices n h N, ∑ j : Fin 2, ∑ β,
          |lambdaMap κ δ a d h N t W (β, l, j)| :=
        Finset.sum_congr rfl fun l _ => Finset.sum_comm
    _ ≤ ∑ l ∈ partitionIndices n h N, ∑ _j : Fin 2,
        (2 * (1 + C l) * (T * Y) + 2 * C l * (E / Dmin)) :=
        Finset.sum_le_sum fun l hl => Finset.sum_le_sum fun j _ => hterm l hl j
    _ ≤ ∑ l ∈ partitionIndices n h N, 2 * (2 * (1 + C l) + 2 * C l) * (T * Y + E / Dmin) := by
        refine Finset.sum_le_sum fun l _ => ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have := hC0 l
        have : 0 ≤ T * Y := mul_nonneg hT hY
        have : 0 ≤ E / Dmin := div_nonneg hE hD0.le
        push_cast
        nlinarith
    _ = _ := by rw [← Finset.sum_mul]

end

end B0207
