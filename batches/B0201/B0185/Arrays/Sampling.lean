module

public import B0185.Arrays.Approximation

@[expose] public section

noncomputable section

namespace B0185

open B0184

open Finset Real Classical Filter Topology

variable {A B : Type} [Fintype A] [Fintype B] {k : ℕ}

theorem continuous_productDistance : Continuous (productDistance (A := A) (B := B)) := by
  unfold productDistance tv prodWeight law prob
  fun_prop

theorem isProductTable_of_distance {Q : Table A B} (hQ : IsLaw Q)
    (h : productDistance Q ≤ 0) : IsProductTable Q :=
  ⟨hQ, fun x y => congrFun (tv_zero (le_antisymm h (productDistance_nonneg Q))) (x, y)⟩

theorem sampleMean_bound (φ : (Fin k → A × B) → ℝ) (b : ℝ)
    (hb : ∀ Q, IsProductTable Q → sampleMean φ Q ≤ b) {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Q, IsLaw Q → sampleMean φ Q ≤ b + δ + C * productDistance Q := by
  have hc : Continuous (fun Q => sampleMean φ Q - b) := by unfold sampleMean; fun_prop
  obtain ⟨ε, he, h⟩ := small_of_zero_set (isCompact_laws _) continuous_productDistance hc
    (fun Q hQ ht => sub_nonpos.mpr (hb Q (isProductTable_of_distance hQ ht))) hd
  obtain ⟨M, hM⟩ := (isCompact_laws _).bddAbove_image hc.continuousOn
  refine ⟨|M| / ε, by positivity, fun Q hQ => ?_⟩
  rcases lt_or_ge (productDistance Q) ε with ht | ht
  · have hs : sampleMean φ Q - b < δ := h Q hQ ht
    linarith [mul_nonneg (show 0 ≤ |M| / ε by positivity) (productDistance_nonneg Q)]
  · have hs : sampleMean φ Q - b ≤ M := hM ⟨Q, hQ, rfl⟩
    have hu := mul_le_mul_of_nonneg_left ht (show 0 ≤ |M| / ε by positivity)
    rw [div_mul_cancel₀ _ he.ne'] at hu
    linarith [le_abs_self M]

theorem mean_sampleMean_bound {L : Type} [Fintype L] {α : L → ℝ} (hα : IsLaw α)
    {Q : L → Table A B} (hQ : ∀ i, IsLaw (Q i)) {φ : (Fin k → A × B) → ℝ}
    {b C ε : ℝ} (hC : 0 ≤ C)
    (hb : ∀ q, IsLaw q → sampleMean φ q ≤ b + C * productDistance q)
    (he : ∑ i, α i * productDistance (Q i) ≤ ε) :
    ∑ i, α i * sampleMean φ (Q i) ≤ b + C * ε := by
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb _ (hQ i)) (hα.1 i)).trans ?_
  simp only [mul_add, sum_add_distrib, ← sum_mul, hα.2, one_mul]
  simp_rw [mul_left_comm (α _) C]
  rw [← mul_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left he hC)

theorem LabelModel.entry (m : LabelModel A B) (i j : Fin k) (z : A × B) :
    prob (m.weights k) (fun g => g i j = z) = m.source z := by
  rw [prob_eq_sum_indic, weights, row_law m.left m.kernel i (fun u => indic (u j = z))]
  refine sum_congr rfl fun c _ => congrArg (m.α c * ·) ?_
  exact (sum_prod_single (m.rowLaw c) j (fun v => indic (v = z))).trans
    (sum_mul_indic_eq _ _)

theorem LabelModel.pair (m : LabelModel A B) {i j i' j' : Fin k} (hi : i ≠ i')
    (hj : j ≠ j') (z z' : A × B) :
    prob (m.weights k) (fun g => g i j = z ∧ g i' j' = z') = m.source z * m.source z' := by
  simp only [prob_eq_sum_indic, ← indic_and]
  exact pair_law m.left m.right m.kernel hi hj z z'

theorem lineBound_of_limit {w : Grid A B k → ℝ} {v : ℕ → Grid A B k → ℝ}
    (hv : Tendsto v atTop (𝓝 w)) {ε : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0))
    (f : Grid A B k → Fin k → A × B)
    (h : ∀ (φ : (Fin k → A × B) → ℝ) (b C : ℝ), 0 ≤ C →
      (∀ Q, IsLaw Q → sampleMean φ Q ≤ b + C * productDistance Q) →
      ∀ n, ∑ g, v n g * φ (f g) ≤ b + C * ε n) : LineBound w f := by
  intro φ b hb
  refine le_of_forall_pos_le_add fun δ hd => ?_
  obtain ⟨C, hC, hu⟩ := sampleMean_bound φ b hb hd
  have hc : Continuous (fun a : Grid A B k → ℝ => ∑ g, a g * φ (f g)) := by fun_prop
  have ht : Tendsto (fun n => b + δ + C * ε n) atTop (𝓝 (b + δ)) := by
    simpa using (tendsto_const_nhds (x := b + δ)).add (he.const_mul C)
  exact le_of_tendsto_of_tendsto ((hc.tendsto w).comp hv) ht
    (Eventually.of_forall (h φ _ C hC hu))

def LabelApproximation (P : Table A B) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ m : LabelModel A B, m.Approximates P ε

theorem sampling_law {P : Table A B} (h : LabelApproximation P) (k : ℕ) :
    ∃ w : Grid A B k → ℝ, IsLaw w ∧ (∀ g, 0 < w g → Supported P g) ∧
      (∀ i j z, prob w (fun g => g i j = z) = P z) ∧
      (∀ i j i' j' z z', i ≠ i' → j ≠ j' →
        prob w (fun g => g i j = z ∧ g i' j' = z') = P z * P z') ∧
      (∀ i, LineBound w (fun g => g i)) ∧ ∀ j, LineBound w (fun g i => g i j) := by
  let ε := fun n : ℕ => 1 / ((n : ℝ) + 1)
  choose m hm using fun n => h (ε n) (by unfold ε; positivity)
  let v := fun n => (m n).weights k
  obtain ⟨w, hw, s, hs, hv⟩ := (isCompact_laws (Grid A B k)).tendsto_subseq
    (x := v) (fun n => isLaw_labelWeight (m n).left (m n).right (m n).kernel)
  have he : Tendsto (ε ∘ s) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat).comp hs.tendsto_atTop
  have hz : ∀ z, Tendsto (fun n => (m (s n)).source z) atTop (𝓝 (P z)) := by
    intro z
    exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun n => by rw [Real.dist_eq]; exact (hm (s n)).1 z) he)
  have ht : ∀ p : Grid A B k → Prop, Tendsto (fun n => prob (v (s n)) p) atTop (𝓝 (prob w p)) :=
    fun p => ((show Continuous (fun a : Grid A B k → ℝ => prob a p) by
      unfold prob; fun_prop).tendsto w).comp hv
  have hent : ∀ i j z, prob w (fun g => g i j = z) = P z := by
    intro i j z
    exact tendsto_nhds_unique (ht _) ((hz z).congr'
      (Eventually.of_forall fun n => ((m (s n)).entry i j z).symm))
  refine ⟨w, hw, ?_, hent, ?_, ?_, ?_⟩
  · intro g hg i j
    rw [← hent i j (g i j)]
    exact law_pos hw.1 (fun g => g i j) hg
  · intro i j i' j' z z' hi hj
    exact tendsto_nhds_unique (ht _) (((hz z).mul (hz z')).congr'
      (Eventually.of_forall fun n => ((m (s n)).pair hi hj z z').symm))
  · intro i
    apply lineBound_of_limit hv he
    intro φ b C hC hb n
    let a := m (s n)
    exact (row_law a.left a.kernel i φ).le.trans
      (mean_sampleMean_bound a.left a.rowLaw hC hb (hm (s n)).2.1)
  · intro j
    apply lineBound_of_limit hv he
    intro φ b C hC hb n
    let a := m (s n)
    exact (col_law a.right a.kernel j φ).le.trans
      (mean_sampleMean_bound a.right a.colLaw hC hb (hm (s n)).2.2)

end B0185
