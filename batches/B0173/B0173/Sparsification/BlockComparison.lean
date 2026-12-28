module

public import B0173.Comparison.BoundedField
public import B0173.Spectrum.LayerCount
public import B0173.Sparsification.BipartiteOperators

@[expose] public section

namespace B0173

open B0167

open Finset Matrix B0118
open scoped ComplexOrder

noncomputable section

variable {n : ℕ}

def symmetrizeWeight (w : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => w i j + w j i

def HasGraphGap (w : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) : Prop :=
  ∀ g : Fin n → ℝ, γ * ∑ x, (g x - (∑ y, g y) / n) ^ 2 ≤
    ∑ i, ∑ j, if w i j ≠ 0 then (g i - g j) ^ 2 else 0

theorem isWeight_symmetrizeWeight {w : Matrix (Fin n) (Fin n) ℝ} (hw : ∀ i j, 0 ≤ w i j)
    (hd : ∀ i, w i i = 0) : IsWeight (symmetrizeWeight w) :=
  ⟨by ext i j; simp [symmetrizeWeight, add_comm], fun i => by simp [symmetrizeWeight, hd],
    fun i j => add_nonneg (hw i j) (hw j i)⟩

theorem weightedPairSum_symmetrize (w : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ)
    (ψ : (Fin n → Fin 2) → ℂ) :
    weightedPairSum (symmetrizeWeight w) (biasedEnergy s ψ) = 2 * bipartiteEnergy s w ψ := by
  unfold weightedPairSum symmetrizeWeight bipartiteEnergy
  simp only [add_mul, sum_add_distrib]
  have e : ∑ i, ∑ j, w j i * biasedEnergy s ψ i j = ∑ i, ∑ j, w i j * biasedEnergy s ψ i j := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [biasedEnergy_comm]
  rw [e]
  ring

theorem dirichletEnergy_symmetrize (w : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ) :
    dirichletEnergy (symmetrizeWeight w) g = ∑ i, ∑ j, w i j * (g i - g j) ^ 2 := by
  unfold dirichletEnergy symmetrizeWeight
  simp only [add_mul, sum_add_distrib]
  have e : ∑ i, ∑ j, w j i * (g i - g j) ^ 2 = ∑ i, ∑ j, w i j * (g i - g j) ^ 2 := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [e]
  ring

theorem graph_energy_le {w : Matrix (Fin n) (Fin n) ℝ} {θ : ℝ} (_hθ : 0 ≤ θ)
    (hw : ∀ i j, w i j = 0 ∨ θ ≤ w i j) (g : Fin n → ℝ) :
    θ * ∑ i, ∑ j, (if w i j ≠ 0 then (g i - g j) ^ 2 else 0) ≤
      ∑ i, ∑ j, w i j * (g i - g j) ^ 2 := by
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  split_ifs with h
  · rcases hw i j with h0 | h0
    · exact absurd h0 h
    · exact mul_le_mul_of_nonneg_right h0 (sq_nonneg _)
  · rw [not_not.1 h, mul_zero, zero_mul]

theorem sq_sub_le_two_mul_sum (g : Fin n → ℝ) (c : ℝ) (i j : Fin n) (hij : i ≠ j) :
    (g i - g j) ^ 2 ≤ 2 * ∑ x, (g x - c) ^ 2 := by
  have h1 : (g i - g j) ^ 2 ≤ 2 * ((g i - c) ^ 2 + (g j - c) ^ 2) := by
    nlinarith [sq_nonneg (g i + g j - 2 * c)]
  have h2 : (g i - c) ^ 2 + (g j - c) ^ 2 ≤ ∑ x, (g x - c) ^ 2 := by
    rw [← sum_pair (f := fun x => (g x - c) ^ 2) hij]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  linarith

def edgeWeight (i₀ j₀ : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if (i = i₀ ∧ j = j₀) ∨ (i = j₀ ∧ j = i₀) then 1 else 0

theorem isWeight_edgeWeight {i₀ j₀ : Fin n} (h : i₀ ≠ j₀) : IsWeight (edgeWeight i₀ j₀) := by
  refine ⟨?_, fun i => ?_, fun i j => ?_⟩
  · ext i j
    simp only [edgeWeight, transpose_apply]
    by_cases h1 : (j = i₀ ∧ i = j₀) ∨ (j = j₀ ∧ i = i₀)
    · rw [ite_eq_left h1, ite_eq_left (by tauto)]
    · rw [ite_eq_right h1, ite_eq_right (by tauto)]
  · simp only [edgeWeight]
    rw [ite_eq_right]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact h rfl
  · simp only [edgeWeight]
    split_ifs <;> norm_num

theorem sum_sum_ite_ite (a b : Fin n) (D : ℝ) :
    ∑ i, ∑ j, (if i = a then (if j = b then D else 0) else 0) = D := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

theorem weightedPairSum_edgeWeight {i₀ j₀ : Fin n} (h : i₀ ≠ j₀) (d : Matrix (Fin n) (Fin n) ℝ)
    (hd : d j₀ i₀ = d i₀ j₀) : weightedPairSum (edgeWeight i₀ j₀) d = 2 * d i₀ j₀ := by
  unfold weightedPairSum edgeWeight
  have e : ∀ i j, (if (i = i₀ ∧ j = j₀) ∨ (i = j₀ ∧ j = i₀) then (1 : ℝ) else 0) * d i j =
      (if i = i₀ then (if j = j₀ then d i₀ j₀ else 0) else 0) +
        (if i = j₀ then (if j = i₀ then d i₀ j₀ else 0) else 0) := by
    intro i j
    by_cases h1 : i = i₀ <;> by_cases h2 : j = j₀ <;> by_cases h3 : i = j₀ <;>
      by_cases h4 : j = i₀ <;> simp_all
  simp only [e, sum_add_distrib]
  rw [sum_sum_ite_ite, sum_sum_ite_ite]
  ring

theorem dirichletEnergy_edgeWeight {i₀ j₀ : Fin n} (h : i₀ ≠ j₀) (g : Fin n → ℝ) :
    dirichletEnergy (edgeWeight i₀ j₀) g = (g i₀ - g j₀) ^ 2 := by
  have := weightedPairSum_edgeWeight h (fun i j => (g i - g j) ^ 2) (by ring)
  unfold weightedPairSum at this
  unfold dirichletEnergy
  rw [this]
  ring

theorem biasedEnergy_le_of_graphGap {K : ℝ} (hK : 1 ≤ K) {s : Fin n → ℝ}
    (hs : ∀ i, 1 ≤ s i ∧ s i ≤ K) {w : Matrix (Fin n) (Fin n) ℝ} (hw0 : ∀ i j, 0 ≤ w i j)
    (hd : ∀ i, w i i = 0) {θ : ℝ} (hθ : 0 < θ) (hw : ∀ i j, w i j = 0 ∨ θ ≤ w i j) {γ : ℝ}
    (hγ : 0 < γ) (hgap : HasGraphGap w γ) {i₀ j₀ : Fin n} (hij : i₀ ≠ j₀)
    (ψ : (Fin n → Fin 2) → ℂ) :
    biasedEnergy s ψ i₀ j₀ ≤ 2 * comparisonConstant K / (γ * θ) * bipartiteEnergy s w ψ := by
  have hC := fieldComparison_of_le hK s hs
  set w₂ := ((2 / (γ * θ) : ℝ)) • symmetrizeWeight w with hw₂
  have hW : IsWeight (symmetrizeWeight w) := isWeight_symmetrizeWeight hw0 hd
  have hW₂ : IsWeight w₂ := ⟨by rw [hw₂]; exact hW.1.smul _, fun i => by
    simp [hw₂, hW.2.1 i], fun i j => mul_nonneg (by positivity) (hW.2.2 i j)⟩
  have hdir : ∀ g, dirichletEnergy (edgeWeight i₀ j₀) g ≤ dirichletEnergy w₂ g := by
    intro g
    rw [dirichletEnergy_edgeWeight hij]
    have e2 : dirichletEnergy w₂ g = 2 / (γ * θ) * dirichletEnergy (symmetrizeWeight w) g := by
      unfold dirichletEnergy
      simp only [hw₂, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]
      ring
    rw [e2, dirichletEnergy_symmetrize]
    have h1 := sq_sub_le_two_mul_sum g ((∑ y, g y) / n) i₀ j₀ hij
    have h2 := hgap g
    have h3 := graph_energy_le hθ.le hw g
    have h4 : (g i₀ - g j₀) ^ 2 * (γ * θ) ≤ 2 * ∑ i, ∑ j, w i j * (g i - g j) ^ 2 := by
      have g1 := mul_le_mul_of_nonneg_left h1 (le_of_lt (mul_pos hγ hθ))
      have g2 := mul_le_mul_of_nonneg_left h2 hθ.le
      nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have h := hC _ _ (isWeight_edgeWeight hij) hW₂ hdir ψ
  have hE := weightedPairSum_edgeWeight hij (biasedEnergy s ψ) (biasedEnergy_comm s ψ i₀ j₀)
  rw [hE] at h
  have e3 : weightedPairSum w₂ (biasedEnergy s ψ) =
      2 / (γ * θ) * weightedPairSum (symmetrizeWeight w) (biasedEnergy s ψ) := by
    unfold weightedPairSum
    simp only [hw₂, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]
  rw [e3, weightedPairSum_symmetrize] at h
  have : 2 * comparisonConstant K / (γ * θ) * bipartiteEnergy s w ψ =
      comparisonConstant K * (2 / (γ * θ) * (2 * bipartiteEnergy s w ψ)) / 2 := by ring
  rw [this]
  linarith

theorem sum_sub_sq_le (A : Finset (Fin n)) (g : Fin n → ℝ) (c : ℝ) :
    ∑ i ∈ A, ∑ j ∈ A, (g i - g j) ^ 2 ≤ 2 * A.card * ∑ x ∈ A, (g x - c) ^ 2 := by
  have e : ∑ i ∈ A, ∑ j ∈ A, (g i - g j) ^ 2 =
      2 * A.card * ∑ x ∈ A, (g x - c) ^ 2 - 2 * (∑ x ∈ A, (g x - c)) ^ 2 := by
    have h : ∀ i j, (g i - g j) ^ 2 = (g i - c) ^ 2 + (g j - c) ^ 2 - 2 * ((g i - c) * (g j - c)) :=
      fun i j => by ring
    simp only [h, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← sum_mul]
    ring
  rw [e]
  nlinarith [sq_nonneg (∑ x ∈ A, (g x - c))]

theorem biasedEnergy_eq_of_eq {s t : Fin n → ℝ} {i j : Fin n} (hi : s i = t i) (hj : s j = t j)
    (ψ : (Fin n → Fin 2) → ℂ) : biasedEnergy s ψ i j = biasedEnergy t ψ i j := by
  unfold biasedEnergy
  rw [hi, hj]

theorem re_dotProduct_swapSum (A : Finset (Fin n)) (ψ : (Fin n → Fin 2) → ℂ) :
    (star ψ ⬝ᵥ (swapSum A *ᵥ ψ)).re =
      ∑ i ∈ A, ∑ j ∈ A, if i < j then biasedEnergy (fun _ => (1 : ℝ)) ψ i j else 0 := by
  simp only [swapSum, sum_mulVec, dotProduct_sum, Complex.re_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split_ifs with hij
  · rw [dotProduct_mulVec_biasedPairOperator _ (ne_of_lt hij), Complex.ofReal_re]
  · simp

theorem sum_sum_ite_and_mem (A : Finset (Fin n)) (F : Fin n → Fin n → ℝ) :
    (∑ i, ∑ j, if i ∈ A ∧ j ∈ A then F i j else 0) = ∑ i ∈ A, ∑ j ∈ A, F i j := by
  have h : ∀ i, (∑ j, if i ∈ A ∧ j ∈ A then F i j else 0) =
      if i ∈ A then ∑ j ∈ A, F i j else 0 := by
    intro i
    by_cases hi : i ∈ A
    · simp only [hi, true_and, ite_true]
      rw [Finset.sum_ite_mem, univ_inter]
    · simp [hi]
  rw [sum_congr rfl fun i _ => h i, Finset.sum_ite_mem, univ_inter]

theorem sum_ne_eq_two_mul_lt (A : Finset (Fin n)) (d : Fin n → Fin n → ℝ)
    (hd : ∀ i j, d i j = d j i) :
    ∑ i ∈ A, ∑ j ∈ A, (if i ≠ j then d i j else 0) =
      2 * ∑ i ∈ A, ∑ j ∈ A, (if i < j then d i j else 0) := by
  have e : ∀ i j, (if i ≠ j then d i j else 0) =
      (if i < j then d i j else 0) + (if j < i then d j i else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · rw [ite_eq_left h.ne, ite_eq_left h, ite_eq_right (not_lt.2 h.le), add_zero]
    · simp
    · rw [ite_eq_left h.ne', ite_eq_right (not_lt.2 h.le), ite_eq_left h, zero_add, hd]
  simp only [e, sum_add_distrib]
  rw [sum_comm (f := fun i j => if j < i then d j i else 0)]
  ring

theorem numberOperator_le_biasedHamiltonian {K : ℝ} (hK : 1 ≤ K) {L : Finset (Fin n)}
    (hL : L.Nonempty) (hLc : Lᶜ.Nonempty) {α β : ℝ} (hα : 1 ≤ α ∧ α ≤ K) (hβ : 1 ≤ β ∧ β ≤ K)
    {w : Matrix (Fin n) (Fin n) ℝ} (hw0 : ∀ i j, 0 ≤ w i j)
    (hwL : ∀ i j, w i j ≠ 0 → i ∈ L ∧ j ∉ L) {θ : ℝ} (hθ : 0 < θ)
    (hw : ∀ i j, w i j = 0 ∨ θ ≤ w i j) {γ : ℝ} (hγ : 0 < γ) (hgap : HasGraphGap w γ)
    (ψ : (Fin n → Fin 2) → ℂ) :
    γ * θ / comparisonConstant K * (star ψ ⬝ᵥ (numberOperator L *ᵥ ψ)).re ≤
      bipartiteEnergy (sideField L α β) w ψ := by
  set s := sideField L α β with hsdef
  have hs : ∀ i, 1 ≤ s i ∧ s i ≤ K := fun i => by
    simp only [hsdef, sideField]
    split_ifs
    · exact hα
    · exact hβ
  have hd : ∀ i, w i i = 0 := fun i => by
    by_contra h
    exact (hwL i i h).2 (hwL i i h).1
  have hC := fieldComparison_of_le hK s hs
  have ha : (0 : ℝ) < L.card := by exact_mod_cast hL.card_pos
  have hb : (0 : ℝ) < Lᶜ.card := by exact_mod_cast hLc.card_pos
  set u : Matrix (Fin n) (Fin n) ℝ := fun i j =>
    (if i ∈ L ∧ j ∈ L then (if i ≠ j then γ * θ / L.card else 0) else 0) +
      (if i ∈ Lᶜ ∧ j ∈ Lᶜ then (if i ≠ j then γ * θ / Lᶜ.card else 0) else 0) with hu
  have hU : IsWeight u := by
    refine ⟨Matrix.IsSymm.ext fun i j => ?_, fun i => by simp [hu], fun i j => ?_⟩
    · simp only [hu]
      by_cases hij : i = j
      · subst hij
        rfl
      · have hji : j ≠ i := Ne.symm hij
        by_cases h1 : i ∈ L <;> by_cases h2 : j ∈ L <;> simp [h1, h2, hij, hji]
    · simp only [hu]
      refine add_nonneg ?_ ?_ <;> split_ifs <;> first | exact le_rfl | positivity
  have hW : IsWeight (symmetrizeWeight w) := isWeight_symmetrizeWeight hw0 hd
  have hdir : ∀ g, dirichletEnergy u g ≤ dirichletEnergy (symmetrizeWeight w) g := by
    intro g
    have e1 : dirichletEnergy u g =
        (γ * θ / L.card) * (∑ i ∈ L, ∑ j ∈ L, (g i - g j) ^ 2) / 2 +
          (γ * θ / Lᶜ.card) * (∑ i ∈ Lᶜ, ∑ j ∈ Lᶜ, (g i - g j) ^ 2) / 2 := by
      unfold dirichletEnergy
      have h : ∀ i j, u i j * (g i - g j) ^ 2 =
          (if i ∈ L ∧ j ∈ L then (γ * θ / L.card) * (g i - g j) ^ 2 else 0) +
            (if i ∈ Lᶜ ∧ j ∈ Lᶜ then (γ * θ / Lᶜ.card) * (g i - g j) ^ 2 else 0) := by
        intro i j
        simp only [hu, add_mul]
        by_cases hij : i = j
        · subst hij
          simp
        · simp only [hij, ne_eq, not_false_eq_true, ite_true]
          split_ifs <;> simp
      simp only [h, sum_add_distrib, sum_sum_ite_and_mem, ← mul_sum]
      ring
    rw [e1, dirichletEnergy_symmetrize]
    have h1 := sum_sub_sq_le L g ((∑ y, g y) / n)
    have h2 := sum_sub_sq_le Lᶜ g ((∑ y, g y) / n)
    have h3 : ∑ x ∈ L, (g x - (∑ y, g y) / n) ^ 2 + ∑ x ∈ Lᶜ, (g x - (∑ y, g y) / n) ^ 2 =
        ∑ x, (g x - (∑ y, g y) / n) ^ 2 := sum_add_sum_compl L _
    have h4 := hgap g
    have h5 := graph_energy_le hθ.le hw g
    have k1 : (γ * θ / L.card) * (∑ i ∈ L, ∑ j ∈ L, (g i - g j) ^ 2) / 2 ≤
        γ * θ * ∑ x ∈ L, (g x - (∑ y, g y) / n) ^ 2 := by
      rw [div_mul_eq_mul_div, div_div, div_le_iff₀ (by positivity)]
      nlinarith [mul_pos hγ hθ]
    have k2 : (γ * θ / Lᶜ.card) * (∑ i ∈ Lᶜ, ∑ j ∈ Lᶜ, (g i - g j) ^ 2) / 2 ≤
        γ * θ * ∑ x ∈ Lᶜ, (g x - (∑ y, g y) / n) ^ 2 := by
      rw [div_mul_eq_mul_div, div_div, div_le_iff₀ (by positivity)]
      nlinarith [mul_pos hγ hθ]
    have k3 := mul_le_mul_of_nonneg_left h4 hθ.le
    have h3' : γ * θ * ∑ x ∈ L, (g x - (∑ y, g y) / n) ^ 2 +
        γ * θ * ∑ x ∈ Lᶜ, (g x - (∑ y, g y) / n) ^ 2 =
          θ * (γ * ∑ x, (g x - (∑ y, g y) / n) ^ 2) := by
      rw [← h3]
      ring
    linarith
  have h := hC u _ hU hW hdir ψ
  rw [weightedPairSum_symmetrize] at h
  have hside : ∀ A : Finset (Fin n), ∀ r : ℝ, 1 ≤ r → (∀ i ∈ A, s i = r) →
      2 * ∑ i ∈ A, ∑ j ∈ A, (if i < j then biasedEnergy (fun _ => (1 : ℝ)) ψ i j else 0) ≤
        ∑ i ∈ A, ∑ j ∈ A, (if i ≠ j then biasedEnergy s ψ i j else 0) := by
    intro A r hr hA
    rw [← sum_ne_eq_two_mul_lt A _ (fun i j => (biasedEnergy_comm _ ψ i j).symm)]
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    split_ifs
    · rw [biasedEnergy_eq_of_eq (s := s) (t := fun x => r * 1) (by rw [hA i hi]; ring)
        (by rw [hA j hj]; ring), biasedEnergy_mul_field]
      have := biasedEnergy_nonneg (fun _ => (1 : ℝ)) ψ i j
      have hr2 : (1 : ℝ) ≤ r ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hr2 this]
    · exact le_rfl
  have hsL := hside L α hα.1 fun i hi => by simp [hsdef, sideField, hi]
  have hsR := hside Lᶜ β hβ.1 fun i hi => by simp [hsdef, sideField, (mem_compl.1 hi)]
  have hQ : 2 * (γ * θ) * (star ψ ⬝ᵥ (numberOperator L *ᵥ ψ)).re ≤
      weightedPairSum u (biasedEnergy s ψ) := by
    have e1 : weightedPairSum u (biasedEnergy s ψ) =
        γ * θ / L.card * ∑ i ∈ L, ∑ j ∈ L, (if i ≠ j then biasedEnergy s ψ i j else 0) +
          γ * θ / Lᶜ.card * ∑ i ∈ Lᶜ, ∑ j ∈ Lᶜ, (if i ≠ j then biasedEnergy s ψ i j else 0) := by
      unfold weightedPairSum
      have h : ∀ i j, u i j * biasedEnergy s ψ i j =
          (if i ∈ L ∧ j ∈ L then γ * θ / L.card * (if i ≠ j then biasedEnergy s ψ i j else 0)
            else 0) + (if i ∈ Lᶜ ∧ j ∈ Lᶜ then
              γ * θ / Lᶜ.card * (if i ≠ j then biasedEnergy s ψ i j else 0) else 0) := by
        intro i j
        simp only [hu, add_mul]
        split_ifs <;> simp
      simp only [h, sum_add_distrib, sum_sum_ite_and_mem, ← mul_sum]
    have e2 : (star ψ ⬝ᵥ (numberOperator L *ᵥ ψ)).re =
        (L.card : ℝ)⁻¹ * ∑ i ∈ L, ∑ j ∈ L,
          (if i < j then biasedEnergy (fun _ => (1 : ℝ)) ψ i j else 0) +
        (Lᶜ.card : ℝ)⁻¹ * ∑ i ∈ Lᶜ, ∑ j ∈ Lᶜ,
          (if i < j then biasedEnergy (fun _ => (1 : ℝ)) ψ i j else 0) := by
      unfold numberOperator
      rw [add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
        re_dotProduct_swapSum, re_dotProduct_swapSum]
    rw [e1, e2]
    have g1 := mul_le_mul_of_nonneg_left hsL (le_of_lt (div_pos (mul_pos hγ hθ) ha))
    have g2 := mul_le_mul_of_nonneg_left hsR (le_of_lt (div_pos (mul_pos hγ hθ) hb))
    have q1 : γ * θ / L.card * (2 * ∑ i ∈ L, ∑ j ∈ L,
        (if i < j then biasedEnergy (fun _ => (1 : ℝ)) ψ i j else 0)) =
        2 * (γ * θ) * ((L.card : ℝ)⁻¹ * ∑ i ∈ L, ∑ j ∈ L,
          (if i < j then biasedEnergy (fun _ => (1 : ℝ)) ψ i j else 0)) := by ring
    have q2 : γ * θ / Lᶜ.card * (2 * ∑ i ∈ Lᶜ, ∑ j ∈ Lᶜ,
        (if i < j then biasedEnergy (fun _ => (1 : ℝ)) ψ i j else 0)) =
        2 * (γ * θ) * ((Lᶜ.card : ℝ)⁻¹ * ∑ i ∈ Lᶜ, ∑ j ∈ Lᶜ,
          (if i < j then biasedEnergy (fun _ => (1 : ℝ)) ψ i j else 0)) := by ring
    rw [q1] at g1
    rw [q2] at g2
    linarith
  have hCpos : 0 < comparisonConstant K := by
    unfold comparisonConstant
    positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hCpos]
  nlinarith

end

end B0173
