module

public import B0118.Statements.Main

@[expose] public section

namespace B0118

open Finset Function Matrix

noncomputable section

variable {n : ℕ}

def dirichletEnergy (w : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → ℝ) : ℝ :=
  (∑ i, ∑ j, w i j * (f i - f j) ^ 2) / 2

theorem dotProduct_laplacian_mulVec (w : Matrix (Fin n) (Fin n) ℝ) (hw : w.IsSymm)
    (f : Fin n → ℝ) : f ⬝ᵥ (laplacian w *ᵥ f) = dirichletEnergy w f := by
  have row : ∀ i, ∑ j, f i * (laplacian w i j * f j) =
      ∑ j, w i j * f i ^ 2 - ∑ j, f i * (w i j * f j) := by
    intro i
    have h1 : ∀ j, f i * (laplacian w i j * f j) =
        (if i = j then f i * ((∑ k, w i k) * f j) else 0) - f i * (w i j * f j) := fun j => by
      by_cases hij : i = j
      · subst hij
        simp only [laplacian, Matrix.sub_apply, Matrix.diagonal_apply_eq, ↓reduceIte]
        ring
      · simp only [laplacian, Matrix.sub_apply, Matrix.diagonal_apply_ne _ hij, hij, ↓reduceIte]
        ring
    rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_sub_distrib, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [sub_left_inj, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e1 : f ⬝ᵥ (laplacian w *ᵥ f) =
      ∑ i, ∑ j, w i j * f i ^ 2 - ∑ i, ∑ j, f i * (w i j * f j) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← row i]
  have e2 : ∑ i, ∑ j, w i j * f j ^ 2 = ∑ i, ∑ j, w i j * f i ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hw.apply]
  have e3 : ∑ i, ∑ j, w i j * (f i - f j) ^ 2 =
      ∑ i, ∑ j, w i j * f i ^ 2 + ∑ i, ∑ j, w i j * f j ^ 2 -
        2 * ∑ i, ∑ j, f i * (w i j * f j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e1, dirichletEnergy, e3, e2]
  ring

def vertexElimination (w : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = k ∨ j = k ∨ i = j then 0 else w i j + w i k * w k j / ∑ a, w k a

theorem isWeight_vertexElimination {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w) (k : Fin n) :
    IsWeight (vertexElimination w k) := by
  obtain ⟨hs, hd, hn⟩ := hw
  refine ⟨?_, fun i => by simp [vertexElimination], fun i j => ?_⟩
  · ext i j
    simp only [transpose_apply, vertexElimination]
    by_cases hik : i = k
    · subst hik
      simp
    by_cases hjk : j = k
    · subst hjk
      simp
    by_cases hij : i = j
    · subst hij
      simp
    simp only [hik, hjk, hij, Ne.symm hij, or_self, ↓reduceIte]
    rw [hs.apply i j, hs.apply k j, hs.apply i k]
    ring
  · simp only [vertexElimination]
    split_ifs
    · exact le_rfl
    · exact add_nonneg (hn i j) (div_nonneg (mul_nonneg (hn i k) (hn k j))
        (Finset.sum_nonneg fun a _ => hn k a))

theorem sum_mul_mul_sub_sq (w : Matrix (Fin n) (Fin n) ℝ) (hw : w.IsSymm) (k : Fin n)
    (f : Fin n → ℝ) :
    ∑ i, ∑ j, w i k * w k j * (f i - f j) ^ 2 =
      2 * (∑ a, w k a) * (∑ j, w k j * f j ^ 2) - 2 * (∑ j, w k j * f j) ^ 2 := by
  have hs : ∀ i, w i k = w k i := fun i => hw.apply k i
  have main : ∑ i, ∑ j, w i k * w k j * (f i - f j) ^ 2 =
      ∑ i, ∑ j, (w k i * f i ^ 2) * w k j + ∑ i, ∑ j, w k i * (w k j * f j ^ 2) -
        2 * ∑ i, ∑ j, (w k i * f i) * (w k j * f j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [hs i]; ring
  rw [main, ← Finset.sum_mul_sum, ← Finset.sum_mul_sum, ← Finset.sum_mul_sum]
  ring

theorem dirichletEnergy_vertexElimination {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w)
    (k : Fin n) (f : Fin n → ℝ) :
    dirichletEnergy (vertexElimination w k) f =
      dirichletEnergy w (update f k ((∑ j, w k j * f j) / ∑ a, w k a)) := by
  obtain ⟨hs, hd, hn⟩ := hw
  have hg : ∀ (t : ℝ) i j, w i j * (update f k t i - update f k t j) ^ 2 =
      (if i = k ∨ j = k then 0 else w i j * (f i - f j) ^ 2) +
        (if i = k then w k j * (t - f j) ^ 2 else 0) +
        (if j = k then w i k * (f i - t) ^ 2 else 0) := by
    intro t i j
    by_cases hi : i = k <;> by_cases hj : j = k
    · subst hi hj
      simp [hd]
    · subst hi
      simp [hj]
    · subst hj
      simp [hi]
    · simp [hi, hj]
  have he : ∀ i j, vertexElimination w k i j * (f i - f j) ^ 2 =
      (if i = k ∨ j = k then 0 else w i j * (f i - f j) ^ 2) +
        w i k * w k j / (∑ a, w k a) * (f i - f j) ^ 2 := by
    intro i j
    simp only [vertexElimination]
    by_cases hi : i = k
    · subst hi
      simp [hd]
    by_cases hj : j = k
    · subst hj
      simp [hd]
    by_cases hij : i = j
    · subst hij
      simp
    simp only [hi, hj, hij, or_self, ↓reduceIte]
    ring
  have h2 : ∀ t : ℝ, ∑ i, ∑ j, (if i = k then w k j * (t - f j) ^ 2 else 0) =
      ∑ j, w k j * (t - f j) ^ 2 := fun t => by
    rw [Finset.sum_comm]
    simp
  have h3 : ∀ t : ℝ, ∑ i, ∑ j, (if j = k then w i k * (f i - t) ^ 2 else 0) =
      ∑ j, w k j * (t - f j) ^ 2 := fun t => by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact Finset.sum_congr rfl fun i _ => by rw [hs.apply k i]; ring
  have hdiv : ∑ i, ∑ j, w i k * w k j / (∑ a, w k a) * (f i - f j) ^ 2 =
      (∑ i, ∑ j, w i k * w k j * (f i - f j) ^ 2) / ∑ a, w k a := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hexp : ∀ t : ℝ, ∑ j, w k j * (t - f j) ^ 2 =
      (∑ a, w k a) * t ^ 2 - 2 * t * (∑ j, w k j * f j) + ∑ j, w k j * f j ^ 2 := fun t => by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  unfold dirichletEnergy
  simp_rw [hg, he, Finset.sum_add_distrib]
  rw [h2, h3, hdiv, sum_mul_mul_sub_sq w hs k f, hexp]
  generalize hW : ∑ a, w k a = W
  generalize hS : ∑ j, w k j * f j = S
  generalize hQ : ∑ j, w k j * f j ^ 2 = Q
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun a _ => hn k a : 0 ≤ ∑ a, w k a) with h0 | hpos
  · have hz : ∀ a, w k a = 0 := fun a =>
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ => hn k a).1 h0.symm a (Finset.mem_univ a)
    simp only [hz, zero_mul, Finset.sum_const_zero] at hW hS hQ
    subst hW hS hQ
    simp
  · rw [hW] at hpos
    field_simp
    ring

def eliminateList (w : Matrix (Fin n) (Fin n) ℝ) : List (Fin n) → Matrix (Fin n) (Fin n) ℝ
  | [] => w
  | k :: l => eliminateList (vertexElimination w k) l

theorem isWeight_eliminateList {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w)
    (l : List (Fin n)) : IsWeight (eliminateList w l) := by
  induction l generalizing w with
  | nil => exact hw
  | cons k l ih => exact ih (isWeight_vertexElimination hw k)

theorem exists_extension_eliminateList {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w)
    (l : List (Fin n)) (f : Fin n → ℝ) :
    ∃ g : Fin n → ℝ, (∀ i, i ∉ l → g i = f i) ∧
      dirichletEnergy (eliminateList w l) f = dirichletEnergy w g := by
  induction l generalizing w with
  | nil => exact ⟨f, fun _ _ => rfl, rfl⟩
  | cons k l ih =>
    obtain ⟨g, hg, he⟩ := ih (isWeight_vertexElimination hw k)
    refine ⟨update g k ((∑ j, w k j * g j) / ∑ a, w k a), fun i hi => ?_, ?_⟩
    · have hik : i ≠ k := fun h => hi (h ▸ List.mem_cons_self)
      rw [update_of_ne hik]
      exact hg i fun h => hi (List.mem_cons_of_mem k h)
    · rw [eliminateList, he, dirichletEnergy_vertexElimination hw]

def restrictWeight (v : Matrix (Fin n) (Fin n) ℝ) (l : List (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i ∉ l ∧ j ∉ l then v i j else 0

theorem dirichletEnergy_restrictWeight_le_eliminateList {v w : Matrix (Fin n) (Fin n) ℝ}
    (hv : IsWeight v) (hw : IsWeight w) (hvw : ∀ g, dirichletEnergy v g ≤ dirichletEnergy w g)
    (l : List (Fin n)) (f : Fin n → ℝ) :
    dirichletEnergy (restrictWeight v l) f ≤ dirichletEnergy (eliminateList w l) f := by
  obtain ⟨g, hg, he⟩ := exists_extension_eliminateList hw l f
  have h1 : dirichletEnergy (restrictWeight v l) f = dirichletEnergy (restrictWeight v l) g := by
    unfold dirichletEnergy restrictWeight
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rw [hg i h.1, hg j h.2]
    · rw [zero_mul, zero_mul]
  have h2 : dirichletEnergy (restrictWeight v l) g ≤ dirichletEnergy v g := by
    unfold dirichletEnergy restrictWeight
    have hle : ∀ i j, (if i ∉ l ∧ j ∉ l then v i j else 0) * (g i - g j) ^ 2 ≤
        v i j * (g i - g j) ^ 2 := fun i j => by
      split_ifs
      · exact le_rfl
      · rw [zero_mul]
        exact mul_nonneg (hv.2.2 i j) (sq_nonneg _)
    have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hle i j
    linarith
  rw [h1, he]
  exact h2.trans (hvw g)

end

end B0118
