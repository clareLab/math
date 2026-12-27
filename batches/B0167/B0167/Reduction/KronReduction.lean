module

public import B0118.Laplacian.KronReduction

@[expose] public section

namespace B0167

open Finset Function Matrix B0118

noncomputable section

variable {n : ℕ}

theorem dirichletEnergy_update {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w)
    (g : Fin n → ℝ) (k : Fin n) (t : ℝ) :
    dirichletEnergy w (update g k t) =
      (∑ i, ∑ j, if i = k ∨ j = k then 0 else w i j * (g i - g j) ^ 2) / 2 +
        ∑ j, w k j * (t - g j) ^ 2 := by
  obtain ⟨hs, hd, hn⟩ := hw
  have hg : ∀ i j, w i j * (update g k t i - update g k t j) ^ 2 =
      (if i = k ∨ j = k then 0 else w i j * (g i - g j) ^ 2) +
        (if i = k then w k j * (t - g j) ^ 2 else 0) +
        (if j = k then w i k * (g i - t) ^ 2 else 0) := by
    intro i j
    by_cases hi : i = k <;> by_cases hj : j = k
    · subst hi hj
      simp [hd]
    · subst hi
      simp [hj]
    · subst hj
      simp [hi]
    · simp [hi, hj]
  have h2 : ∑ i, ∑ j, (if i = k then w k j * (t - g j) ^ 2 else 0) =
      ∑ j, w k j * (t - g j) ^ 2 := by
    rw [Finset.sum_comm]
    simp
  have h3 : ∑ i, ∑ j, (if j = k then w i k * (g i - t) ^ 2 else 0) =
      ∑ j, w k j * (t - g j) ^ 2 := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact Finset.sum_congr rfl fun i _ => by rw [hs.apply k i]; ring
  unfold dirichletEnergy
  simp_rw [hg, Finset.sum_add_distrib]
  rw [h2, h3]
  ring

theorem sum_mul_sub_sq_le {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w) (g : Fin n → ℝ)
    (k : Fin n) (t : ℝ) :
    ∑ j, w k j * ((∑ a, w k a * g a) / (∑ a, w k a) - g j) ^ 2 ≤
      ∑ j, w k j * (t - g j) ^ 2 := by
  have hexp : ∀ u : ℝ, ∑ j, w k j * (u - g j) ^ 2 =
      (∑ a, w k a) * u ^ 2 - 2 * u * (∑ j, w k j * g j) + ∑ j, w k j * g j ^ 2 := fun u => by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hexp, hexp]
  have hW0 : 0 ≤ ∑ a, w k a := Finset.sum_nonneg fun a _ => hw.2.2 k a
  generalize hW : ∑ a, w k a = W at hW0 ⊢
  generalize hS : ∑ j, w k j * g j = S
  rcases eq_or_lt_of_le hW0 with h0 | hpos
  · have hz : ∀ a, w k a = 0 := fun a =>
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ => hw.2.2 k a).1 (hW.trans h0.symm) a
        (Finset.mem_univ a)
    simp only [hz, zero_mul, Finset.sum_const_zero] at hS
    subst hS
    rw [← h0]
    simp
  · have key : W * t ^ 2 - 2 * t * S + S ^ 2 / W = (W * t - S) ^ 2 / W := by
      field_simp
      ring
    have key2 : W * (S / W) ^ 2 - 2 * (S / W) * S = -(S ^ 2 / W) := by
      field_simp
      ring
    have hnn : 0 ≤ (W * t - S) ^ 2 / W := div_nonneg (sq_nonneg _) hpos.le
    linarith

theorem dirichletEnergy_vertexElimination_le {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w)
    (k : Fin n) (g : Fin n → ℝ) :
    dirichletEnergy (vertexElimination w k) g ≤ dirichletEnergy w g := by
  have h := dirichletEnergy_update hw g k (g k)
  rw [update_eq_self] at h
  rw [dirichletEnergy_vertexElimination hw, dirichletEnergy_update hw, h]
  linarith [sum_mul_sub_sq_le hw g k (g k)]

theorem dirichletEnergy_vertexElimination_update (w : Matrix (Fin n) (Fin n) ℝ) (k : Fin n)
    (g : Fin n → ℝ) (t : ℝ) :
    dirichletEnergy (vertexElimination w k) (update g k t) =
      dirichletEnergy (vertexElimination w k) g := by
  unfold dirichletEnergy
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hi : i = k
  · simp [vertexElimination, hi]
  by_cases hj : j = k
  · simp [vertexElimination, hj]
  · simp [update_of_ne hi, update_of_ne hj]

theorem dirichletEnergy_eliminateList_le {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w)
    (l : List (Fin n)) (f g : Fin n → ℝ) (hfg : ∀ i, i ∉ l → g i = f i) :
    dirichletEnergy (eliminateList w l) f ≤ dirichletEnergy w g := by
  induction l generalizing w g with
  | nil =>
    have hgf : g = f := funext fun i => hfg i (by simp)
    subst hgf
    exact le_rfl
  | cons k l ih =>
    have hg' : ∀ i, i ∉ l → update g k (f k) i = f i := by
      intro i hi
      by_cases hik : i = k
      · subst hik
        simp
      · rw [update_of_ne hik]
        exact hfg i (by simp [hik, hi])
    calc dirichletEnergy (eliminateList w (k :: l)) f
        = dirichletEnergy (eliminateList (vertexElimination w k) l) f := rfl
      _ ≤ dirichletEnergy (vertexElimination w k) (update g k (f k)) :=
        ih (isWeight_vertexElimination hw k) _ hg'
      _ = dirichletEnergy (vertexElimination w k) g :=
        dirichletEnergy_vertexElimination_update w k g (f k)
      _ ≤ dirichletEnergy w g := dirichletEnergy_vertexElimination_le hw k g

theorem dirichletEnergy_eliminateList_congr {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w)
    {l l' : List (Fin n)} (h : ∀ x, x ∈ l ↔ x ∈ l') (f : Fin n → ℝ) :
    dirichletEnergy (eliminateList w l) f = dirichletEnergy (eliminateList w l') f := by
  apply le_antisymm
  · obtain ⟨g, hg, he⟩ := exists_extension_eliminateList hw l' f
    rw [he]
    exact dirichletEnergy_eliminateList_le hw l f g fun i hi => hg i fun h' => hi ((h i).2 h')
  · obtain ⟨g, hg, he⟩ := exists_extension_eliminateList hw l f
    rw [he]
    exact dirichletEnergy_eliminateList_le hw l' f g fun i hi => hg i fun h' => hi ((h i).1 h')

theorem dirichletEnergy_add (w : Matrix (Fin n) (Fin n) ℝ) (f g : Fin n → ℝ) :
    dirichletEnergy w (f + g) = dirichletEnergy w f + dirichletEnergy w g +
      ∑ i, ∑ j, w i j * ((f i - f j) * (g i - g j)) := by
  unfold dirichletEnergy
  have h : ∀ i j, w i j * ((f + g) i - (f + g) j) ^ 2 =
      w i j * (f i - f j) ^ 2 + w i j * (g i - g j) ^ 2 +
        2 * (w i j * ((f i - f j) * (g i - g j))) := fun i j => by
    simp only [Pi.add_apply]
    ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem sum_mul_indicator (w : Matrix (Fin n) (Fin n) ℝ) {i j : Fin n} (hij : i ≠ j) :
    ∑ a, ∑ b, w a b * (((if a = i then 1 else 0) - (if b = i then 1 else 0)) *
      ((if a = j then 1 else 0) - (if b = j then 1 else 0)) : ℝ) = -(w i j + w j i) := by
  have h : ∀ a b, w a b * (((if a = i then 1 else 0) - (if b = i then 1 else 0)) *
      ((if a = j then 1 else 0) - (if b = j then 1 else 0)) : ℝ) =
      -((if a = i then (if b = j then w a b else 0) else 0) +
        (if a = j then (if b = i then w a b else 0) else 0)) := by
    intro a b
    by_cases hai : a = i <;> by_cases haj : a = j <;> by_cases hbi : b = i <;>
      by_cases hbj : b = j <;> simp_all
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => h a b, Finset.sum_comm]
  simp [Finset.sum_add_distrib]

theorem eq_of_dirichletEnergy_eq {v w : Matrix (Fin n) (Fin n) ℝ} (hv : IsWeight v)
    (hw : IsWeight w) (h : ∀ f, dirichletEnergy v f = dirichletEnergy w f) : v = w := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [hv.2.1, hw.2.1]
  have hv' := dirichletEnergy_add v (fun x => if x = i then 1 else 0)
    (fun x => if x = j then 1 else 0)
  have hw' := dirichletEnergy_add w (fun x => if x = i then 1 else 0)
    (fun x => if x = j then 1 else 0)
  beta_reduce at hv' hw'
  rw [sum_mul_indicator v hij] at hv'
  rw [sum_mul_indicator w hij] at hw'
  rw [h, h, h] at hv'
  have h1 := hv.1.apply i j
  have h2 := hw.1.apply i j
  linarith

theorem eliminateList_append (w : Matrix (Fin n) (Fin n) ℝ) (l l' : List (Fin n)) :
    eliminateList w (l ++ l') = eliminateList (eliminateList w l) l' := by
  induction l generalizing w with
  | nil => rfl
  | cons k l ih => exact ih _

theorem le_eliminateList {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w) (l : List (Fin n))
    {i j : Fin n} (hi : i ∉ l) (hj : j ∉ l) : w i j ≤ eliminateList w l i j := by
  induction l generalizing w with
  | nil => exact le_rfl
  | cons k l ih =>
    have hik : i ≠ k := fun h => hi (h ▸ List.mem_cons_self)
    have hjk : j ≠ k := fun h => hj (h ▸ List.mem_cons_self)
    refine le_trans ?_ (ih (isWeight_vertexElimination hw k)
      (fun h => hi (List.mem_cons_of_mem k h)) (fun h => hj (List.mem_cons_of_mem k h)))
    simp only [vertexElimination, hik, hjk, false_or]
    split_ifs with hij
    · subst hij
      simp [hw.2.1]
    · exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (hw.2.2 i k) (hw.2.2 k j))
        (Finset.sum_nonneg fun a _ => hw.2.2 k a))

theorem eliminateList_le_of_subset {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w)
    {l l' : List (Fin n)} (h : ∀ x, x ∈ l → x ∈ l') {i j : Fin n} (hi : i ∉ l')
    (hj : j ∉ l') : eliminateList w l i j ≤ eliminateList w l' i j := by
  have hmem : ∀ x, x ∈ l ++ l' ↔ x ∈ l' := fun x => by
    rw [List.mem_append]
    exact ⟨fun h' => h'.elim (h x) id, Or.inr⟩
  have he : eliminateList w (l ++ l') = eliminateList w l' :=
    eq_of_dirichletEnergy_eq (isWeight_eliminateList hw _) (isWeight_eliminateList hw _)
      (dirichletEnergy_eliminateList_congr hw hmem)
  rw [← he, eliminateList_append]
  exact le_eliminateList (isWeight_eliminateList hw l) l' hi hj

end

end B0167
