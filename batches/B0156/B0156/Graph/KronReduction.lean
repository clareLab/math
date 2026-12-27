module

public import B0156.Statements.Main

@[expose] public section

namespace B0156

open Matrix Finset
open scoped MatrixOrder

variable {n : ℕ}

noncomputable def degree (w : Fin n → Fin n → ℝ) (k : Fin n) : ℝ := ∑ j, w k j

noncomputable def energy (w : Fin n → Fin n → ℝ) (f : Fin n → ℝ) : ℝ :=
  ∑ x, ∑ y, w x y * (f x - f y) ^ 2

noncomputable def kronStep (w : Fin n → Fin n → ℝ) (k : Fin n) : Fin n → Fin n → ℝ :=
  fun x y => if x = k ∨ y = k ∨ x = y then 0 else w x y + w x k * w k y / degree w k

def restrictWeight (w : Fin n → Fin n → ℝ) (B : Finset (Fin n)) : Fin n → Fin n → ℝ :=
  fun x y => if x ∈ B ∧ y ∈ B then w x y else 0

noncomputable def harmonicValue (w : Fin n → Fin n → ℝ) (k : Fin n) (f : Fin n → ℝ) : ℝ :=
  (∑ y, w k y * f y) / degree w k

lemma degree_nonneg {w : Fin n → Fin n → ℝ} (hw : IsWeight w) (k : Fin n) : 0 ≤ degree w k :=
  sum_nonneg fun j _ => hw.2.1 k j

lemma isWeight_kronStep {w : Fin n → Fin n → ℝ} (hw : IsWeight w) (k : Fin n) :
    IsWeight (kronStep w k) := by
  refine ⟨fun x y => ?_, fun x y => ?_, fun x => ?_⟩
  · unfold kronStep
    by_cases h : x = k ∨ y = k ∨ x = y
    · have h' : y = k ∨ x = k ∨ y = x := by tauto
      rw [ite_eq_left h, ite_eq_left h']
    · have h' : ¬ (y = k ∨ x = k ∨ y = x) := by tauto
      rw [ite_eq_right h, ite_eq_right h', hw.1 x y, hw.1 x k, hw.1 k y]
      ring
  · unfold kronStep
    split_ifs
    · exact le_refl 0
    · exact add_nonneg (hw.2.1 x y)
        (div_nonneg (mul_nonneg (hw.2.1 x k) (hw.2.1 k y)) (degree_nonneg hw k))
  · unfold kronStep
    rw [ite_eq_left (Or.inr (Or.inr rfl))]

lemma isWeight_restrictWeight {w : Fin n → Fin n → ℝ} (hw : IsWeight w) (B : Finset (Fin n)) :
    IsWeight (restrictWeight w B) := by
  refine ⟨fun x y => ?_, fun x y => ?_, fun x => ?_⟩
  · unfold restrictWeight
    by_cases h : x ∈ B ∧ y ∈ B
    · rw [ite_eq_left h, ite_eq_left ⟨h.2, h.1⟩, hw.1 x y]
    · have h' : ¬ (y ∈ B ∧ x ∈ B) := fun h' => h ⟨h'.2, h'.1⟩
      rw [ite_eq_right h, ite_eq_right h']
  · unfold restrictWeight
    split_ifs
    · exact hw.2.1 x y
    · exact le_refl 0
  · unfold restrictWeight
    split_ifs
    · exact hw.2.2 x
    · rfl

lemma sum_sum_mul_mul_sq_sub {ι : Type*} [Fintype ι] (a f : ι → ℝ) (m : ℝ) :
    ∑ x, ∑ y, a x * a y * (f x - f y) ^ 2 =
      2 * (∑ i, a i) * ∑ y, a y * (f y - m) ^ 2 - 2 * (∑ i, a i * (f i - m)) ^ 2 := by
  have e : ∀ x y, a x * a y * (f x - f y) ^ 2 =
      a x * (f x - m) ^ 2 * a y + a x * (a y * (f y - m) ^ 2) -
        2 * (a x * (f x - m)) * (a y * (f y - m)) := fun x y => by ring
  simp only [e, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
  ring

lemma sum_sum_div_mul_sq_sub {ι : Type*} [Fintype ι] {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (f : ι → ℝ) :
    ∑ x, ∑ y, a x * a y / (∑ i, a i) * (f x - f y) ^ 2 =
      2 * ∑ y, a y * (f y - (∑ i, a i * f i) / ∑ i, a i) ^ 2 := by
  by_cases h0 : ∑ i, a i = 0
  · have hz : ∀ i, a i = 0 := fun i =>
      (sum_eq_zero_iff_of_nonneg fun i _ => ha i).mp h0 i (mem_univ i)
    simp [hz]
  · have hs : ∑ i, a i * (f i - (∑ i, a i * f i) / ∑ i, a i) = 0 := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul]
      rw [mul_div_cancel₀ _ h0, sub_self]
    have key := sum_sum_mul_mul_sq_sub a f ((∑ i, a i * f i) / ∑ i, a i)
    rw [hs] at key
    have e : ∀ x y, a x * a y / (∑ i, a i) * (f x - f y) ^ 2 =
        (a x * a y * (f x - f y) ^ 2) / ∑ i, a i := fun x y => by ring
    simp only [e, ← sum_div, key]
    rw [div_eq_iff h0]
    ring

lemma energy_update_harmonicValue {w : Fin n → Fin n → ℝ} (hw : IsWeight w) (k : Fin n)
    (f : Fin n → ℝ) :
    energy w (Function.update f k (harmonicValue w k f)) = energy (kronStep w k) f := by
  set m := harmonicValue w k f with hm
  set g := Function.update f k m with hg
  have hgk : g k = m := by rw [hg, Function.update_self]
  have hgx : ∀ x, x ≠ k → g x = f x := fun x hx => by rw [hg, Function.update_of_ne hx]
  have e1 : ∀ x y, w x y * (g x - g y) ^ 2 =
      (if x ≠ k ∧ y ≠ k then w x y * (f x - f y) ^ 2 else 0) +
        ((if x = k then w k y * (f y - m) ^ 2 else 0) +
          (if y = k then w k x * (f x - m) ^ 2 else 0)) := by
    intro x y
    by_cases hx : x = k <;> by_cases hy : y = k
    · rw [hx, hy]
      simp [hw.2.2]
    · rw [hx, ite_eq_right (show ¬ (k ≠ k ∧ y ≠ k) by tauto), ite_eq_left rfl,
        ite_eq_right hy, hgk, hgx y hy]
      ring
    · rw [hy, ite_eq_right (show ¬ (x ≠ k ∧ k ≠ k) by tauto), ite_eq_right hx,
        ite_eq_left rfl, hgk, hgx x hx, hw.1 x k]
      ring
    · rw [ite_eq_left (show x ≠ k ∧ y ≠ k from ⟨hx, hy⟩), ite_eq_right hx, ite_eq_right hy,
        hgx x hx, hgx y hy]
      ring
  have e2 : ∀ x y, kronStep w k x y * (f x - f y) ^ 2 =
      (if x ≠ k ∧ y ≠ k then w x y * (f x - f y) ^ 2 else 0) +
        w k x * w k y / degree w k * (f x - f y) ^ 2 := by
    intro x y
    unfold kronStep
    by_cases hx : x = k
    · rw [hx]
      simp [hw.2.2]
    · by_cases hy : y = k
      · rw [hy]
        simp [hw.2.2]
      · by_cases hxy : x = y
        · rw [hxy]
          simp
        · rw [ite_eq_right (show ¬ (x = k ∨ y = k ∨ x = y) by tauto),
            ite_eq_left (show x ≠ k ∧ y ≠ k from ⟨hx, hy⟩), hw.1 x k]
          ring
  have hsum : ∑ x, ∑ y, w k x * w k y / degree w k * (f x - f y) ^ 2 =
      2 * ∑ y, w k y * (f y - m) ^ 2 := by
    simp only [hm, harmonicValue, degree]
    exact sum_sum_div_mul_sq_sub (hw.2.1 k) f
  have hI2 : ∑ x, ∑ y, (if x = k then w k y * (f y - m) ^ 2 else 0) =
      ∑ y, w k y * (f y - m) ^ 2 := by
    rw [Fintype.sum_eq_single k fun x hx => by simp [hx]]
    simp
  have hI3 : ∑ x, ∑ y, (if y = k then w k x * (f x - m) ^ 2 else 0) =
      ∑ y, w k y * (f y - m) ^ 2 := by
    refine sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_eq_single k fun y hy => by simp [hy]]
    simp
  unfold energy
  simp only [e1, e2, sum_add_distrib]
  rw [hsum, hI2, hI3]
  ring

lemma energy_restrictWeight_le {v : Fin n → Fin n → ℝ} (hv : IsWeight v) (B : Finset (Fin n))
    {f g : Fin n → ℝ} (hfg : ∀ x ∈ B, f x = g x) :
    energy (restrictWeight v B) f ≤ energy v g := by
  unfold energy restrictWeight
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  split_ifs with h
  · rw [hfg x h.1, hfg y h.2]
  · rw [zero_mul]
    exact mul_nonneg (hv.2.1 x y) (sq_nonneg _)

lemma restrictWeight_restrictWeight (v : Fin n → Fin n → ℝ) (B B' : Finset (Fin n)) :
    restrictWeight (restrictWeight v B) B' = restrictWeight v (B ∩ B') := by
  funext x y
  unfold restrictWeight
  simp only [mem_inter]
  split_ifs <;> tauto

lemma energy_restrictWeight_le_kronStep {v w : Fin n → Fin n → ℝ} (hv : IsWeight v)
    (hw : IsWeight w) (h : ∀ f, energy v f ≤ energy w f) (k : Fin n) (f : Fin n → ℝ) :
    energy (restrictWeight v (univ.erase k)) f ≤ energy (kronStep w k) f := by
  rw [← energy_update_harmonicValue hw k f]
  refine (energy_restrictWeight_le hv _ fun x hx => ?_).trans (h _)
  rw [Function.update_of_ne (ne_of_mem_erase hx)]

lemma laplacian_mulVec {u : Fin n → Fin n → ℝ} (hu : ∀ i, u i i = 0) (f : Fin n → ℝ)
    (i : Fin n) : (laplacian u *ᵥ f) i = ∑ j, u i j * (f i - f j) := by
  have e : ∀ j, laplacian u i j * f j =
      (if i = j then (∑ k, u i k) * f i else 0) - u i j * f j := by
    intro j
    unfold laplacian
    split_ifs with h
    · subst h
      rw [hu]
      ring
    · ring
  simp only [mulVec, dotProduct, e, sum_sub_distrib, sum_ite_eq, mem_univ, ↓reduceIte, mul_sub,
    sum_mul]

lemma dotProduct_laplacian_mulVec {u : Fin n → Fin n → ℝ} (hu : IsWeight u) (f : Fin n → ℝ) :
    f ⬝ᵥ (laplacian u *ᵥ f) = energy u f / 2 := by
  have h1 : f ⬝ᵥ (laplacian u *ᵥ f) = ∑ i, ∑ j, u i j * f i * (f i - f j) := by
    simp only [dotProduct, laplacian_mulVec hu.2.2, mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  have h2 : ∑ i, ∑ j, u i j * f j * (f j - f i) = ∑ i, ∑ j, u i j * f i * (f i - f j) := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hu.1 j i]
  have h3 : energy u f = ∑ i, ∑ j, u i j * f i * (f i - f j) +
      ∑ i, ∑ j, u i j * f j * (f j - f i) := by
    unfold energy
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    ring
  rw [h1, h3, h2]
  ring

lemma energy_le_of_laplacian_le {u w : Fin n → Fin n → ℝ} (hu : IsWeight u) (hw : IsWeight w)
    (h : laplacian u ≤ laplacian w) (f : Fin n → ℝ) : energy u f ≤ energy w f := by
  have h0 := (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg f
  rw [star_trivial, sub_mulVec, dotProduct_sub, dotProduct_laplacian_mulVec hu,
    dotProduct_laplacian_mulVec hw] at h0
  linarith

lemma degree_le_of_energy_le {u w : Fin n → Fin n → ℝ} (hu : IsWeight u) (hw : IsWeight w)
    (h : ∀ f, energy u f ≤ energy w f) (k : Fin n) : degree u k ≤ degree w k := by
  have e : ∀ v : Fin n → Fin n → ℝ, IsWeight v →
      energy v (fun x => if x = k then 1 else 0) = 2 * degree v k := by
    intro v hv
    unfold energy degree
    have e' : ∀ x y, v x y * ((if x = k then (1 : ℝ) else 0) - if y = k then 1 else 0) ^ 2 =
        (if x = k then v k y else 0) + (if y = k then v k x else 0) := by
      intro x y
      by_cases hx : x = k <;> by_cases hy : y = k
      · subst hx; subst hy
        simp [hv.2.2]
      · subst hx
        simp [hy]
      · subst hy
        simp [hx, hv.1 x y]
      · simp [hx, hy]
    have h1 : ∑ x, ∑ y, (if x = k then v k y else 0) = ∑ y, v k y := by
      rw [Fintype.sum_eq_single k fun x hx => by simp [hx]]
      simp
    have h2 : ∑ x, ∑ y, (if y = k then v k x else 0) = ∑ y, v k y := by
      refine sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_eq_single k fun y hy => by simp [hy]]
      simp
    simp only [e', sum_add_distrib]
    rw [h1, h2]
    ring
  have := h fun x => if x = k then 1 else 0
  rw [e u hu, e w hw] at this
  linarith

noncomputable def kronReduction (w : Fin n → Fin n → ℝ) (L : List (Fin n)) :
    Fin n → Fin n → ℝ :=
  L.foldl kronStep w

noncomputable def kronReductionTo (w : Fin n → Fin n → ℝ) (B : Finset (Fin n)) :
    Fin n → Fin n → ℝ :=
  kronReduction w Bᶜ.toList

lemma kronReduction_cons (w : Fin n → Fin n → ℝ) (k : Fin n) (L : List (Fin n)) :
    kronReduction w (k :: L) = kronReduction (kronStep w k) L := rfl

lemma isWeight_kronReduction {w : Fin n → Fin n → ℝ} (hw : IsWeight w) (L : List (Fin n)) :
    IsWeight (kronReduction w L) := by
  induction L generalizing w with
  | nil => exact hw
  | cons k L ih => exact ih (isWeight_kronStep hw k)

lemma energy_restrictWeight_le_kronReduction {v w : Fin n → Fin n → ℝ} (hv : IsWeight v)
    (hw : IsWeight w) (h : ∀ f, energy v f ≤ energy w f) (L : List (Fin n)) (f : Fin n → ℝ) :
    energy (restrictWeight v (univ.filter fun x => x ∉ L)) f ≤ energy (kronReduction w L) f := by
  induction L generalizing v w with
  | nil =>
    have e : restrictWeight v (univ.filter fun x => x ∉ ([] : List (Fin n))) = v := by
      funext x y
      simp [restrictWeight]
    rw [e]
    exact h f
  | cons k L ih =>
    have h1 := ih (isWeight_restrictWeight hv (univ.erase k)) (isWeight_kronStep hw k)
      (energy_restrictWeight_le_kronStep hv hw h k)
    rw [restrictWeight_restrictWeight] at h1
    have e : univ.erase k ∩ univ.filter (fun x => x ∉ L) =
        univ.filter fun x => x ∉ k :: L := by
      ext x
      simp
    rw [e] at h1
    exact h1

lemma energy_restrictWeight_le_kronReductionTo {v w : Fin n → Fin n → ℝ} (hv : IsWeight v)
    (hw : IsWeight w) (h : ∀ f, energy v f ≤ energy w f) (B : Finset (Fin n))
    (f : Fin n → ℝ) : energy (restrictWeight v B) f ≤ energy (kronReductionTo w B) f := by
  have e : univ.filter (fun x => x ∉ Bᶜ.toList) = B := by
    ext x
    simp
  have := energy_restrictWeight_le_kronReduction hv hw h Bᶜ.toList f
  rw [e] at this
  exact this

end B0156
