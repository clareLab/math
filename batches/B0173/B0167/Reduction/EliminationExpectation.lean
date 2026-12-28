module

public import B0167.Reduction.KronReduction
public import B0167.Reduction.BernoulliExpectation
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

namespace B0167

open Finset B0118

noncomputable section

variable {n : ℕ}

def weightedPairSum (v d : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, v i j * d i j

def weightedVertexSum (v d : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) : ℝ :=
  ∑ i, v i k * d i k

theorem weightedVertexSum_nonneg {v d : Matrix (Fin n) (Fin n) ℝ} (hv : IsWeight v)
    (hdn : ∀ i j, 0 ≤ d i j) (k : Fin n) : 0 ≤ weightedVertexSum v d k :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hv.2.2 i k) (hdn i k)

theorem sum_mul_eq_weightedVertexSum {v d : Matrix (Fin n) (Fin n) ℝ} (hv : IsWeight v)
    (hds : ∀ i j, d i j = d j i) (x : Fin n) :
    ∑ j, v x j * d x j = weightedVertexSum v d x :=
  Finset.sum_congr rfl fun j _ => by rw [hv.1.apply x j, hds x j]

theorem sum_weight_comm {v : Matrix (Fin n) (Fin n) ℝ} (hv : IsWeight v) (x : Fin n) :
    ∑ i, v i x = ∑ a, v x a :=
  Finset.sum_congr rfl fun i _ => hv.1.apply x i

theorem sum_sum_sub_sub_add (a b c e f : Fin n → Fin n → ℝ) (Γ : ℝ) :
    ∑ i, ∑ j, (a i j - b i j - c i j + Γ * (e i j + f i j)) =
      ∑ i, ∑ j, a i j - ∑ i, ∑ j, b i j - ∑ i, ∑ j, c i j +
        Γ * (∑ i, ∑ j, e i j + ∑ i, ∑ j, f i j) := by
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

theorem sum_sub_add (a b e f : Fin n → ℝ) (Γ : ℝ) :
    ∑ i, (a i - b i + Γ * (e i + f i)) = ∑ i, a i - ∑ i, b i + Γ * (∑ i, e i + ∑ i, f i) := by
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

theorem weightedPairSum_vertexElimination_le {v : Matrix (Fin n) (Fin n) ℝ} (hv : IsWeight v)
    {d : Matrix (Fin n) (Fin n) ℝ} {Γ : ℝ} (hds : ∀ i j, d i j = d j i)
    (hdn : ∀ i j, 0 ≤ d i j)
    (hdt : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → d i j ≤ Γ * (d i k + d k j)) (hΓ : 0 ≤ Γ)
    (x : Fin n) :
    weightedPairSum (vertexElimination v x) d ≤
      weightedPairSum v d + 2 * (Γ - 1) * weightedVertexSum v d x := by
  have hd0 := hv.2.1
  have hn := hv.2.2
  have hWn : 0 ≤ ∑ a, v x a := Finset.sum_nonneg fun a _ => hn x a
  have hterm : ∀ i j, vertexElimination v x i j * d i j ≤
      v i j * d i j - (if i = x then v x j * d x j else 0) -
        (if j = x then v i x * d i x else 0) +
        Γ * (v i x * d i x * (v x j / ∑ a, v x a) + v x j * d x j * (v i x / ∑ a, v x a)) := by
    intro i j
    by_cases hi : i = x
    · subst hi
      by_cases hj : j = i
      · subst hj
        simp [vertexElimination, hd0]
      · simp [vertexElimination, hj, hd0]
    by_cases hj : j = x
    · subst hj
      simp [vertexElimination, hi, hd0]
    by_cases hij : i = j
    · subst hij
      have h0 : vertexElimination v x i i = 0 := by simp [vertexElimination]
      rw [h0, ite_eq_right hi, ite_eq_right hi, hd0 i]
      have := mul_nonneg hΓ (add_nonneg
        (mul_nonneg (mul_nonneg (hn i x) (hdn i x)) (div_nonneg (hn x i) hWn))
        (mul_nonneg (mul_nonneg (hn x i) (hdn x i)) (div_nonneg (hn i x) hWn)))
      linarith
    · have h1 : vertexElimination v x i j = v i j + v i x * v x j / ∑ a, v x a := by
        simp [vertexElimination, hi, hj, hij]
      rw [h1, ite_eq_right hi, ite_eq_right hj, add_mul]
      have h3 : 0 ≤ v i x * v x j / ∑ a, v x a := div_nonneg (mul_nonneg (hn i x) (hn x j)) hWn
      have h4 := mul_le_mul_of_nonneg_left (hdt i j x hij hi hj) h3
      have e : v i x * v x j / (∑ a, v x a) * (Γ * (d i x + d x j)) =
          Γ * (v i x * d i x * (v x j / ∑ a, v x a) + v x j * d x j * (v i x / ∑ a, v x a)) := by
        ring
      linarith
  have hB : ∑ i, ∑ j, (if i = x then v x j * d x j else 0) = weightedVertexSum v d x := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact sum_mul_eq_weightedVertexSum hv hds x
  have hC : ∑ i, ∑ j, (if j = x then v i x * d i x else 0) = weightedVertexSum v d x := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rfl
  have hD : ∑ i, ∑ j, v i x * d i x * (v x j / ∑ a, v x a) =
      weightedVertexSum v d x * ((∑ a, v x a) / ∑ a, v x a) := by
    rw [← Finset.sum_mul_sum, ← Finset.sum_div]
    rfl
  have hE : ∑ i, ∑ j, v x j * d x j * (v i x / ∑ a, v x a) =
      weightedVertexSum v d x * ((∑ a, v x a) / ∑ a, v x a) := by
    rw [Finset.sum_comm, ← Finset.sum_mul_sum, ← Finset.sum_div, sum_weight_comm hv x,
      sum_mul_eq_weightedVertexSum hv hds x]
  have hsum : weightedPairSum (vertexElimination v x) d ≤ ∑ i, ∑ j,
      (v i j * d i j - (if i = x then v x j * d x j else 0) -
        (if j = x then v i x * d i x else 0) +
        Γ * (v i x * d i x * (v x j / ∑ a, v x a) + v x j * d x j * (v i x / ∑ a, v x a))) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
  have hsum2 := hsum.trans_eq (sum_sum_sub_sub_add _ _ _ _ _ Γ)
  rw [hB, hC, hD, hE] at hsum2
  have hA : ∑ i, ∑ j, v i j * d i j = weightedPairSum v d := rfl
  rw [hA] at hsum2
  have hS := weightedVertexSum_nonneg hv hdn x
  have hle : weightedVertexSum v d x * ((∑ a, v x a) / ∑ a, v x a) ≤ weightedVertexSum v d x :=
    mul_le_of_le_one_right hS (div_self_le_one _)
  have := mul_le_mul_of_nonneg_left hle hΓ
  nlinarith

theorem weightedVertexSum_vertexElimination_le {v : Matrix (Fin n) (Fin n) ℝ} (hv : IsWeight v)
    {d : Matrix (Fin n) (Fin n) ℝ} {Γ : ℝ} (_hds : ∀ i j, d i j = d j i)
    (hdn : ∀ i j, 0 ≤ d i j)
    (hdt : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → d i j ≤ Γ * (d i k + d k j)) (hΓ : 0 ≤ Γ)
    {x y : Fin n} (hxy : x ≠ y) :
    weightedVertexSum (vertexElimination v x) d y ≤
      weightedVertexSum v d y + (Γ - 1) * (v x y * d x y) +
        Γ * (v x y / ∑ a, v x a) * weightedVertexSum v d x := by
  have hd0 := hv.2.1
  have hn := hv.2.2
  have hWn : 0 ≤ ∑ a, v x a := Finset.sum_nonneg fun a _ => hn x a
  have hterm : ∀ i, vertexElimination v x i y * d i y ≤
      v i y * d i y - (if i = x then v x y * d x y else 0) +
        Γ * (v i x * d i x * (v x y / ∑ a, v x a) + v x y * d x y * (v i x / ∑ a, v x a)) := by
    intro i
    by_cases hi : i = x
    · subst hi
      simp [vertexElimination, hd0]
    by_cases hiy : i = y
    · subst hiy
      have h0 : vertexElimination v x i i = 0 := by simp [vertexElimination]
      rw [h0, ite_eq_right hi, hd0 i]
      have := mul_nonneg hΓ (add_nonneg
        (mul_nonneg (mul_nonneg (hn i x) (hdn i x)) (div_nonneg (hn x i) hWn))
        (mul_nonneg (mul_nonneg (hn x i) (hdn x i)) (div_nonneg (hn i x) hWn)))
      linarith
    · have h1 : vertexElimination v x i y = v i y + v i x * v x y / ∑ a, v x a := by
        simp [vertexElimination, hi, hiy, Ne.symm hxy]
      rw [h1, ite_eq_right hi, add_mul]
      have h3 : 0 ≤ v i x * v x y / ∑ a, v x a := div_nonneg (mul_nonneg (hn i x) (hn x y)) hWn
      have h4 := mul_le_mul_of_nonneg_left (hdt i y x hiy hi (Ne.symm hxy)) h3
      have e : v i x * v x y / (∑ a, v x a) * (Γ * (d i x + d x y)) =
          Γ * (v i x * d i x * (v x y / ∑ a, v x a) + v x y * d x y * (v i x / ∑ a, v x a)) := by
        ring
      linarith
  have hsum : weightedVertexSum (vertexElimination v x) d y ≤ ∑ i,
      (v i y * d i y - (if i = x then v x y * d x y else 0) +
        Γ * (v i x * d i x * (v x y / ∑ a, v x a) + v x y * d x y * (v i x / ∑ a, v x a))) :=
    Finset.sum_le_sum fun i _ => hterm i
  have hsum2 := hsum.trans_eq (sum_sub_add _ _ _ _ Γ)
  have hB : ∑ i, (if i = x then v x y * d x y else 0) = v x y * d x y := by simp
  have hA : ∑ i, v i y * d i y = weightedVertexSum v d y := rfl
  have hD : ∑ i, v i x * d i x * (v x y / ∑ a, v x a) =
      (v x y / ∑ a, v x a) * weightedVertexSum v d x := by
    rw [← Finset.sum_mul, mul_comm]
    rfl
  have hE : ∑ i, v x y * d x y * (v i x / ∑ a, v x a) =
      v x y * d x y * ((∑ a, v x a) / ∑ a, v x a) := by
    rw [← Finset.mul_sum, ← Finset.sum_div, sum_weight_comm hv x]
  rw [hA, hB, hD, hE] at hsum2
  have hvd : 0 ≤ v x y * d x y := mul_nonneg (hn x y) (hdn x y)
  have hle : v x y * d x y * ((∑ a, v x a) / ∑ a, v x a) ≤ v x y * d x y :=
    mul_le_of_le_one_right hvd (div_self_le_one _)
  have := mul_le_mul_of_nonneg_left hle hΓ
  nlinarith

theorem sum_weightedVertexSum_vertexElimination_le {v : Matrix (Fin n) (Fin n) ℝ}
    (hv : IsWeight v) {d : Matrix (Fin n) (Fin n) ℝ} {Γ : ℝ} (hds : ∀ i j, d i j = d j i)
    (hdn : ∀ i j, 0 ≤ d i j)
    (hdt : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → d i j ≤ Γ * (d i k + d k j)) (hΓ : 1 ≤ Γ)
    {x : Fin n} (P : Finset (Fin n)) (hxP : x ∉ P) :
    ∑ y ∈ P, weightedVertexSum (vertexElimination v x) d y ≤
      ∑ y ∈ P, weightedVertexSum v d y + (2 * Γ - 1) * weightedVertexSum v d x := by
  have hn := hv.2.2
  have hS := weightedVertexSum_nonneg hv hdn x
  have hWn : 0 ≤ ∑ a, v x a := Finset.sum_nonneg fun a _ => hn x a
  have h0 := Finset.sum_le_sum fun y (hy : y ∈ P) =>
    weightedVertexSum_vertexElimination_le hv hds hdn hdt (by linarith) (x := x) (y := y)
      (fun h => hxP (h ▸ hy))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h0
  have h1 : ∑ y ∈ P, (Γ - 1) * (v x y * d x y) ≤ (Γ - 1) * weightedVertexSum v d x := by
    rw [← Finset.mul_sum, ← sum_mul_eq_weightedVertexSum hv hds x]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg fun y =>
      mul_nonneg (hn x y) (hdn x y)) (by linarith)
  have h2 : ∑ y ∈ P, Γ * (v x y / ∑ a, v x a) * weightedVertexSum v d x ≤
      Γ * weightedVertexSum v d x := by
    have e : ∑ y ∈ P, Γ * (v x y / ∑ a, v x a) * weightedVertexSum v d x =
        Γ * weightedVertexSum v d x * ((∑ y ∈ P, v x y) / ∑ a, v x a) := by
      rw [Finset.sum_div, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [e]
    refine mul_le_of_le_one_right (mul_nonneg (by linarith) hS) (div_le_one_of_le₀ ?_ hWn)
    exact Finset.sum_le_univ_sum_of_nonneg fun y => hn x y
  linarith

theorem bernoulliExpectation_weightedPairSum_le {p : Fin n → ℝ}
    (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) {d : Matrix (Fin n) (Fin n) ℝ} {Γ : ℝ}
    (hds : ∀ i j, d i j = d j i) (hdn : ∀ i j, 0 ≤ d i j)
    (hdt : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → d i j ≤ Γ * (d i k + d k j)) (hΓ : 1 ≤ Γ)
    (hq : ∀ x, 1 - p x ≤ 1 / (4 * Γ)) (l : List (Fin n)) (hl : l.Nodup)
    (v : Matrix (Fin n) (Fin n) ℝ) (hv : IsWeight v) :
    bernoulliExpectation p l
        (fun B => weightedPairSum (eliminateList v (l.filter (· ∉ B))) d) ≤
      weightedPairSum v d + ∑ y ∈ l.toFinset, weightedVertexSum v d y := by
  induction l generalizing v with
  | nil => simp [bernoulliExpectation, eliminateList]
  | cons x l ih =>
    rw [List.nodup_cons] at hl
    simp only [bernoulliExpectation]
    have hkeep : (fun B : Finset (Fin n) =>
        weightedPairSum (eliminateList v ((x :: l).filter (· ∉ insert x B))) d)
        = (fun B : Finset (Fin n) => weightedPairSum (eliminateList v (l.filter (· ∉ B))) d) := by
      funext B
      have hL : (x :: l).filter (· ∉ insert x B) = l.filter (· ∉ B) := by
        rw [List.filter_cons_of_neg (by simp)]
        exact List.filter_congr fun y hy => by
          have hyx : y ≠ x := fun h => hl.1 (h ▸ hy)
          simp [Finset.mem_insert, hyx]
      rw [hL]
    have helim : bernoulliExpectation p l
        (fun B => weightedPairSum (eliminateList v ((x :: l).filter (· ∉ B))) d) =
        bernoulliExpectation p l (fun B => weightedPairSum
          (eliminateList (vertexElimination v x) (l.filter (· ∉ B))) d) :=
      bernoulliExpectation_congr p l fun B hB => by
        have hxB : x ∉ B := fun h => hl.1 (List.mem_toFinset.1 (hB h))
        rw [List.filter_cons_of_pos (by simpa using hxB)]
        rfl
    rw [hkeep, helim]
    have h1 := ih hl.2 v hv
    have h2 := ih hl.2 _ (isWeight_vertexElimination hv x)
    have h3 := weightedPairSum_vertexElimination_le hv hds hdn hdt (by linarith) x
    have h4 := sum_weightedVertexSum_vertexElimination_le hv hds hdn hdt hΓ l.toFinset
      (by simpa using hl.1)
    have h5 := weightedVertexSum_nonneg hv hdn x
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using hl.1)]
    have hpx := hp x
    have hq' : (1 - p x) * (4 * Γ) ≤ 1 := (le_div_iff₀ (by linarith)).1 (hq x)
    have key : (1 - p x) * (4 * Γ - 3) * weightedVertexSum v d x ≤ weightedVertexSum v d x := by
      have : (1 - p x) * (4 * Γ - 3) ≤ 1 := by nlinarith
      exact mul_le_of_le_one_left h5 this
    have hA := mul_le_mul_of_nonneg_left h1 hpx.1
    have h6 : bernoulliExpectation p l (fun B : Finset (Fin n) => weightedPairSum
        (eliminateList (vertexElimination v x) (l.filter (· ∉ B))) d) ≤ weightedPairSum v d +
          ∑ y ∈ l.toFinset, weightedVertexSum v d y + (4 * Γ - 3) * weightedVertexSum v d x := by
      linarith
    have hB := mul_le_mul_of_nonneg_left h6 (sub_nonneg.2 hpx.2)
    linarith

theorem bernoulliExpectation_weightedPairSum_le_two_mul {p : Fin n → ℝ}
    (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) {d : Matrix (Fin n) (Fin n) ℝ} {Γ : ℝ}
    (hds : ∀ i j, d i j = d j i) (hdn : ∀ i j, 0 ≤ d i j)
    (hdt : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → d i j ≤ Γ * (d i k + d k j)) (hΓ : 1 ≤ Γ)
    (hq : ∀ x, 1 - p x ≤ 1 / (4 * Γ)) (w : Matrix (Fin n) (Fin n) ℝ) (hw : IsWeight w) :
    bernoulliExpectation p (List.finRange n)
        (fun B => weightedPairSum (eliminateList w ((List.finRange n).filter (· ∉ B))) d) ≤
      2 * weightedPairSum w d := by
  have h := bernoulliExpectation_weightedPairSum_le hp hds hdn hdt hΓ hq (List.finRange n)
    (List.nodup_finRange n) w hw
  have e : ∑ y ∈ (List.finRange n).toFinset, weightedVertexSum w d y = weightedPairSum w d := by
    rw [List.toFinset_finRange]
    unfold weightedVertexSum weightedPairSum
    exact Finset.sum_comm
  linarith

end

end B0167
