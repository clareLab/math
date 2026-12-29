module

public import B0184.Rigidity.Residual

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {A B V : Type} [Fintype A] [Fintype B] [Fintype V]

def labelVector (K : A × B → V → ℝ) (s : A → V → ℝ) (t : B → V → ℝ) (z : A × B) (w : V) : ℝ :=
  s z.1 w * t z.2 w / K z w / ∑ u, s z.1 u * t z.2 u / K z u

def outputOf (K : A × B → V → ℝ) (q : A × B → ℝ) (w : V) : ℝ := ∑ z, q z * K z w

def rowOf (q : A × B → ℝ) (x : A) : ℝ := ∑ y, q (x, y)

def colOf (q : A × B → ℝ) (y : B) : ℝ := ∑ x, q (x, y)

def rowOutput (K : A × B → V → ℝ) (q : A × B → ℝ) (x : A) (w : V) : ℝ :=
  ∑ y, q (x, y) * K (x, y) w

def colOutput (K : A × B → V → ℝ) (q : A × B → ℝ) (y : B) (w : V) : ℝ :=
  ∑ x, q (x, y) * K (x, y) w

def productError (K : A × B → V → ℝ) (q : A × B → ℝ) : ℝ :=
  ∑ z, ∑ w, |q z * K z w * outputOf K q w - rowOutput K q z.1 w * colOutput K q z.2 w|

def rowError (K : A × B → V → ℝ) (s : A → V → ℝ) (q : A × B → ℝ) : ℝ :=
  ∑ x, ∑ w, |rowOutput K q x w - rowOf q x * s x w|

def colError (K : A × B → V → ℝ) (t : B → V → ℝ) (q : A × B → ℝ) : ℝ :=
  ∑ y, ∑ w, |colOutput K q y w - colOf q y * t y w|

variable {K : A × B → V → ℝ} {s : A → V → ℝ} {t : B → V → ℝ} {q : A × B → ℝ} {κ : ℝ}

omit [Fintype V] in
theorem sum_colOutput (w : V) : ∑ y, colOutput K q y w = outputOf K q w := by
  unfold colOutput outputOf
  rw [sum_comm, ← Fintype.sum_prod_type']

theorem outputOf_le_one (hq : IsLaw q) (hK : ∀ z, IsLaw (K z)) (w : V) :
    outputOf K q w ≤ 1 := by
  rw [← hq.2]
  refine sum_le_sum fun z _ => ?_
  have h1 : K z w ≤ 1 := by
    rw [← (hK z).2]
    exact single_le_sum (fun i _ => (hK z).1 i) (mem_univ w)
  nlinarith [hq.1 z, (hK z).1 w]

theorem outputOf_nonneg (hq : IsLaw q) (hK : ∀ z, IsLaw (K z)) (w : V) :
    0 ≤ outputOf K q w :=
  sum_nonneg fun z _ => mul_nonneg (hq.1 z) ((hK z).1 w)

theorem sum_outputOf (hq : IsLaw q) (hK : ∀ z, IsLaw (K z)) : ∑ w, outputOf K q w = 1 := by
  unfold outputOf
  rw [sum_comm]
  simp only [← mul_sum, (hK _).2, mul_one]
  exact hq.2

theorem sum_rowOf (hq : IsLaw q) : ∑ x, rowOf q x = 1 := by
  unfold rowOf
  rw [← Fintype.sum_prod_type']
  exact hq.2

omit [Fintype V] in
theorem cell_split (z : A × B) (w : V) (hCW : 0 ≤ colOutput K q z.2 w)
    (hRs : 0 ≤ rowOf q z.1 * s z.1 w) :
    |q z * K z w * outputOf K q w - rowOf q z.1 * colOf q z.2 * (s z.1 w * t z.2 w)| ≤
      |q z * K z w * outputOf K q w - rowOutput K q z.1 w * colOutput K q z.2 w| +
        |rowOutput K q z.1 w - rowOf q z.1 * s z.1 w| * colOutput K q z.2 w +
        rowOf q z.1 * s z.1 w * |colOutput K q z.2 w - colOf q z.2 * t z.2 w| := by
  have e : q z * K z w * outputOf K q w - rowOf q z.1 * colOf q z.2 * (s z.1 w * t z.2 w) =
      (q z * K z w * outputOf K q w - rowOutput K q z.1 w * colOutput K q z.2 w) +
        (rowOutput K q z.1 w - rowOf q z.1 * s z.1 w) * colOutput K q z.2 w +
        rowOf q z.1 * s z.1 w * (colOutput K q z.2 w - colOf q z.2 * t z.2 w) := by ring
  rw [e]
  refine (abs_add_three _ _ _).trans (le_of_eq ?_)
  rw [abs_mul (rowOutput K q z.1 w - rowOf q z.1 * s z.1 w) (colOutput K q z.2 w),
    abs_mul (rowOf q z.1 * s z.1 w), abs_of_nonneg hCW, abs_of_nonneg hRs]

theorem posterior_cell (hq : IsLaw q) (hK : ∀ z, IsLaw (K z)) (hκ : 0 < κ)
    (hlow : ∀ z, 0 < q z → ∀ w, κ ≤ K z w) (hs0 : ∀ x w, 0 ≤ s x w) (ht0 : ∀ y w, 0 ≤ t y w)
    (hN : ∀ z, 0 < q z → 0 < ∑ u, s z.1 u * t z.2 u / K z u) (z : A × B) :
    q z * ∑ w, |outputOf K q w - labelVector K s t z w| ≤
      2 / κ * ∑ w, |q z * K z w * outputOf K q w -
        rowOf q z.1 * colOf q z.2 * (s z.1 w * t z.2 w)| := by
  rcases (hq.1 z).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]
    exact mul_nonneg (div_nonneg zero_le_two hκ.le) (sum_nonneg fun _ _ => abs_nonneg _)
  have hN' := hN z hpos
  have hKpos : ∀ w, 0 < K z w := fun w => lt_of_lt_of_le hκ (hlow z hpos w)
  set N := ∑ u, s z.1 u * t z.2 u / K z u with hNdef
  set c := rowOf q z.1 * colOf q z.2 * N with hc
  have hNne := hN'.ne'
  have hb : ∀ w, rowOf q z.1 * colOf q z.2 * (s z.1 w * t z.2 w / K z w) =
      c * labelVector K s t z w := by
    intro w
    unfold labelVector
    rw [← hNdef, hc]
    field_simp
  have hL : ∑ w, labelVector K s t z w = 1 := by
    unfold labelVector
    rw [← sum_div, ← hNdef]
    exact div_self hNne
  have hL0 : ∀ w, 0 ≤ labelVector K s t z w := fun w =>
    div_nonneg (div_nonneg (mul_nonneg (hs0 _ _) (ht0 _ _)) (hKpos w).le) hN'.le
  have hD : ∑ w, |q z * outputOf K q w - c * labelVector K s t z w| ≤
      1 / κ * ∑ w, |q z * K z w * outputOf K q w -
        rowOf q z.1 * colOf q z.2 * (s z.1 w * t z.2 w)| := by
    rw [mul_sum]
    refine sum_le_sum fun w _ => ?_
    have hk := (hKpos w).ne'
    have e : q z * outputOf K q w - c * labelVector K s t z w =
        (q z * K z w * outputOf K q w - rowOf q z.1 * colOf q z.2 * (s z.1 w * t z.2 w)) /
          K z w := by
      rw [← hb w]
      field_simp
    rw [e, abs_div, abs_of_pos (hKpos w), one_div_mul_eq_div]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hκ (hlow z hpos w)
  have hsum : |c - q z| ≤ ∑ w, |q z * outputOf K q w - c * labelVector K s t z w| := by
    have e : c - q z = ∑ w, (c * labelVector K s t z w - q z * outputOf K q w) := by
      rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hL, sum_outputOf hq hK]
      ring
    rw [e]
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    exact sum_congr rfl fun w _ => abs_sub_comm _ _
  have hmain : q z * ∑ w, |outputOf K q w - labelVector K s t z w| ≤
      ∑ w, |q z * outputOf K q w - c * labelVector K s t z w| + |c - q z| := by
    rw [mul_sum]
    have h1 : ∀ w, q z * |outputOf K q w - labelVector K s t z w| ≤
        |q z * outputOf K q w - c * labelVector K s t z w| +
          |c - q z| * labelVector K s t z w := by
      intro w
      have e1 : q z * |outputOf K q w - labelVector K s t z w| =
          |q z * outputOf K q w - q z * labelVector K s t z w| := by
        rw [← mul_sub, abs_mul, abs_of_pos hpos]
      have e2 : |c * labelVector K s t z w - q z * labelVector K s t z w| =
          |c - q z| * labelVector K s t z w := by
        rw [← sub_mul, abs_mul, abs_of_nonneg (hL0 w)]
      rw [e1, ← e2]
      exact abs_sub_le _ _ _
    refine (sum_le_sum fun w _ => h1 w).trans (le_of_eq ?_)
    rw [sum_add_distrib, ← mul_sum, hL, mul_one]
  have h2 : 2 / κ = 2 * (1 / κ) := by ring
  rw [h2, mul_assoc]
  linarith

theorem posterior_estimate (hq : IsLaw q) (hK : ∀ z, IsLaw (K z)) (hκ : 0 < κ)
    (hlow : ∀ z, 0 < q z → ∀ w, κ ≤ K z w) (hs0 : ∀ x w, 0 ≤ s x w) (hs1 : ∀ x w, s x w ≤ 1)
    (ht0 : ∀ y w, 0 ≤ t y w) (hN : ∀ z, 0 < q z → 0 < ∑ u, s z.1 u * t z.2 u / K z u) :
    ∑ z, q z * ∑ w, |outputOf K q w - labelVector K s t z w| ≤
      2 / κ * (productError K q + rowError K s q + colError K t q) := by
  have hRX : ∀ x, 0 ≤ rowOf q x := fun x => sum_nonneg fun y _ => hq.1 _
  have hCW : ∀ y w, 0 ≤ colOutput K q y w := fun y w =>
    sum_nonneg fun x _ => mul_nonneg (hq.1 _) ((hK _).1 w)
  refine (sum_le_sum fun z _ => posterior_cell hq hK hκ hlow hs0 ht0 hN z).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_two hκ.le)
  have b2 : ∑ z : A × B, ∑ w, |rowOutput K q z.1 w - rowOf q z.1 * s z.1 w| *
      colOutput K q z.2 w ≤ rowError K s q := by
    simp only [Fintype.sum_prod_type]
    unfold rowError
    refine sum_le_sum fun x _ => ?_
    rw [sum_comm]
    refine sum_le_sum fun w _ => ?_
    rw [← mul_sum, sum_colOutput]
    exact mul_le_of_le_one_right (abs_nonneg _) (outputOf_le_one hq hK w)
  have b3 : ∑ z : A × B, ∑ w, rowOf q z.1 * s z.1 w *
      |colOutput K q z.2 w - colOf q z.2 * t z.2 w| ≤ colError K t q := by
    simp only [Fintype.sum_prod_type]
    rw [sum_comm]
    unfold colError
    refine sum_le_sum fun y _ => ?_
    rw [sum_comm]
    refine sum_le_sum fun w _ => ?_
    rw [← sum_mul]
    have h1 : ∑ x, rowOf q x * s x w ≤ 1 :=
      (sum_le_sum fun x _ => mul_le_of_le_one_right (hRX x) (hs1 x w)).trans_eq (sum_rowOf hq)
    exact mul_le_of_le_one_left (abs_nonneg _) h1
  have b1 : ∑ z : A × B, ∑ w : V,
      |q z * K z w * outputOf K q w - rowOf q z.1 * colOf q z.2 * (s z.1 w * t z.2 w)| ≤
      ∑ z : A × B, ∑ w : V,
        (|q z * K z w * outputOf K q w - rowOutput K q z.1 w * colOutput K q z.2 w| +
          |rowOutput K q z.1 w - rowOf q z.1 * s z.1 w| * colOutput K q z.2 w +
          rowOf q z.1 * s z.1 w * |colOutput K q z.2 w - colOf q z.2 * t z.2 w|) :=
    sum_le_sum fun z _ => sum_le_sum fun w _ =>
      cell_split z w (hCW _ _) (mul_nonneg (hRX _) (hs0 _ _))
  simp only [sum_add_distrib] at b1
  unfold productError
  linarith

end B0184
