module

public import B0144.Statements.Main

@[expose] public noncomputable section

open Finset

namespace B0144

variable {Q K : Type*} [Fintype Q] [DecidableEq Q] [Fintype K] [DecidableEq K]

omit [DecidableEq K] in
theorem sum_prod_mul_prod (w φ : Q → K → ℝ) :
    ∑ f : Q → K, (∏ e, w e (f e)) * ∏ e, φ e (f e) = ∏ e, ∑ j, w e j * φ e j := by
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun f _ => (prod_mul_distrib).symm

omit [DecidableEq K] in
theorem sum_prod_eq_one (w : Q → K → ℝ) (hw : ∀ e, ∑ j, w e j = 1) :
    ∑ f : Q → K, ∏ e, w e (f e) = 1 := by
  have := sum_prod_mul_prod w (fun _ _ => (1 : ℝ))
  simp only [prod_const_one, mul_one] at this
  rw [this]
  simp [hw]

omit [DecidableEq K] in
theorem sum_prod_mul_apply (w : Q → K → ℝ) (hw : ∀ e, ∑ j, w e j = 1) (c : Q) (g : K → ℝ) :
    ∑ f : Q → K, (∏ e, w e (f e)) * g (f c) = ∑ j, w c j * g j := by
  have := sum_prod_mul_prod w (fun e j => if e = c then g j else 1)
  have h2 : ∀ f : Q → K, (∏ e, (if e = c then g (f e) else 1)) = g (f c) :=
    fun f => Fintype.prod_ite_eq' c (fun e => g (f e))
  simp only [h2] at this
  rw [this]
  have h3 : ∀ e, ∑ j, w e j * (if e = c then g j else 1) =
      if e = c then ∑ j, w c j * g j else 1 := by
    intro e
    split_ifs with h
    · subst h; rfl
    · simp [hw]
  simp only [h3]
  exact Fintype.prod_ite_eq' c (fun _ => ∑ j, w c j * g j)

theorem sum_prod_mul_indicator (w : Q → K → ℝ) (hw : ∀ e, ∑ j, w e j = 1) {c c' : Q}
    (hc : c ≠ c') (j j' : K) :
    ∑ f : Q → K, (∏ e, w e (f e)) *
      ((if f c = j then (1 : ℝ) else 0) * (if f c' = j' then 1 else 0)) = w c j * w c' j' := by
  have h1 : ∀ f : Q → K, (if f c = j then (1 : ℝ) else 0) * (if f c' = j' then 1 else 0) =
      ∏ e, (if e = c then (if f e = j then (1 : ℝ) else 0) else 1) *
        (if e = c' then (if f e = j' then 1 else 0) else 1) := by
    intro f
    rw [prod_mul_distrib, Fintype.prod_ite_eq' c (fun e => if f e = j then (1 : ℝ) else 0),
      Fintype.prod_ite_eq' c' (fun e => if f e = j' then (1 : ℝ) else 0)]
  simp only [h1]
  rw [sum_prod_mul_prod w (fun e k => (if e = c then (if k = j then (1 : ℝ) else 0) else 1) *
    (if e = c' then (if k = j' then 1 else 0) else 1))]
  have h4 : ∀ e, ∑ k, w e k * ((if e = c then (if k = j then (1 : ℝ) else 0) else 1) *
      (if e = c' then (if k = j' then 1 else 0) else 1)) =
      (if e = c then w c j else 1) * (if e = c' then w c' j' else 1) := by
    intro e
    by_cases hec : e = c
    · subst hec
      simp [hc]
    · by_cases hec2 : e = c'
      · subst hec2
        simp [hec]
      · simp [hec, hec2, hw]
  simp only [h4]
  rw [prod_mul_distrib, Fintype.prod_ite_eq' c (fun _ => w c j),
    Fintype.prod_ite_eq' c' (fun _ => w c' j')]

theorem sum_prod_mul_apply₂ (w : Q → K → ℝ) (hw : ∀ e, ∑ j, w e j = 1) {c c' : Q}
    (hc : c ≠ c') (g : K → K → ℝ) :
    ∑ f : Q → K, (∏ e, w e (f e)) * g (f c) (f c') =
      ∑ j, ∑ j', w c j * w c' j' * g j j' := by
  have hexp : ∀ f : Q → K, g (f c) (f c') = ∑ j, ∑ j', g j j' *
      ((if f c = j then (1 : ℝ) else 0) * (if f c' = j' then 1 else 0)) := by
    intro f
    rw [sum_eq_single (f c), sum_eq_single (f c')]
    · simp
    all_goals first
      | (intro b _ hb; simp [Ne.symm hb])
      | simp
  rw [show (∑ f : Q → K, (∏ e, w e (f e)) * g (f c) (f c')) =
      ∑ f : Q → K, (∏ e, w e (f e)) * ∑ j, ∑ j', g j j' *
        ((if f c = j then (1 : ℝ) else 0) * (if f c' = j' then 1 else 0)) from
    sum_congr rfl fun f _ => by rw [hexp f]]
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j' _ => ?_
  rw [← sum_prod_mul_indicator w hw hc j j', sum_mul]
  exact sum_congr rfl fun f _ => by ring

omit [DecidableEq K] in
theorem le_sum_prod_mul (w : Q → K → ℝ) (hw : ∀ e, ∑ j, w e j = 1) (hw0 : ∀ e j, 0 ≤ w e j)
    (F : (Q → K) → ℝ) (d : ℝ) (hd : ∀ f, d ≤ F f) :
    d ≤ ∑ f : Q → K, (∏ e, w e (f e)) * F f := by
  calc d = ∑ f : Q → K, (∏ e, w e (f e)) * d := by
        rw [← sum_mul, sum_prod_eq_one w hw, one_mul]
    _ ≤ _ := sum_le_sum fun f _ =>
        mul_le_mul_of_nonneg_left (hd f) (prod_nonneg fun e _ => hw0 e (f e))

end B0144
