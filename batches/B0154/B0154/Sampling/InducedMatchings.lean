module

public import B0154.Sampling.ProductWeights
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

namespace B0154

open Finset Classical Real

noncomputable section

variable {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ] {m : ℕ}

def pairExpect (πA : α → ℝ) (πB : β → ℝ) (G : (Fin m → α) → (Fin m → β) → ℝ) : ℝ :=
  ∑ x, ∑ y, piWeight πA x * piWeight πB y * G x y

theorem pairExpect_mono {πA : α → ℝ} {πB : β → ℝ} (hA : ∀ a, 0 ≤ πA a) (hB : ∀ b, 0 ≤ πB b)
    {G G' : (Fin m → α) → (Fin m → β) → ℝ} (h : ∀ x y, G x y ≤ G' x y) :
    pairExpect πA πB G ≤ pairExpect πA πB G' :=
  sum_le_sum fun x _ => sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h x y)
    (mul_nonneg (piWeight_nonneg hA x) (piWeight_nonneg hB y))

theorem pairExpect_sub (πA : α → ℝ) (πB : β → ℝ) (G G' : (Fin m → α) → (Fin m → β) → ℝ) :
    pairExpect πA πB (fun x y => G x y - G' x y) =
      pairExpect πA πB G - pairExpect πA πB G' := by
  simp only [pairExpect, mul_sub, sum_sub_distrib]

theorem pairExpect_add (πA : α → ℝ) (πB : β → ℝ) (G G' : (Fin m → α) → (Fin m → β) → ℝ) :
    pairExpect πA πB (fun x y => G x y + G' x y) =
      pairExpect πA πB G + pairExpect πA πB G' := by
  simp only [pairExpect, mul_add, sum_add_distrib]

theorem pairExpect_mul_const (πA : α → ℝ) (πB : β → ℝ) (G : (Fin m → α) → (Fin m → β) → ℝ)
    (c : ℝ) : pairExpect πA πB (fun x y => G x y * c) = pairExpect πA πB G * c := by
  rw [pairExpect, pairExpect, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun y _ => by ring

theorem pairExpect_sum {ι : Type} (s : Finset ι) (πA : α → ℝ) (πB : β → ℝ)
    (G : ι → (Fin m → α) → (Fin m → β) → ℝ) :
    pairExpect πA πB (fun x y => ∑ i ∈ s, G i x y) = ∑ i ∈ s, pairExpect πA πB (G i) := by
  simp only [pairExpect, mul_sum]
  calc ∑ x, ∑ y, ∑ i ∈ s, piWeight πA x * piWeight πB y * G i x y
      = ∑ x, ∑ i ∈ s, ∑ y, piWeight πA x * piWeight πB y * G i x y :=
        sum_congr rfl fun x _ => sum_comm
    _ = _ := sum_comm

theorem pairExpect_const {πA : α → ℝ} {πB : β → ℝ} (hA1 : ∑ a, πA a = 1)
    (hB1 : ∑ b, πB b = 1) (c : ℝ) : pairExpect πA πB (m := m) (fun _ _ => c) = c := by
  have h : ∀ x : Fin m → α, ∑ y : Fin m → β, piWeight πA x * piWeight πB y * c =
      piWeight πA x * c := fun x => by
    rw [← sum_mul, ← mul_sum, sum_piWeight hB1, mul_one]
  rw [pairExpect, sum_congr rfl fun x _ => h x, ← sum_mul, sum_piWeight hA1, one_mul]

theorem exists_le_pairExpect {πA : α → ℝ} {πB : β → ℝ} (hA : ∀ a, 0 ≤ πA a)
    (hA1 : ∑ a, πA a = 1) (hB : ∀ b, 0 ≤ πB b) (hB1 : ∑ b, πB b = 1)
    (G : (Fin m → α) → (Fin m → β) → ℝ) : ∃ x y, pairExpect πA πB G ≤ G x y := by
  have hα : Nonempty α := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hA1
  have hβ : Nonempty β := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hB1
  obtain ⟨p, -, hp⟩ := exists_max_image (univ : Finset ((Fin m → α) × (Fin m → β)))
    (fun p => G p.1 p.2) univ_nonempty
  refine ⟨p.1, p.2, ?_⟩
  calc pairExpect πA πB G ≤ pairExpect πA πB (fun _ _ => G p.1 p.2) :=
        pairExpect_mono hA hB fun x y => hp (x, y) (mem_univ _)
    _ = G p.1 p.2 := pairExpect_const hA1 hB1 _

theorem pairExpect_row_sq_le {πA : α → ℝ} {πB : β → ℝ} (hA : ∀ a, 0 ≤ πA a)
    (hA1 : ∑ a, πA a = 1) (hB : ∀ b, 0 ≤ πB b) (hB1 : ∑ b, πB b = 1) (hm : 0 < m)
    (w : α → β → ℝ) (hw0 : ∀ a b, 0 ≤ w a b) (hw1 : ∀ a b, w a b ≤ 1) {D : ℝ}
    (hrow : ∀ a, 0 < πA a → ∑ b, πB b * w a b ≤ D / m) (i : Fin m) :
    ∑ x : Fin m → α, ∑ y : Fin m → β, piWeight πA x * piWeight πB y *
      (∑ j, w (x i) (y j)) ^ 2 ≤ D + D ^ 2 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set g : α → ℝ := fun a => m * (∑ b, πB b * w a b) + (m : ℝ) ^ 2 * (∑ b, πB b * w a b) ^ 2
    with hg
  calc ∑ x : Fin m → α, ∑ y : Fin m → β, piWeight πA x * piWeight πB y *
        (∑ j, w (x i) (y j)) ^ 2
      = ∑ x : Fin m → α, piWeight πA x *
          ∑ y : Fin m → β, piWeight πB y * (∑ j, w (x i) (y j)) ^ 2 := by
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun y _ => by ring
    _ ≤ ∑ x : Fin m → α, piWeight πA x * g (x i) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
          (sum_piWeight_mul_sq_le hB hB1 _ (hw0 _) (hw1 _)) (piWeight_nonneg hA x)
    _ = ∑ a, πA a * g a := sum_piWeight_mul_apply hA1 i g
    _ ≤ ∑ a, πA a * (D + D ^ 2) := by
        refine sum_le_sum fun a _ => ?_
        rcases (hA a).eq_or_lt with h | h
        · rw [← h]
          simp
        · refine mul_le_mul_of_nonneg_left ?_ (hA a)
          have h1 := (le_div_iff₀ hm').1 (hrow a h)
          have h0 : 0 ≤ ∑ b, πB b * w a b := sum_nonneg fun b _ => mul_nonneg (hB b) (hw0 a b)
          have h2 : 0 ≤ (m : ℝ) * ∑ b, πB b * w a b := mul_nonneg hm'.le h0
          have h3 : (m : ℝ) * ∑ b, πB b * w a b ≤ D := by linarith
          have h4 : ((m : ℝ) * ∑ b, πB b * w a b) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ h2 h3 2
          simp only [hg]
          nlinarith
    _ = D + D ^ 2 := by rw [← sum_mul, hA1, one_mul]

theorem hasInducedMatchings_of_sampling (πA : α → ℝ) (πB : β → ℝ) (hA : ∀ a, 0 ≤ πA a)
    (hA1 : ∑ a, πA a = 1) (hB : ∀ b, 0 ≤ πB b) (hB1 : ∑ b, πB b = 1) (Φ : α → κ → Prop)
    (Ψ : β → κ → Prop) {β₀ C K : ℝ} (hβ : 0 < β₀) (hK : 1 ≤ K) (q : κ → α → β → ℝ)
    (hq : ∀ k a b, 0 ≤ q k a b) (h1 : ∀ k, β₀ ≤ ∑ a, ∑ b, q k a b)
    (h2a : ∀ k a, ∑ b, q k a b ≤ exp C * πA a) (h2b : ∀ k b, ∑ a, q k a b ≤ exp C * πB b)
    (h3 : ∀ k a b, q k a b ≤ K * (πA a * πB b))
    (h4 : ∀ k a b, 0 < q k a b → ∀ k', Φ a k' ∧ Ψ b k' ↔ k' = k) :
    HasInducedMatchings (Fin ⌈K⌉₊) (Fin ⌈K⌉₊)
      (β₀ ^ 2 / (16 * (exp C + exp (2 * C))) / 2 * Fintype.card κ)
      (β₀ ^ 2 / (16 * (exp C + exp (2 * C))) / 2 * ⌈K⌉₊) := by
  set m := ⌈K⌉₊ with hmdef
  have hKm : K ≤ m := Nat.le_ceil K
  have hm0 : (0 : ℝ) < m := by linarith
  have hmpos : 0 < m := by exact_mod_cast hm0
  have hE2 : exp (2 * C) = exp C ^ 2 := by rw [two_mul, exp_add, sq]
  set E := exp C + exp (2 * C) with hEdef
  have hE : 0 < E := by positivity
  set R₀ := 4 * E / β₀ with hR₀def
  have hR₀ : 0 < R₀ := by positivity
  set c₃ := β₀ ^ 2 / (16 * E) with hc₃def
  have hc₃ : c₃ = β₀ / (4 * R₀) := by
    rw [hc₃def, hR₀def]
    have := hβ.ne'
    have := hE.ne'
    field_simp
    ring
  have hc₃pos : 0 < c₃ := by positivity
  have hq0 : ∀ k a b, πA a * πB b = 0 → q k a b = 0 := fun k a b h =>
    le_antisymm (by have := h3 k a b; rwa [h, mul_zero] at this) (hq k a b)
  set w : κ → α → β → ℝ := fun k a b =>
    if πA a * πB b = 0 then 0 else q k a b / (m * (πA a * πB b)) with hwdef
  have hw0 : ∀ k a b, 0 ≤ w k a b := by
    intro k a b
    simp only [hwdef]
    split_ifs with h
    · exact le_rfl
    · exact div_nonneg (hq k a b) (mul_nonneg hm0.le (mul_nonneg (hA a) (hB b)))
  have hw1 : ∀ k a b, w k a b ≤ 1 := by
    intro k a b
    simp only [hwdef]
    split_ifs with h
    · exact zero_le_one
    · have hp : 0 < πA a * πB b := lt_of_le_of_ne (mul_nonneg (hA a) (hB b)) (Ne.symm h)
      rw [div_le_one (mul_pos hm0 hp)]
      calc q k a b ≤ K * (πA a * πB b) := h3 k a b
        _ ≤ m * (πA a * πB b) := mul_le_mul_of_nonneg_right hKm hp.le
  have hwq : ∀ k a b, πA a * πB b * w k a b = q k a b / m := by
    intro k a b
    simp only [hwdef]
    split_ifs with h
    · rw [hq0 k a b h, mul_zero, zero_div]
    · rw [← mul_div_assoc, div_eq_div_iff (mul_ne_zero hm0.ne' h) hm0.ne']
      ring
  have hwpos : ∀ k a b, 0 < w k a b → 0 < q k a b := by
    intro k a b h
    rcases (hq k a b).eq_or_lt with h' | h'
    · exfalso
      simp only [hwdef] at h
      split_ifs at h with h''
      · exact lt_irrefl _ h
      · rw [← h', zero_div] at h
        exact lt_irrefl _ h
    · exact h'
  have hrowA : ∀ k a, 0 < πA a → ∑ b, πB b * w k a b ≤ exp C / m := by
    intro k a ha
    have e : πA a * ∑ b, πB b * w k a b = (∑ b, q k a b) / m := by
      rw [mul_sum, sum_div]
      refine sum_congr rfl fun b _ => ?_
      rw [← hwq]
      ring
    rw [le_div_iff₀ hm0]
    have h5 : πA a * ((∑ b, πB b * w k a b) * m) ≤ πA a * exp C := by
      calc πA a * ((∑ b, πB b * w k a b) * m) = (πA a * ∑ b, πB b * w k a b) * m := by ring
        _ = ∑ b, q k a b := by rw [e, div_mul_cancel₀ _ hm0.ne']
        _ ≤ exp C * πA a := h2a k a
        _ = πA a * exp C := mul_comm _ _
    exact le_of_mul_le_mul_left h5 ha
  have hcolB : ∀ k b, 0 < πB b → ∑ a, πA a * w k a b ≤ exp C / m := by
    intro k b hb
    have e : πB b * ∑ a, πA a * w k a b = (∑ a, q k a b) / m := by
      rw [mul_sum, sum_div]
      refine sum_congr rfl fun a _ => ?_
      rw [← hwq]
      ring
    rw [le_div_iff₀ hm0]
    have h5 : πB b * ((∑ a, πA a * w k a b) * m) ≤ πB b * exp C := by
      calc πB b * ((∑ a, πA a * w k a b) * m) = (πB b * ∑ a, πA a * w k a b) * m := by ring
        _ = ∑ a, q k a b := by rw [e, div_mul_cancel₀ _ hm0.ne']
        _ ≤ exp C * πB b := h2b k b
        _ = πB b * exp C := mul_comm _ _
    exact le_of_mul_le_mul_left h5 hb
  set row : κ → (Fin m → α) → (Fin m → β) → Fin m → ℝ :=
    fun k x y i => ∑ j, w k (x i) (y j) with hrow
  set cl : κ → (Fin m → α) → (Fin m → β) → Fin m → ℝ :=
    fun k x y j => ∑ i, w k (x i) (y j) with hcl
  set W' : κ → (Fin m → α) → (Fin m → β) → Fin m × Fin m → ℝ := fun k x y e =>
    if row k x y e.1 ≤ R₀ ∧ cl k x y e.2 ≤ R₀ then w k (x e.1) (y e.2) else 0 with hW'
  set F : κ → (Fin m → α) → (Fin m → β) → ℝ :=
    fun k x y => (∑ e, W' k x y e) / (2 * R₀) with hF
  have hW'0 : ∀ k x y e, 0 ≤ W' k x y e := by
    intro k x y e
    simp only [hW']
    split_ifs
    · exact hw0 _ _ _
    · exact le_rfl
  have hW'le : ∀ k x y e, W' k x y e ≤ w k (x e.1) (y e.2) := by
    intro k x y e
    simp only [hW']
    split_ifs
    · exact le_rfl
    · exact hw0 _ _ _
  have hW'row : ∀ k x y i, ∑ j, W' k x y (i, j) ≤ R₀ := by
    intro k x y i
    by_cases h : row k x y i ≤ R₀
    · exact (sum_le_sum fun j _ => hW'le k x y (i, j)).trans h
    · have : ∀ j, W' k x y (i, j) = 0 := fun j => by
        simp only [hW']
        rw [ite_eq_right (fun h' => h h'.1)]
      simp only [this, sum_const_zero]
      exact hR₀.le
  have hW'col : ∀ k x y j, ∑ i, W' k x y (i, j) ≤ R₀ := by
    intro k x y j
    by_cases h : cl k x y j ≤ R₀
    · exact (sum_le_sum fun i _ => hW'le k x y (i, j)).trans h
    · have : ∀ i, W' k x y (i, j) = 0 := fun i => by
        simp only [hW']
        rw [ite_eq_right (fun h' => h h'.2)]
      simp only [this, sum_const_zero]
      exact hR₀.le
  have hW'pos : ∀ k x y e, 0 < W' k x y e → 0 < q k (x e.1) (y e.2) := by
    intro k x y e h
    exact hwpos _ _ _ (lt_of_lt_of_le h (hW'le k x y e))
  have hsumW' : ∀ k x y, ∑ e, W' k x y e ≤ m * R₀ := by
    intro k x y
    rw [Fintype.sum_prod_type]
    calc ∑ i, ∑ j, W' k x y (i, j) ≤ ∑ _i : Fin m, R₀ := sum_le_sum fun i _ => hW'row k x y i
      _ = m * R₀ := by simp
  have hFle : ∀ k x y, F k x y ≤ m := by
    intro k x y
    simp only [hF]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hsumW' k x y]
  have hFnn : ∀ k x y, 0 ≤ F k x y := fun k x y =>
    div_nonneg (sum_nonneg fun e _ => hW'0 k x y e) (by positivity)
  have hcut : ∀ r : ℝ, 0 ≤ r → (if R₀ < r then r else 0) ≤ r ^ 2 / R₀ := by
    intro r hr
    split_ifs with h
    · rw [le_div_iff₀ hR₀]
      nlinarith
    · positivity
  have hloss : ∀ k x y, ∑ i, ∑ j, w k (x i) (y j) - ∑ e, W' k x y e ≤
      (∑ i, row k x y i ^ 2 + ∑ j, cl k x y j ^ 2) / R₀ := by
    intro k x y
    have pt : ∀ i j, w k (x i) (y j) - W' k x y (i, j) ≤
        (if R₀ < row k x y i then w k (x i) (y j) else 0) +
          (if R₀ < cl k x y j then w k (x i) (y j) else 0) := by
      intro i j
      have hw := hw0 k (x i) (y j)
      by_cases h : row k x y i ≤ R₀ ∧ cl k x y j ≤ R₀
      · have e : W' k x y (i, j) = w k (x i) (y j) := by
          simp only [hW']
          rw [ite_eq_left h]
        rw [e, sub_self, ite_eq_right (not_lt.2 h.1), ite_eq_right (not_lt.2 h.2), add_zero]
      · have e : W' k x y (i, j) = 0 := by
          simp only [hW']
          rw [ite_eq_right h]
        rw [e, sub_zero]
        by_cases h1 : R₀ < row k x y i
        · rw [ite_eq_left h1]
          have : 0 ≤ if R₀ < cl k x y j then w k (x i) (y j) else 0 := by
            split_ifs <;> simp [hw]
          linarith
        · have h2 : R₀ < cl k x y j := by
            by_contra h2
            exact h ⟨not_lt.1 h1, not_lt.1 h2⟩
          rw [ite_eq_right h1, ite_eq_left h2, zero_add]
    have hrowsum : ∀ i, ∑ j, (if R₀ < row k x y i then w k (x i) (y j) else 0) =
        if R₀ < row k x y i then row k x y i else 0 := fun i => by
      by_cases h : R₀ < row k x y i
      · rw [ite_eq_left h]
        exact sum_congr rfl fun j _ => ite_eq_left h
      · rw [ite_eq_right h]
        exact (sum_congr rfl fun j _ => ite_eq_right h).trans sum_const_zero
    have hcolsum : ∀ j, ∑ i, (if R₀ < cl k x y j then w k (x i) (y j) else 0) =
        if R₀ < cl k x y j then cl k x y j else 0 := fun j => by
      by_cases h : R₀ < cl k x y j
      · rw [ite_eq_left h]
        exact sum_congr rfl fun i _ => ite_eq_left h
      · rw [ite_eq_right h]
        exact (sum_congr rfl fun i _ => ite_eq_right h).trans sum_const_zero
    have hrow0 : ∀ i, 0 ≤ row k x y i := fun i => sum_nonneg fun j _ => hw0 _ _ _
    have hcl0 : ∀ j, 0 ≤ cl k x y j := fun j => sum_nonneg fun i _ => hw0 _ _ _
    calc ∑ i, ∑ j, w k (x i) (y j) - ∑ e, W' k x y e
        = ∑ i, ∑ j, (w k (x i) (y j) - W' k x y (i, j)) := by
          rw [Fintype.sum_prod_type, ← sum_sub_distrib]
          exact sum_congr rfl fun i _ => by rw [← sum_sub_distrib]
      _ ≤ ∑ i, ∑ j, ((if R₀ < row k x y i then w k (x i) (y j) else 0) +
            (if R₀ < cl k x y j then w k (x i) (y j) else 0)) :=
          sum_le_sum fun i _ => sum_le_sum fun j _ => pt i j
      _ = ∑ i, (if R₀ < row k x y i then row k x y i else 0) +
            ∑ j, (if R₀ < cl k x y j then cl k x y j else 0) := by
          simp only [sum_add_distrib, hrowsum]
          rw [sum_comm (f := fun i j => if R₀ < cl k x y j then w k (x i) (y j) else 0)]
          simp only [hcolsum]
      _ ≤ ∑ i, row k x y i ^ 2 / R₀ + ∑ j, cl k x y j ^ 2 / R₀ :=
          add_le_add (sum_le_sum fun i _ => hcut _ (hrow0 i))
            (sum_le_sum fun j _ => hcut _ (hcl0 j))
      _ = (∑ i, row k x y i ^ 2 + ∑ j, cl k x y j ^ 2) / R₀ := by
          rw [add_div, sum_div, sum_div]
  have hEw : ∀ (k : κ) (i j : Fin m), pairExpect (m := m) πA πB (fun x y => w k (x i) (y j)) =
      (∑ a, ∑ b, q k a b) / m := by
    intro k i j
    calc pairExpect (m := m) πA πB (fun x y => w k (x i) (y j))
        = ∑ x : Fin m → α, piWeight πA x *
            ∑ y : Fin m → β, piWeight πB y * w k (x i) (y j) := by
          refine sum_congr rfl fun x _ => ?_
          rw [mul_sum]
          exact sum_congr rfl fun y _ => by ring
      _ = ∑ x : Fin m → α, piWeight πA x * ∑ b, πB b * w k (x i) b :=
          sum_congr rfl fun x _ => by rw [sum_piWeight_mul_apply hB1 j (w k (x i))]
      _ = ∑ a, πA a * ∑ b, πB b * w k a b :=
          sum_piWeight_mul_apply hA1 i (fun a => ∑ b, πB b * w k a b)
      _ = (∑ a, ∑ b, q k a b) / m := by
          rw [sum_div]
          refine sum_congr rfl fun a _ => ?_
          rw [mul_sum, sum_div]
          refine sum_congr rfl fun b _ => ?_
          rw [← hwq]
          ring
  have hErow : ∀ k i, pairExpect (m := m) πA πB (fun x y => row k x y i ^ 2) ≤ E := by
    intro k i
    have := pairExpect_row_sq_le hA hA1 hB hB1 hmpos (w k) (hw0 k) (hw1 k) (hrowA k) i
    rw [← hE2] at this
    exact this
  have hEcol : ∀ k j, pairExpect (m := m) πA πB (fun x y => cl k x y j ^ 2) ≤ E := by
    intro k j
    have := pairExpect_row_sq_le hB hB1 hA hA1 hmpos (fun b a => w k a b) (fun b a => hw0 k a b)
      (fun b a => hw1 k a b) (hcolB k) j
    rw [← hE2] at this
    calc pairExpect (m := m) πA πB (fun x y => cl k x y j ^ 2)
        = ∑ y : Fin m → β, ∑ x : Fin m → α, piWeight πB y * piWeight πA x *
            (∑ i, w k (x i) (y j)) ^ 2 := by
          rw [pairExpect, sum_comm]
          exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by ring
      _ ≤ E := this
  have hEW' : ∀ k, m * β₀ / 2 ≤ pairExpect (m := m) πA πB (fun x y => ∑ e, W' k x y e) := by
    intro k
    have hlow := pairExpect_mono (m := m) hA hB (G := fun x y =>
      ∑ i, ∑ j, w k (x i) (y j) - (∑ i, row k x y i ^ 2 + ∑ j, cl k x y j ^ 2) * (1 / R₀))
      (G' := fun x y => ∑ e, W' k x y e)
      (fun x y => by rw [mul_one_div]; linarith [hloss k x y])
    have e1 : pairExpect (m := m) πA πB (fun x y => ∑ i, ∑ j, w k (x i) (y j)) =
        m * ∑ a, ∑ b, q k a b := by
      refine (pairExpect_sum univ πA πB (fun i x y => ∑ j, w k (x i) (y j))).trans ?_
      have : ∀ i : Fin m, pairExpect (m := m) πA πB (fun x y => ∑ j, w k (x i) (y j)) =
          ∑ a, ∑ b, q k a b := by
        intro i
        refine (pairExpect_sum univ πA πB (fun j x y => w k (x i) (y j))).trans ?_
        simp only [hEw, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
      simp only [this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have e2 : pairExpect (m := m) πA πB (fun x y =>
        (∑ i, row k x y i ^ 2 + ∑ j, cl k x y j ^ 2) * (1 / R₀)) =
        (∑ i, pairExpect (m := m) πA πB (fun x y => row k x y i ^ 2) +
          ∑ j, pairExpect (m := m) πA πB (fun x y => cl k x y j ^ 2)) * (1 / R₀) := by
      rw [pairExpect_mul_const, pairExpect_add]
      congr 2
      · exact pairExpect_sum univ πA πB (fun i x y => row k x y i ^ 2)
      · exact pairExpect_sum univ πA πB (fun j x y => cl k x y j ^ 2)
    rw [pairExpect_sub, e1, e2] at hlow
    have hrs : ∑ i : Fin m, pairExpect (m := m) πA πB (fun x y => row k x y i ^ 2) ≤ m * E :=
      (sum_le_sum fun i _ => hErow k i).trans (by simp)
    have hcs : ∑ j : Fin m, pairExpect (m := m) πA πB (fun x y => cl k x y j ^ 2) ≤ m * E :=
      (sum_le_sum fun j _ => hEcol k j).trans (by simp)
    have hR : m * β₀ / 2 * R₀ = 2 * m * E := by
      rw [hR₀def]
      field_simp
      ring
    have hdiv : (∑ i : Fin m, pairExpect (m := m) πA πB (fun x y => row k x y i ^ 2) +
        ∑ j : Fin m, pairExpect (m := m) πA πB (fun x y => cl k x y j ^ 2)) * (1 / R₀) ≤
        m * β₀ / 2 := by
      rw [mul_one_div, div_le_iff₀ hR₀, hR]
      linarith
    have hmain : (m : ℝ) * β₀ ≤ m * ∑ a, ∑ b, q k a b :=
      mul_le_mul_of_nonneg_left (h1 k) hm0.le
    linarith
  have hEF : ∀ k, c₃ * m ≤ pairExpect πA πB (F k) := by
    intro k
    have := hEW' k
    have e : pairExpect πA πB (F k) =
        pairExpect (m := m) πA πB (fun x y => ∑ e, W' k x y e) * (1 / (2 * R₀)) := by
      rw [← pairExpect_mul_const]
      simp only [hF, mul_one_div]
    rw [e, hc₃]
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    have : β₀ / (4 * R₀) * m * (2 * R₀) = m * β₀ / 2 := by
      field_simp
      ring
    linarith
  set G : (Fin m → α) → (Fin m → β) → Finset κ :=
    fun x y => univ.filter fun k => c₃ * m / 2 ≤ F k x y with hGdef
  have hGpt : ∀ x y, ∑ k, F k x y ≤ m * (G x y).card + c₃ * m / 2 * Fintype.card κ := by
    intro x y
    calc ∑ k, F k x y ≤ ∑ k, ((if c₃ * m / 2 ≤ F k x y then (m : ℝ) else 0) + c₃ * m / 2) :=
          sum_le_sum fun k _ => by
            split_ifs with h
            · linarith [hFle k x y, mul_pos hc₃pos hm0]
            · linarith
      _ = m * (G x y).card + c₃ * m / 2 * Fintype.card κ := by
          rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, card_univ, nsmul_eq_mul,
            nsmul_eq_mul]
          simp only [hGdef]
          ring
  have hEG : c₃ / 2 * Fintype.card κ ≤
      pairExpect (m := m) πA πB (fun x y => ((G x y).card : ℝ)) := by
    have hs := pairExpect_mono hA hB (m := m) (G := fun x y => ∑ k, F k x y)
      (G' := fun x y => m * (G x y).card + c₃ * m / 2 * Fintype.card κ) hGpt
    rw [pairExpect_sum, pairExpect_add, pairExpect_const hA1 hB1] at hs
    have hlow : (Fintype.card κ : ℝ) * (c₃ * m) ≤ ∑ k, pairExpect πA πB (F k) := by
      calc (Fintype.card κ : ℝ) * (c₃ * m) = ∑ _k : κ, c₃ * m := by simp
        _ ≤ ∑ k, pairExpect πA πB (F k) := sum_le_sum fun k _ => hEF k
    have e : pairExpect (m := m) πA πB (fun x y => (m : ℝ) * (G x y).card) =
        pairExpect (m := m) πA πB (fun x y => ((G x y).card : ℝ)) * m := by
      rw [← pairExpect_mul_const]
      congr 1
      funext x y
      ring
    rw [e] at hs
    have : c₃ / 2 * Fintype.card κ * m ≤
        pairExpect (m := m) πA πB (fun x y => ((G x y).card : ℝ)) * m := by
      nlinarith
    exact le_of_mul_le_mul_right this hm0
  obtain ⟨x, y, hxy⟩ := exists_le_pairExpect hA hA1 hB hB1 (fun x y => ((G x y).card : ℝ))
  choose M hM using fun k => exists_matching_of_sum_le (W' k x y) (hW'0 k x y)
    (hW'row k x y) (hW'col k x y)
  have hsep : ∀ k, ∀ e ∈ M k, ∀ k', Φ (x e.1) k' ∧ Ψ (y e.2) k' ↔ k' = k := fun k e he k' =>
    h4 k _ _ (hW'pos k x y e ((hM k).2.1 e he)) k'
  have hcard : ∀ k ∈ G x y, c₃ * m / 2 ≤ ((M k).card : ℝ) := by
    intro k hk
    simp only [hGdef, mem_filter, mem_univ, true_and] at hk
    refine hk.trans ?_
    simp only [hF]
    rw [div_le_iff₀ (by positivity)]
    linarith [(hM k).2.2]
  have H := hasInducedMatchings_of_separated M (fun k => (hM k).1) (fun i k => Φ (x i) k)
    (fun j k => Ψ (y j) k) hsep (G x y) (by positivity) hcard
  exact H.mono (hEG.trans hxy) (le_of_eq (by ring))

end

end B0154
