module

public import B0016.Info.Entropy

@[expose] public section

namespace B0016

open B0016.Statements Real

variable {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Fintype β]

def coordDistr (r : (ι → α) → ℝ) (j : ι) : α → ℝ :=
  fun a => ∑ x ∈ Finset.univ.filter (fun x : ι → α => x j = a), r x

def coordJoint (p : (ι → α) × β → ℝ) (j : ι) : α × β → ℝ :=
  fun c => ∑ x ∈ Finset.univ.filter (fun x : ι → α => x j = c.1), p (x, c.2)

noncomputable def chanDistr (W : (ι → Bool) → β → ℝ) : (ι → Bool) × β → ℝ :=
  fun c => uniform (ι → Bool) c.1 * W c.1 c.2

theorem IsDistr.coordDistr {r : (ι → α) → ℝ} (h : IsDistr r) (j : ι) :
    IsDistr (coordDistr r j) := by
  refine ⟨fun a => Finset.sum_nonneg fun x _ => h.1 x, ?_⟩
  rw [← h.2]
  exact Finset.sum_fiberwise Finset.univ (fun x : ι → α => x j) r

theorem le_coordDistr {r : (ι → α) → ℝ} (h : ∀ x, 0 ≤ r x) (x : ι → α) (j : ι) :
    r x ≤ coordDistr r j (x j) :=
  Finset.single_le_sum (f := r) (fun y _ => h y) (by simp)

theorem sum_mul_log_coordDistr (r : (ι → α) → ℝ) (j : ι) :
    ∑ x, r x * log (coordDistr r j (x j)) = -∑ a, negMulLog (coordDistr r j a) := by
  calc ∑ x, r x * log (coordDistr r j (x j))
      = ∑ a, ∑ x ∈ Finset.univ.filter (fun x : ι → α => x j = a),
          r x * log (coordDistr r j (x j)) :=
        (Finset.sum_fiberwise Finset.univ (fun x : ι → α => x j) _).symm
    _ = ∑ a, coordDistr r j a * log (coordDistr r j a) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        show _ = (∑ x ∈ Finset.univ.filter (fun x : ι → α => x j = a), r x) *
          log (coordDistr r j a)
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
    _ = -∑ a, negMulLog (coordDistr r j a) := by
        rw [← Finset.sum_neg_distrib]
        simp only [Real.negMulLog_def, neg_mul, neg_neg]

theorem entropy_le_sum_coordDistr {r : (ι → α) → ℝ} (h : IsDistr r) :
    entropy r ≤ ∑ j, entropy (coordDistr r j) := by
  have hc : ∀ j, IsDistr (coordDistr r j) := fun j => h.coordDistr j
  have hpos : ∀ x, r x ≠ 0 → ∀ j, coordDistr r j (x j) ≠ 0 := fun x hx j =>
    (lt_of_lt_of_le (lt_of_le_of_ne (h.1 x) (Ne.symm hx)) (le_coordDistr h.1 x j)).ne'
  have key := sum_negMulLog_le_cross (q := fun x => ∏ j, coordDistr r j (x j)) h.1
    (fun x => Finset.prod_nonneg fun j _ => (hc j).1 (x j))
    (fun x hx => Finset.prod_ne_zero_iff.mpr fun j _ => hpos x hx j)
  have hsum : ∑ x : ι → α, ∏ j, coordDistr r j (x j) = 1 := by
    rw [← Fintype.prod_sum (fun j a => coordDistr r j a)]
    simp [(hc _).2]
  have hlog : ∀ x, r x * log (∏ j, coordDistr r j (x j)) =
      ∑ j, r x * log (coordDistr r j (x j)) := by
    intro x
    rcases (h.1 x).eq_or_lt with hx | hx
    · rw [← hx]
      simp
    · rw [Real.log_prod fun j _ => hpos x hx.ne' j, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun x _ => hlog x, Finset.sum_comm] at key
  simp only [sum_mul_log_coordDistr] at key
  rw [hsum, h.2, Finset.sum_neg_distrib, neg_neg] at key
  rw [entropy_eq_sum_div]
  simp only [entropy_eq_sum_div]
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right (by linarith) log_two_pos'.le

omit [Fintype β] in
theorem marg₂_coordJoint (p : (ι → α) × β → ℝ) (j : ι) : marg₂ (coordJoint p j) = marg₂ p := by
  funext b
  exact Finset.sum_fiberwise Finset.univ (fun x : ι → α => x j) (fun x => p (x, b))

theorem IsDistr.coordJoint {p : (ι → α) × β → ℝ} (h : IsDistr p) (j : ι) :
    IsDistr (coordJoint p j) := by
  refine ⟨fun c => Finset.sum_nonneg fun x _ => h.1 _, ?_⟩
  have e := h.marg₂.2
  rw [← marg₂_coordJoint p j] at e
  rw [← e, Fintype.sum_prod_type_right]
  rfl

theorem condEnt_le_sum_coordJoint {p : (ι → α) × β → ℝ} (h : ∀ x, 0 ≤ p x) :
    condEnt p ≤ ∑ j, condEnt (coordJoint p j) := by
  have h' : ∀ j, ∀ c, 0 ≤ coordJoint p j c := fun j c => Finset.sum_nonneg fun x _ => h _
  rw [condEnt_eq_sum h, Finset.sum_congr rfl fun j _ => condEnt_eq_sum (h' j)]
  simp only [marg₂_coordJoint]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [← Finset.mul_sum]
  rcases (Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) => h (a, b)).eq_or_lt with hm | hm
  · rw [show marg₂ p b = 0 from hm.symm]
    simp
  · refine mul_le_mul_of_nonneg_left ?_ hm.le
    have hr : IsDistr fun x => p (x, b) / marg₂ p b := by
      refine ⟨fun x => div_nonneg (h _) hm.le, ?_⟩
      rw [← Finset.sum_div]
      exact div_self hm.ne'
    have e : ∀ j, coordDistr (fun x => p (x, b) / marg₂ p b) j =
        fun a => coordJoint p j (a, b) / marg₂ p b := by
      intro j
      funext a
      simp only [B0016.coordDistr, B0016.coordJoint]
      rw [Finset.sum_div]
    calc entropy (fun x => p (x, b) / marg₂ p b)
        ≤ ∑ j, entropy (coordDistr (fun x => p (x, b) / marg₂ p b) j) :=
          entropy_le_sum_coordDistr hr
      _ = _ := by simp only [e]

theorem IsDistr.chanDistr {W : (ι → Bool) → β → ℝ} (hW : ∀ x, IsDistr (W x)) :
    IsDistr (chanDistr W) := by
  refine ⟨fun c => mul_nonneg (isDistr_uniform.1 _) ((hW _).1 _), ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [B0016.chanDistr, ← Finset.mul_sum, (hW _).2, mul_one]
  exact isDistr_uniform.2

theorem marg₁_chanDistr {W : (ι → Bool) → β → ℝ} (hW : ∀ x, IsDistr (W x)) :
    marg₁ (chanDistr W) = uniform (ι → Bool) := by
  funext x
  simp only [marg₁, B0016.chanDistr, ← Finset.mul_sum, (hW x).2, mul_one]

theorem entropy_uniform_pi : entropy (uniform (ι → Bool)) = Fintype.card ι := by
  rw [entropy_uniform]
  simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ]
  push_cast
  rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]

theorem logb_card_bool : Real.logb 2 (Fintype.card Bool) = 1 := by
  rw [Fintype.card_bool, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two]

theorem mi_le_one {p : Bool × β → ℝ} (h : IsDistr p) : mi p ≤ 1 :=
  (mi_le_entropy₁ h.1).trans ((entropy_le_logb_card h.marg₁).trans logb_card_bool.le)

theorem sum_mi_le_mi_of_indep {W : (ι → Bool) → β → ℝ} (hW : ∀ x, IsDistr (W x)) :
    ∑ j, mi (coordJoint (chanDistr W) j) ≤ mi (chanDistr W) := by
  have hJ := IsDistr.chanDistr hW
  have h1 : ∀ j, mi (coordJoint (chanDistr W) j) ≤ 1 - condEnt (coordJoint (chanDistr W) j) := by
    intro j
    rw [mi_eq_sub_condEnt]
    have := entropy_le_logb_card (hJ.coordJoint j).marg₁
    rw [logb_card_bool] at this
    linarith
  have h2 := condEnt_le_sum_coordJoint hJ.1
  rw [mi_eq_sub_condEnt (chanDistr W), marg₁_chanDistr hW, entropy_uniform_pi]
  calc ∑ j, mi (coordJoint (chanDistr W) j)
      ≤ ∑ j, (1 - condEnt (coordJoint (chanDistr W) j)) := Finset.sum_le_sum fun j _ => h1 j
    _ = Fintype.card ι - ∑ j, condEnt (coordJoint (chanDistr W) j) := by
        rw [Finset.sum_sub_distrib]
        simp
    _ ≤ _ := by linarith

theorem sum_mi_le_entropy {W : (ι → Bool) → β → ℝ} (hW : ∀ x, IsDistr (W x)) :
    ∑ j, mi (coordJoint (chanDistr W) j) ≤ entropy (marg₂ (chanDistr W)) :=
  (sum_mi_le_mi_of_indep hW).trans (mi_le_entropy₂ (IsDistr.chanDistr hW).1)

theorem marg₁_coordJoint_chanDistr {W : (ι → Bool) → β → ℝ} (hW : ∀ x, IsDistr (W x)) (j : ι)
    (b : Bool) : marg₁ (coordJoint (chanDistr W) j) b = 1 / 2 := by
  have hS : ∀ b, marg₁ (coordJoint (chanDistr W) j) b =
      ∑ x ∈ Finset.univ.filter (fun x : ι → Bool => x j = b), uniform (ι → Bool) x := by
    intro b
    simp only [marg₁, B0016.coordJoint, B0016.chanDistr]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum, (hW x).2, mul_one]
  have hflip : ∑ x ∈ Finset.univ.filter (fun x : ι → Bool => x j = false),
      uniform (ι → Bool) x =
      ∑ x ∈ Finset.univ.filter (fun x : ι → Bool => x j = true), uniform (ι → Bool) x :=
    Finset.sum_nbij' (fun x => Function.update x j (!x j)) (fun x => Function.update x j (!x j))
      (by simp) (by simp) (by simp) (by simp) (fun _ _ => rfl)
  have htot := Finset.sum_fiberwise Finset.univ (fun x : ι → Bool => x j) (uniform (ι → Bool))
  rw [Fintype.sum_bool, isDistr_uniform.2] at htot
  rw [hS]
  cases b <;> linarith

end B0016
