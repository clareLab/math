module

public import B0099.Rank.Inequalities

@[expose] public section

namespace B0099

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι]

def VanishesBelow (w : ι → ℤ) (d : ℤ) (M : Matrix ι ι F) : Prop :=
  ∀ i j, w i < w j + d → M i j = 0

def IsHomogeneous (w : ι → ℤ) (d : ℤ) (M : Matrix ι ι F) : Prop :=
  ∀ i j, M i j ≠ 0 → w i = w j + d

def homogeneousComponent (w : ι → ℤ) (d : ℤ) (M : Matrix ι ι F) : Matrix ι ι F :=
  Matrix.of fun i j => if w i = w j + d then M i j else 0

variable {w : ι → ℤ}

omit [Fintype ι] in
theorem homogeneousComponent_apply (d : ℤ) (M : Matrix ι ι F) (i j : ι) :
    homogeneousComponent w d M i j = if w i = w j + d then M i j else 0 := rfl

theorem VanishesBelow.mul {d₁ d₂ : ℤ} {X Y : Matrix ι ι F} (hX : VanishesBelow w d₁ X)
    (hY : VanishesBelow w d₂ Y) : VanishesBelow w (d₁ + d₂) (X * Y) := by
  intro i j h
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases h1 : w i < w k + d₁
  · rw [hX i k h1, zero_mul]
  · rw [hY k j (by omega), mul_zero]

omit [Fintype ι] in
theorem VanishesBelow.sub {d : ℤ} {X Y : Matrix ι ι F} (hX : VanishesBelow w d X)
    (hY : VanishesBelow w d Y) : VanishesBelow w d (X - Y) := by
  intro i j h
  rw [Matrix.sub_apply, hX i j h, hY i j h, sub_zero]

theorem homogeneousComponent_mul {d₁ d₂ : ℤ} {X Y : Matrix ι ι F} (hX : VanishesBelow w d₁ X)
    (hY : VanishesBelow w d₂ Y) :
    homogeneousComponent w (d₁ + d₂) (X * Y) =
      homogeneousComponent w d₁ X * homogeneousComponent w d₂ Y := by
  ext i j
  simp only [homogeneousComponent_apply, Matrix.mul_apply]
  by_cases h : w i = w j + (d₁ + d₂)
  · rw [ite_eq_left h]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h1 : w i = w k + d₁
    · rw [ite_eq_left h1, ite_eq_left (by omega)]
    · rw [ite_eq_right h1, zero_mul]
      rcases lt_or_gt_of_ne h1 with h2 | h2
      · rw [hX i k h2, zero_mul]
      · rw [hY k j (by omega), mul_zero]
  · rw [ite_eq_right h]
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h1 : w i = w k + d₁
    · rw [ite_eq_right (show ¬w k = w j + d₂ by omega), mul_zero]
    · rw [ite_eq_right h1, zero_mul]

theorem homogeneousComponent_mul_comm {d₁ d₂ : ℤ} {X Y : Matrix ι ι F}
    (hX : VanishesBelow w d₁ X) (hY : VanishesBelow w d₂ Y) (hc : X * Y = Y * X) :
    homogeneousComponent w d₁ X * homogeneousComponent w d₂ Y =
      homogeneousComponent w d₂ Y * homogeneousComponent w d₁ X := by
  rw [← homogeneousComponent_mul hX hY, ← homogeneousComponent_mul hY hX, hc, add_comm]

omit [Fintype ι] in
theorem homogeneousComponent_sub (d : ℤ) (X Y : Matrix ι ι F) :
    homogeneousComponent w d (X - Y) = homogeneousComponent w d X - homogeneousComponent w d Y := by
  ext i j
  simp only [homogeneousComponent_apply, Matrix.sub_apply]
  split_ifs <;> simp

omit [Fintype ι] in
theorem IsHomogeneous.vanishesBelow {d : ℤ} {M : Matrix ι ι F} (h : IsHomogeneous w d M) :
    VanishesBelow w d M := by
  intro i j hij
  by_contra hne
  have := h i j hne
  omega

omit [Fintype ι] in
theorem IsHomogeneous.homogeneousComponent_eq {d : ℤ} {M : Matrix ι ι F}
    (h : IsHomogeneous w d M) : homogeneousComponent w d M = M := by
  ext i j
  rw [homogeneousComponent_apply]
  split_ifs with hij
  · rfl
  · by_contra hne
    exact hij (h i j (Ne.symm hne))

theorem IsHomogeneous.mul {d₁ d₂ : ℤ} {X Y : Matrix ι ι F} (hX : IsHomogeneous w d₁ X)
    (hY : IsHomogeneous w d₂ Y) : IsHomogeneous w (d₁ + d₂) (X * Y) := by
  intro i j h
  rw [Matrix.mul_apply] at h
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 := hX i k (left_ne_zero_of_mul hk)
  have h2 := hY k j (right_ne_zero_of_mul hk)
  omega

omit [Fintype ι] in
theorem IsHomogeneous.sub {d : ℤ} {X Y : Matrix ι ι F} (hX : IsHomogeneous w d X)
    (hY : IsHomogeneous w d Y) : IsHomogeneous w d (X - Y) := by
  intro i j h
  rw [Matrix.sub_apply] at h
  by_cases hx : X i j = 0
  · rw [hx, zero_sub, neg_ne_zero] at h
    exact hY i j h
  · exact hX i j hx

variable [DecidableEq ι]

variable (F) in
def weightProjection (w : ι → ℤ) (a : ℤ) : Matrix ι ι F :=
  coordinateProjection F fun i => decide (w i = a)

theorem rank_homogeneousComponent_le_of_support (d : ℤ) :
    ∀ (N : ℕ) (c : ℤ) (M : Matrix ι ι F), VanishesBelow w d M →
      (∀ i j, M i j ≠ 0 → c ≤ w j ∧ w j < c + N) →
        (homogeneousComponent w d M).rank ≤ M.rank := by
  intro N
  induction N with
  | zero =>
    intro c M _ hM
    have h0 : homogeneousComponent w d M = 0 := by
      ext i j
      rw [homogeneousComponent_apply, Matrix.zero_apply]
      split_ifs
      · by_contra h
        have := hM i j h
        omega
      · rfl
    rw [h0, Matrix.rank_zero]
    exact Nat.zero_le _
  | succ N ih =>
    intro c M hv hM
    obtain ⟨a, ha⟩ : ∃ a : ι → Bool, ∀ i, a i = decide (w i = c + d) := ⟨_, fun _ => rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : ι → Bool, ∀ j, b j = decide (w j = c) := ⟨_, fun _ => rfl⟩
    have h1 : ∀ i j, a i = true → b j = false → M i j = 0 := by
      intro i j hi hj
      simp only [ha, decide_eq_true_eq] at hi
      simp only [hb, decide_eq_false_iff_not] at hj
      by_contra h
      have := hM i j h
      exact h (hv i j (by omega))
    have r1 := rank_projection_add_rank_projection_le a b M h1
    have hv' : VanishesBelow w d
        (coordinateProjection F (fun i => !a i) * M * coordinateProjection F fun j => !b j) := by
      intro i j hij
      rw [coordinateProjection_mul_mul_apply, hv i j hij, ite_self]
    have hM' : ∀ i j,
        (coordinateProjection F (fun i => !a i) * M *
          coordinateProjection F fun j => !b j) i j ≠ 0 →
          c + 1 ≤ w j ∧ w j < c + 1 + (N : ℕ) := by
      intro i j h
      rw [coordinateProjection_mul_mul_apply] at h
      split_ifs at h with hc
      · have := hM i j h
        have hc2 : ¬w j = c := by simpa [hb] using hc.2
        push_cast at this
        omega
      · exact absurd rfl h
    have r2 := ih (c + 1) _ hv' hM'
    have e2 : homogeneousComponent w d
        (coordinateProjection F (fun i => !a i) * M * coordinateProjection F fun j => !b j) =
          coordinateProjection F (fun i => !a i) * homogeneousComponent w d M *
            coordinateProjection F fun j => !b j := by
      ext i j
      rw [homogeneousComponent_apply, coordinateProjection_mul_mul_apply,
        coordinateProjection_mul_mul_apply, homogeneousComponent_apply]
      split_ifs <;> rfl
    have h3a : ∀ i j, a i = true → b j = false → homogeneousComponent w d M i j = 0 := by
      intro i j hi hj
      rw [homogeneousComponent_apply, h1 i j hi hj, ite_self]
    have h3b : ∀ i j, a i = false → b j = true → homogeneousComponent w d M i j = 0 := by
      intro i j hi hj
      simp only [ha, decide_eq_false_iff_not] at hi
      simp only [hb, decide_eq_true_eq] at hj
      rw [homogeneousComponent_apply, ite_eq_right (by omega)]
    have r3 := rank_le_rank_projection_add_rank_projection a b _ h3a h3b
    have e3 : coordinateProjection F a * homogeneousComponent w d M * coordinateProjection F b =
        coordinateProjection F a * M * coordinateProjection F b := by
      ext i j
      rw [coordinateProjection_mul_mul_apply, coordinateProjection_mul_mul_apply,
        homogeneousComponent_apply]
      split_ifs with hc hc'
      · rfl
      · simp only [ha, hb, decide_eq_true_eq] at hc
        omega
      · rfl
    rw [e2] at r2
    rw [e3] at r3
    omega

theorem rank_homogeneousComponent_le {d : ℤ} {M : Matrix ι ι F} (h : VanishesBelow w d M) :
    (homogeneousComponent w d M).rank ≤ M.rank := by
  set S : ℤ := ∑ j, |w j|
  have hS : ∀ j, |w j| ≤ S := fun j =>
    Finset.single_le_sum (f := fun j => |w j|) (fun j _ => abs_nonneg (w j)) (Finset.mem_univ j)
  refine rank_homogeneousComponent_le_of_support d (2 * S + 1).toNat (-S) M h fun i j _ => ?_
  have h1 := abs_le.mp (hS j)
  rw [Int.toNat_of_nonneg (by omega)]
  omega

theorem IsHomogeneous.pow {d : ℤ} {X : Matrix ι ι F} (hX : IsHomogeneous w d X) (n : ℕ) :
    IsHomogeneous w (d * n) (X ^ n) := by
  induction n with
  | zero =>
    intro i j h
    rw [pow_zero, Matrix.one_apply] at h
    split_ifs at h with hij
    · rw [hij]
      simp
    · exact absurd rfl h
  | succ n ih =>
    rw [pow_succ]
    have := ih.mul hX
    rwa [show d * (n : ℕ) + d = d * ((n + 1 : ℕ) : ℤ) by push_cast; ring] at this

theorem weightProjection_mul_apply (a : ℤ) (M : Matrix ι ι F) (i j : ι) :
    (weightProjection F w a * M) i j = if w i = a then M i j else 0 := by
  rw [weightProjection, coordinateProjection_mul_apply]
  simp

theorem mul_weightProjection_apply (a : ℤ) (M : Matrix ι ι F) (i j : ι) :
    (M * weightProjection F w a) i j = if w j = a then M i j else 0 := by
  rw [weightProjection, mul_coordinateProjection_apply]
  simp

theorem IsHomogeneous.weightProjection_mul_eq {d : ℤ} {M : Matrix ι ι F}
    (h : IsHomogeneous w d M) {a b : ℤ} (hab : a = b + d) :
    weightProjection F w a * M = M * weightProjection F w b := by
  ext i j
  rw [weightProjection_mul_apply, mul_weightProjection_apply]
  by_cases hM : M i j = 0
  · simp [hM]
  · have := h i j hM
    split_ifs <;> first | rfl | omega

theorem IsHomogeneous.weightProjection_mul_mul_eq_zero {d : ℤ} {M : Matrix ι ι F}
    (h : IsHomogeneous w d M) {a b : ℤ} (hab : a ≠ b + d) :
    weightProjection F w a * M * weightProjection F w b = 0 := by
  ext i j
  rw [mul_weightProjection_apply, weightProjection_mul_apply, Matrix.zero_apply]
  by_cases hM : M i j = 0
  · simp [hM]
  · have := h i j hM
    split_ifs <;> first | rfl | omega

theorem IsHomogeneous.weightProjection_mul_mul_eq {d : ℤ} {M : Matrix ι ι F}
    (h : IsHomogeneous w d M) {a b : ℤ} (hab : a = b + d) :
    weightProjection F w a * M * weightProjection F w b = M * weightProjection F w b := by
  rw [h.weightProjection_mul_eq hab, mul_assoc]
  congr 1
  rw [weightProjection, coordinateProjection_mul_coordinateProjection]
  simp

theorem weightProjection_mul_weightProjection_of_ne {a b : ℤ} (hab : a ≠ b) :
    (weightProjection F w a : Matrix ι ι F) * weightProjection F w b = 0 := by
  ext i j
  rw [weightProjection_mul_apply, Matrix.zero_apply, weightProjection, coordinateProjection,
    Matrix.diagonal_apply]
  split_ifs with h1 h2 h3 <;> first | rfl | simp_all

end B0099
