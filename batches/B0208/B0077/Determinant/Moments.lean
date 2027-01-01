module

public import B0077.Determinant.Quadrature
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

namespace B0077

open Finset

variable {Ω : Type*} [Fintype Ω]

noncomputable def expectation (w : Ω → ℝ) {m : ℕ} (F : (Fin m → Ω) → ℝ) : ℝ :=
  ∑ γ, (∏ a, w (γ a)) * F γ

theorem expectation_zero (w : Ω → ℝ) (F : (Fin 0 → Ω) → ℝ) (γ : Fin 0 → Ω) :
    expectation w F = F γ := by
  rw [expectation, Fintype.sum_unique, Fin.prod_univ_zero, one_mul]
  exact congrArg F (Subsingleton.elim _ _)

theorem expectation_succ (w : Ω → ℝ) {m : ℕ} (F : (Fin (m + 1) → Ω) → ℝ) :
    expectation w F = ∑ ω, w ω * expectation w (fun γ => F (Fin.cons ω γ)) := by
  rw [expectation, ← (Fin.consEquiv fun _ => Ω).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [expectation, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Fin.consEquiv_apply, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

theorem expectation_mono {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) {m : ℕ} {F G : (Fin m → Ω) → ℝ}
    (h : ∀ γ, F γ ≤ G γ) : expectation w F ≤ expectation w G :=
  Finset.sum_le_sum fun γ _ =>
    mul_le_mul_of_nonneg_left (h γ) (Finset.prod_nonneg fun a _ => hw (γ a))

theorem expectation_nonneg {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) {m : ℕ} {F : (Fin m → Ω) → ℝ}
    (h : ∀ γ, 0 ≤ F γ) : 0 ≤ expectation w F :=
  Finset.sum_nonneg fun γ _ => mul_nonneg (Finset.prod_nonneg fun a _ => hw (γ a)) (h γ)

theorem expectation_add (w : Ω → ℝ) {m : ℕ} (F G : (Fin m → Ω) → ℝ) :
    expectation w (fun γ => F γ + G γ) = expectation w F + expectation w G := by
  simp only [expectation, mul_add, Finset.sum_add_distrib]

theorem expectation_const_mul (w : Ω → ℝ) {m : ℕ} (c : ℝ) (F : (Fin m → Ω) → ℝ) :
    expectation w (fun γ => c * F γ) = c * expectation w F := by
  simp only [expectation, Finset.mul_sum]
  exact Finset.sum_congr rfl fun γ _ => by ring

theorem expectation_sum (w : Ω → ℝ) {m : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → (Fin m → Ω) → ℝ) :
    expectation w (fun γ => ∑ i ∈ s, f i γ) = ∑ i ∈ s, expectation w (f i) := by
  simp only [expectation, Finset.mul_sum]
  exact Finset.sum_comm

theorem expectation_const {w : Ω → ℝ} (hw : ∑ ω, w ω = 1) {m : ℕ} (c : ℝ) :
    expectation w (fun _ : Fin m → Ω => c) = c := by
  induction m with
  | zero => exact expectation_zero w _ Fin.elim0
  | succ m ih =>
    rw [expectation_succ]
    simp only [ih]
    rw [← Finset.sum_mul, hw, one_mul]

theorem expectation_linear_pow_succ (w g : Ω → ℝ) {m : ℕ} (c : Fin (m + 1) → ℝ) (j : ℕ) :
    expectation w (fun γ => (∑ a, c a * g (γ a)) ^ j) =
      ∑ i ∈ range (j + 1), c 0 ^ i * (∑ ω, w ω * g ω ^ i) *
        expectation w (fun γ => (∑ a, c (Fin.succ a) * g (γ a)) ^ (j - i)) * j.choose i := by
  have h : ∀ ω, expectation w (fun γ => (∑ a, c a * g (Fin.cons ω γ a)) ^ j) =
      ∑ i ∈ range (j + 1), (c 0 * g ω) ^ i * j.choose i *
        expectation w (fun γ => (∑ a, c (Fin.succ a) * g (γ a)) ^ (j - i)) := by
    intro ω
    have e : (fun γ : Fin m → Ω => (∑ a, c a * g ((Fin.cons ω γ : Fin (m + 1) → Ω) a)) ^ j) =
        fun γ =>
        ∑ i ∈ range (j + 1), (c 0 * g ω) ^ i * j.choose i *
          (∑ a, c (Fin.succ a) * g (γ a)) ^ (j - i) := by
      funext γ
      rw [Fin.sum_univ_succ, add_pow]
      simp only [Fin.cons_zero, Fin.cons_succ]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, expectation_sum]
    exact Finset.sum_congr rfl fun i _ => expectation_const_mul _ _ _
  rw [expectation_succ]
  simp only [h, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.sum_mul]
  exact Finset.sum_congr rfl fun ω _ => by ring

noncomputable def gaussianMoment (j : ℕ) (s : ℝ) : ℝ :=
  if j % 2 = 0 then ((j - 1).doubleFactorial : ℝ) * s ^ (j / 2) else 0

theorem gaussianMoment_nonneg (j : ℕ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ gaussianMoment j s := by
  unfold gaussianMoment
  split_ifs
  · exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hs _)
  · exact le_rfl

theorem sum_gaussianMoment {j : ℕ} (hj : j ≤ 8) (a s : ℝ) :
    ∑ i ∈ range (j + 1), a ^ i * gaussianMoment i 1 * gaussianMoment (j - i) s * j.choose i =
      gaussianMoment j (a ^ 2 + s) := by
  interval_cases j <;>
    simp [Finset.sum_range_succ, gaussianMoment, Nat.doubleFactorial, Nat.choose] <;> ring

theorem expectation_linear_pow_eq {w g : Ω → ℝ} {N : ℕ} (hN : N ≤ 8)
    (hμ : ∀ i ≤ N, ∑ ω, w ω * g ω ^ i = gaussianMoment i 1) {m : ℕ} (c : Fin m → ℝ) {j : ℕ}
    (hj : j ≤ N) :
    expectation w (fun γ => (∑ a, c a * g (γ a)) ^ j) = gaussianMoment j (∑ a, c a ^ 2) := by
  have hw : ∑ ω, w ω = 1 := by
    have h := hμ 0 (Nat.zero_le N)
    simpa [gaussianMoment, Nat.doubleFactorial] using h
  induction m generalizing j with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    rw [expectation_const hw]
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h
      simp [gaussianMoment, Nat.doubleFactorial]
    · rw [zero_pow h.ne']
      unfold gaussianMoment
      split_ifs
      · rw [zero_pow (by omega), mul_zero]
      · rfl
  | succ m ih =>
    rw [expectation_linear_pow_succ]
    have hterm : ∀ i ∈ range (j + 1),
        c 0 ^ i * (∑ ω, w ω * g ω ^ i) *
          expectation w (fun γ => (∑ a, c (Fin.succ a) * g (γ a)) ^ (j - i)) * j.choose i =
        c 0 ^ i * gaussianMoment i 1 * gaussianMoment (j - i) (∑ a, c (Fin.succ a) ^ 2) *
          j.choose i := by
      intro i hi
      have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [hμ i (hi'.trans hj), ih (fun a => c (Fin.succ a)) (by omega)]
    rw [Finset.sum_congr rfl hterm, sum_gaussianMoment (hj.trans hN), Fin.sum_univ_succ]

theorem expectation_linear_pow_le {w g : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω)
    (hμ0 : ∀ i ≤ 8, 0 ≤ ∑ ω, w ω * g ω ^ i)
    (hμ : ∀ i ≤ 8, ∑ ω, w ω * g ω ^ i ≤ gaussianMoment i 1)
    (hodd : ∀ i ≤ 8, i % 2 = 1 → ∑ ω, w ω * g ω ^ i = 0) (hw : ∑ ω, w ω = 1)
    {m : ℕ} (c : Fin m → ℝ) {j : ℕ} (hj : j ≤ 8) :
    (j % 2 = 1 → expectation w (fun γ => (∑ a, c a * g (γ a)) ^ j) = 0) ∧
      expectation w (fun γ => (∑ a, c a * g (γ a)) ^ j) ≤ gaussianMoment j (∑ a, c a ^ 2) := by
  induction m generalizing j with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    rw [expectation_const hw]
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h
      simp [gaussianMoment, Nat.doubleFactorial]
    · rw [zero_pow h.ne']
      exact ⟨fun _ => rfl, gaussianMoment_nonneg j le_rfl⟩
  | succ m ih =>
    rw [expectation_linear_pow_succ]
    set c' : Fin m → ℝ := fun a => c (Fin.succ a)
    constructor
    · intro hjo
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rcases Nat.mod_two_eq_zero_or_one i with h | h
      · rw [(ih c' (by omega)).1 (by omega)]
        ring
      · rw [hodd i (hi'.trans hj) h]
        ring
    · rw [Fin.sum_univ_succ, ← sum_gaussianMoment hj]
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rcases Nat.mod_two_eq_zero_or_one i with h | h
      · have hc : 0 ≤ c 0 ^ i := by
          obtain ⟨k, hk⟩ : ∃ k, i = 2 * k := ⟨i / 2, by omega⟩
          rw [hk, pow_mul]
          exact pow_nonneg (sq_nonneg _) _
        have hA0 : 0 ≤ expectation w (fun γ => (∑ a, c' a * g (γ a)) ^ (j - i)) := by
          rcases Nat.mod_two_eq_zero_or_one (j - i) with h' | h'
          · refine expectation_nonneg hw0 fun γ => ?_
            obtain ⟨k, hk⟩ : ∃ k, j - i = 2 * k := ⟨(j - i) / 2, by omega⟩
            rw [hk, pow_mul]
            exact pow_nonneg (sq_nonneg _) _
          · rw [(ih c' (by omega)).1 h']
        have hA := (ih c' (j := j - i) (by omega)).2
        have hμi := hμ i (hi'.trans hj)
        have hμi0 := hμ0 i (hi'.trans hj)
        have hch : (0 : ℝ) ≤ j.choose i := Nat.cast_nonneg _
        have hcg := mul_nonneg hc (gaussianMoment_nonneg i zero_le_one)
        gcongr
      · rw [hodd i (hi'.trans hj) h]
        have : gaussianMoment i 1 = 0 := by simp [gaussianMoment, h]
        rw [this]
        simp

theorem expectation_sum_sq_pow {w g : Ω → ℝ}
    (hμ : ∀ i ≤ 8, ∑ ω, w ω * g ω ^ i = gaussianMoment i 1) {m : ℕ} (c : Fin m → ℝ)
    (hc : ∀ a, c a = 0 ∨ c a = 1) {k : ℕ} (hk : k ≤ 4) :
    expectation w (fun γ => (∑ a, c a * g (γ a) ^ 2) ^ k) =
      ∏ t ∈ range k, ((∑ a, c a) + 2 * t) := by
  have hw : ∑ ω, w ω = 1 := by
    have h := hμ 0 (by norm_num)
    simpa [gaussianMoment, Nat.doubleFactorial] using h
  induction m generalizing k with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    rw [expectation_const hw]
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h
      simp
    · rw [zero_pow h.ne', Finset.prod_eq_zero (Finset.mem_range.mpr h)]
      simp
  | succ m ih =>
    have h := expectation_linear_pow_succ w (fun ω => g ω ^ 2) c k
    simp only [← pow_mul] at h
    rw [h]
    have hterm : ∀ i ∈ range (k + 1),
        c 0 ^ i * (∑ ω, w ω * g ω ^ (2 * i)) *
          expectation w (fun γ => (∑ a, c (Fin.succ a) * g (γ a) ^ 2) ^ (k - i)) * k.choose i =
        c 0 ^ i * ((2 * i - 1).doubleFactorial : ℝ) *
          (∏ t ∈ range (k - i), ((∑ a, c (Fin.succ a)) + 2 * t)) * k.choose i := by
      intro i hi
      have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [hμ (2 * i) (by omega), ih (fun a => c (Fin.succ a)) (fun a => hc _) (by omega)]
      simp [gaussianMoment]
    rw [Finset.sum_congr rfl hterm, Fin.sum_univ_succ]
    generalize ∑ a, c (Fin.succ a) = s
    rcases hc 0 with h0 | h0 <;> rw [h0] <;> interval_cases k <;>
      simp [Finset.sum_range_succ, Finset.prod_range_succ, Nat.doubleFactorial, Nat.choose] <;>
      ring

theorem sum_gaussHermiteWeight_mul_pow {i : ℕ} (hi : i ≤ 8) :
    ∑ ω, gaussHermiteWeight ω * gaussHermiteNode ω ^ i = gaussianMoment i 1 := by
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · obtain ⟨j, rfl⟩ : ∃ j, i = 2 * j := ⟨i / 2, by omega⟩
    rw [sum_gaussHermiteWeight_mul_pow_two_mul (by omega)]
    simp [gaussianMoment]
  · rw [sum_gaussHermiteWeight_mul_pow_of_odd (Nat.odd_iff.mpr h)]
    simp [gaussianMoment, h]

noncomputable def rademacherWeight : Fin 2 → ℝ := fun _ => 1 / 2

def rademacherValue : Fin 2 → ℝ := ![1, -1]

theorem sum_rademacherWeight_mul_pow (i : ℕ) :
    ∑ ω, rademacherWeight ω * rademacherValue ω ^ i = if i % 2 = 0 then 1 else 0 := by
  rw [Fin.sum_univ_two]
  simp only [rademacherWeight, rademacherValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_pow]
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · simp only [h, ↓reduceIte, Even.neg_one_pow (Nat.even_iff.mpr h)]
    norm_num
  · simp only [h, one_ne_zero, ↓reduceIte, Odd.neg_one_pow (Nat.odd_iff.mpr h)]
    norm_num

theorem expectation_rademacher_linear_pow_le {m : ℕ} (c : Fin m → ℝ) {j : ℕ} (hj : j ≤ 8) :
    expectation rademacherWeight (fun γ => (∑ a, c a * rademacherValue (γ a)) ^ j) ≤
      gaussianMoment j (∑ a, c a ^ 2) := by
  refine (expectation_linear_pow_le (fun _ => by norm_num [rademacherWeight]) (fun i _ => ?_)
    (fun i hi => ?_) (fun i _ hi => ?_) ?_ c hj).2
  · rw [sum_rademacherWeight_mul_pow]
    split_ifs <;> norm_num
  · rw [sum_rademacherWeight_mul_pow]
    interval_cases i <;> simp [gaussianMoment, Nat.doubleFactorial]
  · rw [sum_rademacherWeight_mul_pow]
    simp [hi]
  · simp [rademacherWeight]

theorem expectation_rademacher_linear_sq {m : ℕ} (c : Fin m → ℝ) :
    expectation rademacherWeight (fun γ => (∑ a, c a * rademacherValue (γ a)) ^ 2) =
      ∑ a, c a ^ 2 := by
  rw [expectation_linear_pow_eq (N := 2) (by norm_num) (fun i hi => ?_) c le_rfl]
  · simp [gaussianMoment, Nat.doubleFactorial]
  · rw [sum_rademacherWeight_mul_pow]
    interval_cases i <;> simp [gaussianMoment, Nat.doubleFactorial]

theorem gaussianMoment_two_mul (k : ℕ) (s : ℝ) :
    gaussianMoment (2 * k) s = ((2 * k - 1).doubleFactorial : ℝ) * s ^ k := by
  simp [gaussianMoment]

theorem expectation_comm {Ω' : Type*} [Fintype Ω'] (w : Ω → ℝ) (w' : Ω' → ℝ) {m m' : ℕ}
    (F : (Fin m → Ω) → (Fin m' → Ω') → ℝ) :
    expectation w (fun γ => expectation w' (fun δ => F γ δ)) =
      expectation w' (fun δ => expectation w (fun γ => F γ δ)) := by
  simp only [expectation, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun δ _ => Finset.sum_congr rfl fun γ _ => by ring

theorem expectation_snoc (w : Ω → ℝ) {m : ℕ} (F : (Fin (m + 1) → Ω) → ℝ) :
    expectation w F = expectation w (fun γ => ∑ ω, w ω * F (Fin.snoc γ ω)) := by
  rw [expectation, ← (Fin.snocEquiv fun _ => Ω).sum_comp, Fintype.sum_prod_type, expectation,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Fin.snocEquiv_apply, Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  ring

end B0077
