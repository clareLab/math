module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0160

open Finset

theorem card_mul_sum_le_of_uniform {G : Type*} [Group G] [Fintype G] {M : Type*}
    [AddCommGroup M] (μ : M → ℝ) (hadd : ∀ x y, μ (x + y) ≤ μ x + μ y)
    (hneg : ∀ x, μ (-x) = μ x) (C : ℝ) (F : G → M)
    (hU : ∀ (B : G → M) (r : ℝ), B 1 = 0 → (∀ g h, μ (B (g * h) - B g - B h) ≤ r) →
      ∀ h, μ (B h) ≤ C * r) :
    (Fintype.card G : ℝ) * ∑ x, μ (F x) ≤ (6 * C + 3) * ∑ x, ∑ y, μ (F (x * y) - F x - F y) := by
  classical
  have hsub : ∀ x y, μ (x - y) ≤ μ x + μ y := fun x y => by
    rw [sub_eq_add_neg]
    exact (hadd _ _).trans (by rw [hneg])
  have hq0 : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  set T := ∑ x, ∑ y, μ (F (x * y) - F x - F y) with hT
  let L : G → G → M := fun h x => F (h * x) - F x
  have hL : ∀ h, ∑ x, ∑ u, μ (L h u - L h x) ≤ 2 * T := by
    intro h
    have e : ∀ x y, L h (x * y) - L h x =
        (F (h * x * y) - F (h * x) - F y) - (F (x * y) - F x - F y) := by
      intro x y
      simp only [L, mul_assoc]
      abel
    calc ∑ x, ∑ u, μ (L h u - L h x) = ∑ x, ∑ y, μ (L h (x * y) - L h x) :=
          sum_congr rfl fun x _ => (Fintype.sum_equiv (Equiv.mulLeft x) _ _ fun _ => rfl).symm
      _ ≤ ∑ x, ∑ y, (μ (F (h * x * y) - F (h * x) - F y) + μ (F (x * y) - F x - F y)) :=
          sum_le_sum fun x _ => sum_le_sum fun y _ => by
            rw [e]
            exact hsub _ _
      _ = ∑ x, ∑ y, μ (F (h * x * y) - F (h * x) - F y) + T := by
          simp only [sum_add_distrib, hT]
      _ = T + T := by
          rw [Fintype.sum_equiv (Equiv.mulLeft h)
            (fun x => ∑ y, μ (F (h * x * y) - F (h * x) - F y))
            (fun x => ∑ y, μ (F (x * y) - F x - F y)) fun _ => rfl]
      _ = 2 * T := by ring
  have hmin : ∀ h, ∃ x₀, ∀ x, ∑ u, μ (L h u - L h x₀) ≤ ∑ u, μ (L h u - L h x) := by
    intro h
    obtain ⟨x₀, _, hx₀⟩ := exists_min_image univ (fun x => ∑ u, μ (L h u - L h x))
      univ_nonempty
    exact ⟨x₀, fun x => hx₀ x (mem_univ x)⟩
  choose x₀ hx₀ using hmin
  let B : G → M := fun h => L h (x₀ h)
  have hB : ∀ h, (Fintype.card G : ℝ) * ∑ u, μ (L h u - B h) ≤ 2 * T := by
    intro h
    calc (Fintype.card G : ℝ) * ∑ u, μ (L h u - B h) = ∑ _x : G, ∑ u, μ (L h u - B h) := by
          rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ ∑ x, ∑ u, μ (L h u - L h x) := sum_le_sum fun x _ => hx₀ h x
      _ ≤ 2 * T := hL h
  have hB' : ∑ h, ∑ u, μ (L h u - B h) ≤ 2 * T := by
    have h1 : (Fintype.card G : ℝ) * ∑ h, ∑ u, μ (L h u - B h) ≤
        (Fintype.card G : ℝ) * (2 * T) := by
      calc (Fintype.card G : ℝ) * ∑ h, ∑ u, μ (L h u - B h) =
            ∑ h, (Fintype.card G : ℝ) * ∑ u, μ (L h u - B h) := by rw [mul_sum]
        _ ≤ ∑ _h : G, 2 * T := sum_le_sum fun h _ => hB h
        _ = (Fintype.card G : ℝ) * (2 * T) := by rw [sum_const, card_univ, nsmul_eq_mul]
    exact le_of_mul_le_mul_left h1 hq0
  have hBd : ∀ g h, (Fintype.card G : ℝ) ^ 2 * μ (B (g * h) - B g - B h) ≤ 6 * T := by
    intro g h
    have e : ∀ x, B (g * h) - B g - B h =
        -(L (g * h) x - B (g * h)) + (L g (h * x) - B g) + (L h x - B h) := by
      intro x
      simp only [L, mul_assoc]
      abel
    have hx : ∀ x, μ (B (g * h) - B g - B h) ≤
        μ (L (g * h) x - B (g * h)) + μ (L g (h * x) - B g) + μ (L h x - B h) := by
      intro x
      rw [e x]
      refine (hadd _ _).trans (add_le_add ((hadd _ _).trans ?_) le_rfl)
      rw [hneg]
    have hsum : (Fintype.card G : ℝ) * μ (B (g * h) - B g - B h) ≤
        ∑ x, μ (L (g * h) x - B (g * h)) + ∑ u, μ (L g u - B g) + ∑ x, μ (L h x - B h) := by
      calc (Fintype.card G : ℝ) * μ (B (g * h) - B g - B h) =
            ∑ _x : G, μ (B (g * h) - B g - B h) := by
            rw [sum_const, card_univ, nsmul_eq_mul]
        _ ≤ ∑ x, (μ (L (g * h) x - B (g * h)) + μ (L g (h * x) - B g) + μ (L h x - B h)) :=
            sum_le_sum fun x _ => hx x
        _ = ∑ x, μ (L (g * h) x - B (g * h)) + ∑ u, μ (L g u - B g) +
            ∑ x, μ (L h x - B h) := by
          rw [sum_add_distrib, sum_add_distrib, Fintype.sum_equiv (Equiv.mulLeft h)
            (fun x => μ (L g (h * x) - B g)) (fun u => μ (L g u - B g)) fun _ => rfl]
    calc (Fintype.card G : ℝ) ^ 2 * μ (B (g * h) - B g - B h) =
          (Fintype.card G : ℝ) * ((Fintype.card G : ℝ) * μ (B (g * h) - B g - B h)) := by ring
      _ ≤ (Fintype.card G : ℝ) * (∑ x, μ (L (g * h) x - B (g * h)) + ∑ u, μ (L g u - B g) +
          ∑ x, μ (L h x - B h)) := mul_le_mul_of_nonneg_left hsum hq0.le
      _ = (Fintype.card G : ℝ) * ∑ x, μ (L (g * h) x - B (g * h)) +
          (Fintype.card G : ℝ) * ∑ u, μ (L g u - B g) +
          (Fintype.card G : ℝ) * ∑ x, μ (L h x - B h) := by ring
      _ ≤ 2 * T + 2 * T + 2 * T := add_le_add (add_le_add (hB _) (hB _)) (hB _)
      _ = 6 * T := by ring
  have hBF : (Fintype.card G : ℝ) * ∑ h, μ (B h - F h) ≤ 3 * T := by
    have hx : ∀ h x, μ (B h - F h) ≤ μ (L h x - B h) + μ (F (h * x) - F h - F x) := by
      intro h x
      have e : B h - F h = -(L h x - B h) + (F (h * x) - F h - F x) := by
        simp only [L]
        abel
      rw [e]
      exact (hadd _ _).trans (by rw [hneg])
    calc (Fintype.card G : ℝ) * ∑ h, μ (B h - F h) = ∑ h, ∑ _x : G, μ (B h - F h) := by
          rw [mul_sum]
          exact sum_congr rfl fun h _ => by rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ ∑ h, ∑ x, (μ (L h x - B h) + μ (F (h * x) - F h - F x)) :=
          sum_le_sum fun h _ => sum_le_sum fun x _ => hx h x
      _ = ∑ h, ∑ x, μ (L h x - B h) + T := by simp only [sum_add_distrib, hT]
      _ ≤ 2 * T + T := add_le_add hB' le_rfl
      _ = 3 * T := by ring
  have hB1 : B 1 = 0 := by simp [B, L]
  have hq2 : (Fintype.card G : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hq0.ne'
  have hBr := hU B (6 * T / (Fintype.card G : ℝ) ^ 2) hB1 fun g h => by
    rw [le_div_iff₀ (pow_pos hq0 2), mul_comm]
    exact hBd g h
  have hr : (Fintype.card G : ℝ) ^ 2 * (6 * T / (Fintype.card G : ℝ) ^ 2) = 6 * T := by
    field_simp
  have hF : ∀ h, μ (F h) ≤ μ (B h) + μ (B h - F h) := fun h => by
    have := hsub (B h) (B h - F h)
    rwa [sub_sub_cancel] at this
  calc (Fintype.card G : ℝ) * ∑ x, μ (F x) ≤
        (Fintype.card G : ℝ) * ∑ x, (μ (B x) + μ (B x - F x)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => hF x) hq0.le
    _ = (Fintype.card G : ℝ) * ∑ x, μ (B x) + (Fintype.card G : ℝ) * ∑ x, μ (B x - F x) := by
        rw [sum_add_distrib, mul_add]
    _ ≤ (Fintype.card G : ℝ) * ∑ _x : G, C * (6 * T / (Fintype.card G : ℝ) ^ 2) + 3 * T :=
        add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => hBr x) hq0.le) hBF
    _ = C * ((Fintype.card G : ℝ) ^ 2 * (6 * T / (Fintype.card G : ℝ) ^ 2)) + 3 * T := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        ring
    _ = (6 * C + 3) * T := by
        rw [hr]
        ring

end B0160
