module

public import B0033.Main

@[expose] public section

namespace B0033

open Finset

noncomputable section

universe u v w w'

section Rk

variable {k : Type v} [Field k] {V : Type w} {W : Type w'} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [FiniteDimensional k W]

def rk (f : V →ₗ[k] W) : ℕ := Module.finrank k (LinearMap.range f)

theorem rk_add_le (f g : V →ₗ[k] W) : rk (f + g) ≤ rk f + rk g :=
  (Submodule.finrank_mono (LinearMap.range_add_le f g)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

omit [FiniteDimensional k W] in
theorem rk_neg (f : V →ₗ[k] W) : rk (-f) = rk f := by
  unfold rk
  rw [LinearMap.range_neg]

theorem rk_sub_le (f g : V →ₗ[k] W) : rk (f - g) ≤ rk f + rk g := by
  rw [sub_eq_add_neg]
  exact (rk_add_le _ _).trans (by rw [rk_neg])

theorem rank_eq_rk (f : V →ₗ[k] W) : f.rank = (rk f : Cardinal) := by
  unfold rk LinearMap.rank
  rw [Module.finrank_eq_rank]

end Rk

theorem near_additive_finite_groups : Statements.NearAdditiveFiniteGroups.{u, v, w, w'} := by
  intro G _ _ k _ _ V _ _ _ W _ _ _ F
  classical
  show Fintype.card G * ∑ x, rk (F x) ≤ 120009 * ∑ x, ∑ y, rk (F (x * y) - F x - F y)
  set q := Fintype.card G with hq
  have hq0 : 0 < q := Fintype.card_pos
  set T := ∑ x, ∑ y, rk (F (x * y) - F x - F y) with hT
  let Lh : G → G → V →ₗ[k] W := fun h x => F (h * x) - F x
  have hLh_sum : ∀ h, ∑ x, ∑ u, rk (Lh h u - Lh h x) ≤ 2 * T := by
    intro h
    have e : ∀ x y, Lh h (x * y) - Lh h x =
        (F (h * x * y) - F (h * x) - F y) - (F (x * y) - F x - F y) := by
      intro x y
      simp only [Lh, mul_assoc]
      abel
    calc ∑ x, ∑ u, rk (Lh h u - Lh h x) = ∑ x, ∑ y, rk (Lh h (x * y) - Lh h x) :=
          sum_congr rfl fun x _ => (Fintype.sum_equiv (Equiv.mulLeft x) _ _ fun _ => rfl).symm
      _ ≤ ∑ x, ∑ y, (rk (F (h * x * y) - F (h * x) - F y) + rk (F (x * y) - F x - F y)) :=
          sum_le_sum fun x _ => sum_le_sum fun y _ => by
            rw [e]
            exact rk_sub_le _ _
      _ = ∑ x, ∑ y, rk (F (h * x * y) - F (h * x) - F y) + T := by
          simp only [sum_add_distrib, hT]
      _ = T + T := by
          rw [Fintype.sum_equiv (Equiv.mulLeft h)
            (fun x => ∑ y, rk (F (h * x * y) - F (h * x) - F y))
            (fun x => ∑ y, rk (F (x * y) - F x - F y)) fun _ => rfl]
      _ = 2 * T := by ring
  have hmin : ∀ h, ∃ x₀, ∀ x, ∑ u, rk (Lh h u - Lh h x₀) ≤ ∑ u, rk (Lh h u - Lh h x) := by
    intro h
    obtain ⟨x₀, _, hx₀⟩ := exists_min_image univ (fun x => ∑ u, rk (Lh h u - Lh h x))
      univ_nonempty
    exact ⟨x₀, fun x => hx₀ x (mem_univ x)⟩
  choose x₀ hx₀ using hmin
  let B : G → V →ₗ[k] W := fun h => Lh h (x₀ h)
  have hB : ∀ h, q * ∑ u, rk (Lh h u - B h) ≤ 2 * T := by
    intro h
    calc q * ∑ u, rk (Lh h u - B h) = ∑ _x : G, ∑ u, rk (Lh h u - B h) := by
          rw [sum_const, card_univ, smul_eq_mul]
      _ ≤ ∑ x, ∑ u, rk (Lh h u - Lh h x) := sum_le_sum fun x _ => hx₀ h x
      _ ≤ 2 * T := hLh_sum h
  have hB' : ∑ h, ∑ u, rk (Lh h u - B h) ≤ 2 * T := by
    have h1 : q * ∑ h, ∑ u, rk (Lh h u - B h) ≤ q * (2 * T) := by
      calc q * ∑ h, ∑ u, rk (Lh h u - B h) = ∑ h, q * ∑ u, rk (Lh h u - B h) := by
            rw [mul_sum]
        _ ≤ ∑ _h : G, 2 * T := sum_le_sum fun h _ => hB h
        _ = q * (2 * T) := by rw [sum_const, card_univ, smul_eq_mul]
    exact Nat.le_of_mul_le_mul_left h1 hq0
  set r' := 6 * T / (q * q) with hr'
  have hB_defect : ∀ g h, rk (B (g * h) - B g - B h) ≤ r' := by
    intro g h
    have e : ∀ x, B (g * h) - B g - B h =
        -(Lh (g * h) x - B (g * h)) + (Lh g (h * x) - B g) + (Lh h x - B h) := by
      intro x
      simp only [Lh, mul_assoc]
      abel
    have hx : ∀ x, rk (B (g * h) - B g - B h) ≤
        rk (Lh (g * h) x - B (g * h)) + rk (Lh g (h * x) - B g) + rk (Lh h x - B h) := by
      intro x
      rw [e x]
      refine (rk_add_le _ _).trans (add_le_add ((rk_add_le _ _).trans ?_) le_rfl)
      rw [rk_neg]
    have hsum : q * rk (B (g * h) - B g - B h) ≤ ∑ x, rk (Lh (g * h) x - B (g * h)) +
        ∑ u, rk (Lh g u - B g) + ∑ x, rk (Lh h x - B h) := by
      calc q * rk (B (g * h) - B g - B h) = ∑ _x : G, rk (B (g * h) - B g - B h) := by
            rw [sum_const, card_univ, smul_eq_mul]
        _ ≤ ∑ x, (rk (Lh (g * h) x - B (g * h)) + rk (Lh g (h * x) - B g) +
            rk (Lh h x - B h)) := sum_le_sum fun x _ => hx x
        _ = ∑ x, rk (Lh (g * h) x - B (g * h)) + ∑ u, rk (Lh g u - B g) +
            ∑ x, rk (Lh h x - B h) := by
          rw [sum_add_distrib, sum_add_distrib, Fintype.sum_equiv (Equiv.mulLeft h)
            (fun x => rk (Lh g (h * x) - B g)) (fun u => rk (Lh g u - B g)) fun _ => rfl]
    have h6 : rk (B (g * h) - B g - B h) * (q * q) ≤ 6 * T := by
      calc rk (B (g * h) - B g - B h) * (q * q) = q * (q * rk (B (g * h) - B g - B h)) := by
            ring
        _ ≤ q * (∑ x, rk (Lh (g * h) x - B (g * h)) + ∑ u, rk (Lh g u - B g) +
            ∑ x, rk (Lh h x - B h)) := Nat.mul_le_mul_left _ hsum
        _ = q * ∑ x, rk (Lh (g * h) x - B (g * h)) + q * ∑ u, rk (Lh g u - B g) +
            q * ∑ x, rk (Lh h x - B h) := by ring
        _ ≤ 2 * T + 2 * T + 2 * T := add_le_add (add_le_add (hB _) (hB _)) (hB _)
        _ = 6 * T := by ring
    rw [hr', Nat.le_div_iff_mul_le (Nat.mul_pos hq0 hq0)]
    exact h6
  have hBF_sum : q * ∑ h, rk (B h - F h) ≤ 3 * T := by
    have hx : ∀ h x, rk (B h - F h) ≤ rk (Lh h x - B h) + rk (F (h * x) - F h - F x) := by
      intro h x
      have e : B h - F h = -(Lh h x - B h) + (F (h * x) - F h - F x) := by
        simp only [Lh]
        abel
      rw [e]
      exact (rk_add_le _ _).trans (by rw [rk_neg])
    calc q * ∑ h, rk (B h - F h) = ∑ h, ∑ _x : G, rk (B h - F h) := by
          rw [mul_sum]
          exact sum_congr rfl fun h _ => by rw [sum_const, card_univ, smul_eq_mul]
      _ ≤ ∑ h, ∑ x, (rk (Lh h x - B h) + rk (F (h * x) - F h - F x)) :=
          sum_le_sum fun h _ => sum_le_sum fun x _ => hx h x
      _ = ∑ h, ∑ x, rk (Lh h x - B h) + T := by simp only [sum_add_distrib, hT]
      _ ≤ 2 * T + T := add_le_add hB' le_rfl
      _ = 3 * T := by ring
  have hB1 : rk (B 1) ≤ r' := by
    have h := hB_defect 1 1
    rwa [one_mul, show B 1 - B 1 - B 1 = -B 1 by abel, rk_neg] at h
  have hB_rank : ∀ h, rk (B h) ≤ 20001 * r' := by
    intro h
    let φ : ℤ → V →ₗ[k] W := fun j => B (h ^ j)
    have hφ : ∀ a b : ℤ, (φ (a + b) - φ a - φ b).rank ≤ r' := by
      intro a b
      simp only [φ, zpow_add]
      rw [rank_eq_rk]
      exact_mod_cast hB_defect _ _
    have hm : 0 < orderOf h := orderOf_pos h
    have h1 := near_additive_integers.{v, w, w'} k V W r' φ hφ (orderOf h)
    have hφm : φ ((orderOf h : ℕ) : ℤ) = B 1 := by
      simp only [φ, zpow_natCast, pow_orderOf_eq_one]
    have hφ1 : φ 1 = B h := by
      simp only [φ, zpow_one]
    rw [hφm, hφ1, rank_eq_rk] at h1
    have h2 : rk (B 1 - ((orderOf h : ℕ) : ℤ) • B h) ≤ 20000 * r' := by exact_mod_cast h1
    have h3 : rk (((orderOf h : ℕ) : ℤ) • B h) = rk (B h) := by
      rw [← Int.cast_smul_eq_zsmul k]
      unfold rk
      rw [LinearMap.range_smul _ _ (by exact_mod_cast hm.ne')]
    have h4 : rk (((orderOf h : ℕ) : ℤ) • B h) ≤
        rk (B 1 - ((orderOf h : ℕ) : ℤ) • B h) + rk (B 1) := by
      have e : ((orderOf h : ℕ) : ℤ) • B h = -(B 1 - ((orderOf h : ℕ) : ℤ) • B h) + B 1 := by
        abel
      have := rk_add_le (-(B 1 - ((orderOf h : ℕ) : ℤ) • B h)) (B 1)
      rw [rk_neg, ← e] at this
      exact this
    omega
  have hF : ∀ h, rk (F h) ≤ rk (B h) + rk (B h - F h) := by
    intro h
    have e : F h = B h - (B h - F h) := by abel
    calc rk (F h) = rk (B h - (B h - F h)) := by rw [← e]
      _ ≤ rk (B h) + rk (B h - F h) := rk_sub_le _ _
  have h6 : r' * (q * q) ≤ 6 * T := Nat.div_mul_le_self _ _
  have hsumB : ∑ x, rk (B x) ≤ q * (20001 * r') := by
    calc ∑ x, rk (B x) ≤ ∑ _x : G, 20001 * r' := sum_le_sum fun x _ => hB_rank x
      _ = q * (20001 * r') := by rw [sum_const, card_univ, smul_eq_mul]
  calc q * ∑ x, rk (F x) ≤ q * ∑ x, (rk (B x) + rk (B x - F x)) :=
        Nat.mul_le_mul_left _ (sum_le_sum fun x _ => hF x)
    _ = q * ∑ x, rk (B x) + q * ∑ x, rk (B x - F x) := by rw [sum_add_distrib, mul_add]
    _ ≤ q * (q * (20001 * r')) + 3 * T := add_le_add (Nat.mul_le_mul_left _ hsumB) hBF_sum
    _ = 20001 * (r' * (q * q)) + 3 * T := by ring
    _ ≤ 20001 * (6 * T) + 3 * T := add_le_add (Nat.mul_le_mul_left _ h6) le_rfl
    _ = 120009 * T := by ring

end

end B0033
