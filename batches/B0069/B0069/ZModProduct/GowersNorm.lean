module

public import B0069.ZModProduct.CutNorm
public import B0069.GowersNorm

@[expose] public section

namespace B0069

open Finset B0056
open scoped BigOperators ComplexConjugate

noncomputable section

theorem expect_comp_snd {A B : Type*} [Fintype A] [Nonempty A] [Fintype B] (g : B → ℝ) :
    𝔼 z : A × B, g z.2 = 𝔼 b, g b := by
  rw [expect_prod_type]
  exact Fintype.expect_const (ι := A) (𝔼 b, g b)

theorem cubeProduct_fin_two {G : Type*} [AddCommGroup G] (g : G → ℂ) (x : G) (h : Fin 2 → G) :
    cubeProduct (fun _ => g) x h =
      g x * conj (g (x + h 1)) * (conj (g (x + h 0)) * g (x + (h 0 + h 1))) := by
  have c1 : ∀ z, conjPow 1 z = conj z := fun z => rfl
  have c2 : ∀ z, conjPow 2 z = z := fun z => Complex.conj_conj z
  simp [cubeProduct, prod_cube_succ, card_cons_filter, cubeSum, Fin.sum_univ_two,
    Finset.filter_singleton, conjPow_zero, c1, c2]

theorem cubeProduct_eq_stdAddChar (m : ℕ) [NeZero m] (x : ZMod m × ZMod (m + 1))
    (h : Fin 2 → ZMod m × ZMod (m + 1))
    (hx : x.2.val + (h 0).2.val + (h 1).2.val < m + 1) :
    cubeProduct (fun _ (z : ZMod m × ZMod (m + 1)) =>
      ZMod.stdAddChar (z.1 * (z.2.val : ZMod m))) x h =
        ZMod.stdAddChar ((h 0).1 * ((h 1).2.val : ZMod m) + (h 1).1 * ((h 0).2.val : ZMod m)) := by
  rw [cubeProduct_fin_two]
  have w : ((h 0).2 + (h 1).2).val = (h 0).2.val + (h 1).2.val := ZMod.val_add_of_lt (by omega)
  have v0 : (x.2 + (h 0).2).val = x.2.val + (h 0).2.val := ZMod.val_add_of_lt (by omega)
  have v1 : (x.2 + (h 1).2).val = x.2.val + (h 1).2.val := ZMod.val_add_of_lt (by omega)
  have v01 : (x.2 + ((h 0).2 + (h 1).2)).val = x.2.val + (h 0).2.val + (h 1).2.val := by
    rw [ZMod.val_add_of_lt (by rw [w]; omega), w, add_assoc]
  simp only [Prod.fst_add, Prod.snd_add, v0, v1, v01, Nat.cast_add, ← AddChar.map_neg_eq_conj,
    ← AddChar.map_add_eq_mul]
  congr 1
  ring

theorem le_card_filter_val (m k : ℕ) (p : ℕ → Prop) [DecidablePred p] (hk : k ≤ m + 1)
    (hp : ∀ j < k, p j) : k ≤ #{b : ZMod (m + 1) | p b.val} := by
  have h : #(range k) ≤ #{b : ZMod (m + 1) | p b.val} := by
    refine Finset.card_le_card_of_injOn (fun j : ℕ => (j : ZMod (m + 1))) ?_ ?_
    · intro j hj
      have hj' : j < k := mem_range.1 hj
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨mem_univ _, ?_⟩)
      rw [ZMod.val_natCast_of_lt (by omega)]
      exact hp j hj'
    · intro j hj j' hj' hjj'
      have h1 := congrArg ZMod.val hjj'
      have h2 : j < k := mem_range.1 hj
      have h3 : j' < k := mem_range.1 hj'
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h1
  rwa [card_range] at h

theorem card_filter_val_add_lt (m K : ℕ) (hK : 4 * K < m + 1) :
    3 * (m + 1) ≤ 4 * #{b : ZMod (m + 1) | b.val + K < m + 1} := by
  have h : m + 1 - K ≤ #{b : ZMod (m + 1) | b.val + K < m + 1} :=
    le_card_filter_val m _ (fun j => j + K < m + 1) (by omega)
      fun j hj => show j + K < m + 1 by omega
  omega

theorem card_filter_eight_mul_val_lt (m : ℕ) :
    m + 1 ≤ 8 * #{b : ZMod (m + 1) | 8 * b.val < m + 1} := by
  have h : (m + 8) / 8 ≤ #{b : ZMod (m + 1) | 8 * b.val < m + 1} :=
    le_card_filter_val m _ (fun j => 8 * j < m + 1) (by omega)
      fun j hj => show 8 * j < m + 1 by omega
  omega

theorem half_le_norm_expect_cubeProduct (m : ℕ) [NeZero m] (h : Fin 2 → ZMod m × ZMod (m + 1))
    (h0 : 8 * (h 0).2.val < m + 1) (h1 : 8 * (h 1).2.val < m + 1) :
    1 / 2 ≤ ‖𝔼 x, cubeProduct (fun _ (z : ZMod m × ZMod (m + 1)) =>
      ZMod.stdAddChar (z.1 * (z.2.val : ZMod m))) x h‖ := by
  set γ : ℂ := ZMod.stdAddChar ((h 0).1 * ((h 1).2.val : ZMod m) +
    (h 1).1 * ((h 0).2.val : ZMod m)) with hγ
  have hγ1 : ‖γ‖ = 1 := norm_stdAddChar m _
  have hK : 4 * ((h 0).2.val + (h 1).2.val) < m + 1 := by omega
  have hre_ge : ∀ y : ℂ, ‖y‖ ≤ 1 → -1 ≤ (conj γ * y).re := fun y hy => by
    have h2 := Complex.abs_re_le_norm (conj γ * y)
    rw [norm_mul, Complex.norm_conj, hγ1, one_mul] at h2
    linarith [neg_abs_le (conj γ * y).re]
  have hre : ∀ x : ZMod m × ZMod (m + 1),
      2 * (if x.2.val + ((h 0).2.val + (h 1).2.val) < m + 1 then (1 : ℝ) else 0) - 1 ≤
        (conj γ * cubeProduct (fun _ (z : ZMod m × ZMod (m + 1)) =>
          ZMod.stdAddChar (z.1 * (z.2.val : ZMod m))) x h).re := by
    intro x
    split_ifs with hx
    · rw [cubeProduct_eq_stdAddChar m x h (by omega), ← hγ, Complex.conj_mul', hγ1]
      norm_num
    · have := hre_ge _ (norm_cubeProduct_le_one (fun _ (z : ZMod m × ZMod (m + 1)) =>
        ZMod.stdAddChar (z.1 * (z.2.val : ZMod m))) (fun _ z => (norm_stdAddChar m _).le) x h)
      linarith
  have hexp : (1 : ℝ) / 2 ≤ 𝔼 x : ZMod m × ZMod (m + 1),
      (2 * (if x.2.val + ((h 0).2.val + (h 1).2.val) < m + 1 then (1 : ℝ) else 0) - 1) := by
    have hc := card_filter_val_add_lt m ((h 0).2.val + (h 1).2.val) hK
    rw [expect_comp_snd (fun b : ZMod (m + 1) =>
      2 * (if b.val + ((h 0).2.val + (h 1).2.val) < m + 1 then (1 : ℝ) else 0) - 1)]
    rw [Fintype.expect_eq_sum_div_card, ZMod.card, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_boole, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one,
      le_div_iff₀ (by positivity)]
    have h4 : (3 * (m + 1) : ℝ) ≤
        4 * (#{b : ZMod (m + 1) | b.val + ((h 0).2.val + (h 1).2.val) < m + 1} : ℝ) := by
      exact_mod_cast hc
    push_cast
    linarith
  refine hexp.trans ((Finset.expect_le_expect fun x _ => hre x).trans ?_)
  rw [← Complex.re_expect, ← Finset.mul_expect]
  refine (Complex.re_le_norm _).trans (le_of_eq ?_)
  rw [norm_mul, Complex.norm_conj, hγ1, one_mul]

theorem pow_le_norm_gowersAvg_three (m : ℕ) [NeZero m] :
    (1 / 2 : ℝ) ^ 2 ^ 3 ≤ ‖gowersAvg 3 (fun z : ZMod m × ZMod (m + 1) =>
      ZMod.stdAddChar (z.1 * (z.2.val : ZMod m)))‖ := by
  rw [gowersAvg_succ_eq 2, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Finset.expect_nonneg fun _ _ => sq_nonneg _)]
  set τ : ZMod (m + 1) → ℝ := fun b => if 8 * b.val < m + 1 then 1 else 0 with hτ
  have hpt : ∀ h : Fin 2 → ZMod m × ZMod (m + 1), 1 / 4 * (τ (h 0).2 * τ (h 1).2) ≤
      ‖𝔼 x, cubeProduct (fun _ (z : ZMod m × ZMod (m + 1)) =>
        ZMod.stdAddChar (z.1 * (z.2.val : ZMod m))) x h‖ ^ 2 := by
    intro h
    by_cases h0 : 8 * (h 0).2.val < m + 1
    · by_cases h1 : 8 * (h 1).2.val < m + 1
      · have h2 := half_le_norm_expect_cubeProduct m h h0 h1
        simp only [hτ, h0, h1, ite_true, mul_one]
        nlinarith
      · simp only [hτ, h1, ite_false, mul_zero]
        positivity
    · simp only [hτ, h0, ite_false, zero_mul, mul_zero]
      positivity
  have hτexp : (1 : ℝ) / 8 ≤ 𝔼 g : ZMod m × ZMod (m + 1), τ g.2 := by
    have hc := card_filter_eight_mul_val_lt m
    rw [expect_comp_snd τ]
    rw [Fintype.expect_eq_sum_div_card, ZMod.card, le_div_iff₀ (by positivity)]
    simp only [hτ, Finset.sum_boole]
    have h4 : ((m : ℝ) + 1) ≤ 8 * (#{b : ZMod (m + 1) | 8 * b.val < m + 1} : ℝ) := by
      exact_mod_cast hc
    push_cast
    linarith
  have hprod : 𝔼 h : Fin 2 → ZMod m × ZMod (m + 1), τ (h 0).2 * τ (h 1).2 =
      (𝔼 g : ZMod m × ZMod (m + 1), τ g.2) ^ 2 := by
    rw [Fintype.expect_equiv (piFinTwoEquiv fun _ => ZMod m × ZMod (m + 1))
      (fun h => τ (h 0).2 * τ (h 1).2) (fun p => τ p.1.2 * τ p.2.2) (fun h => rfl),
      expect_prod_type, sq, Finset.expect_mul_expect]
  calc (1 / 2 : ℝ) ^ 2 ^ 3 = 1 / 4 * (1 / 8) ^ 2 := by norm_num
    _ ≤ 1 / 4 * (𝔼 g : ZMod m × ZMod (m + 1), τ g.2) ^ 2 := by gcongr
    _ = 𝔼 h : Fin 2 → ZMod m × ZMod (m + 1), 1 / 4 * (τ (h 0).2 * τ (h 1).2) := by
        rw [← hprod, Finset.mul_expect]
    _ ≤ _ := Finset.expect_le_expect fun h _ => hpt h

theorem half_le_gowersNorm (m : ℕ) [NeZero m] (s : ℕ) (hs : 3 ≤ s) :
    1 / 2 ≤ gowersNorm s (fun z : ZMod m × ZMod (m + 1) =>
      ZMod.stdAddChar (z.1 * (z.2.val : ZMod m))) :=
  le_gowersNorm_of_pow_le_of_le hs _ (by norm_num) (pow_le_norm_gowersAvg_three m)

end

end B0069
