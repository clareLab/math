module

public import B0057.AffineInvariant.Extension
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

namespace B0057

open Finset
open scoped BigOperators Classical

theorem one_sub_prod_le_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ a i)
    (h1 : ∀ i ∈ s, a i ≤ 1) : 1 - ∏ i ∈ s, (1 - a i) ≤ ∑ i ∈ s, a i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [prod_insert hj, sum_insert hj]
    have hP0 : 0 ≤ ∏ i ∈ s, (1 - a i) :=
      prod_nonneg fun i hi => by linarith [h1 i (mem_insert_of_mem hi)]
    have hP1 : ∏ i ∈ s, (1 - a i) ≤ 1 :=
      prod_le_one₀ (fun i hi => by linarith [h1 i (mem_insert_of_mem hi)])
        (fun i hi => by linarith [h0 i (mem_insert_of_mem hi)])
    have := ih (fun i hi => h0 i (mem_insert_of_mem hi)) (fun i hi => h1 i (mem_insert_of_mem hi))
    have ha := h0 j (mem_insert_self j s)
    nlinarith

theorem expect_ite_not_le_card_div {α : Type*} [Fintype α] [Nonempty α] (P : α → Prop) :
    𝔼 v : α, (if P v then (0 : ℝ) else 1) =
      ((Fintype.card α : ℝ) - Fintype.card {v // P v}) / Fintype.card α := by
  rw [Fintype.expect_eq_sum_div_card]
  congr 1
  have h1 : ∑ v : α, (if P v then (0 : ℝ) else 1) =
      ∑ v : α, (1 - if P v then (1 : ℝ) else 0) :=
    sum_congr rfl fun v _ => by split_ifs <;> norm_num
  rw [h1, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, sum_boole,
    Fintype.card_subtype]

theorem expect_not_linearIndependent_le (p n r : ℕ) [hp : Fact p.Prime] :
    𝔼 v : Fin r → Fin n → ZMod p, (if LinearIndependent (ZMod p) v then (0 : ℝ) else 1) ≤
      r * p ^ r / p ^ n := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_lt.le
  have hp0 : (0 : ℝ) < p := by linarith
  have hle1 : 𝔼 v : Fin r → Fin n → ZMod p,
      (if LinearIndependent (ZMod p) v then (0 : ℝ) else 1) ≤ 1 := by
    calc _ ≤ 𝔼 _v : Fin r → Fin n → ZMod p, (1 : ℝ) :=
          Finset.expect_le_expect fun v _ => by split_ifs <;> norm_num
      _ = 1 := Fintype.expect_const _
  by_cases hrn : r ≤ n
  · rw [expect_ite_not_le_card_div]
    have hcard : Fintype.card {v : Fin r → Fin n → ZMod p // LinearIndependent (ZMod p) v} =
        ∏ i : Fin r, (p ^ n - p ^ i.val) := by
      rw [← Nat.card_eq_fintype_card]
      have := card_linearIndependent (K := ZMod p) (V := Fin n → ZMod p) (k := r)
        (by rw [Module.finrank_fin_fun]; exact hrn)
      rw [this, ZMod.card, Module.finrank_fin_fun]
    have hall : Fintype.card (Fin r → Fin n → ZMod p) = (p ^ n) ^ r := by
      rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin]
    rw [hcard, hall]
    have hsub : ∀ i : Fin r,
        ((p ^ n - p ^ i.val : ℕ) : ℝ) = (p : ℝ) ^ n * (1 - p ^ i.val / p ^ n) := by
      intro i
      rw [Nat.cast_sub (Nat.pow_le_pow_right hp.out.pos (by omega))]
      push_cast
      field_simp
    have hpn : (0 : ℝ) < (p : ℝ) ^ n := by positivity
    push_cast
    rw [prod_congr rfl fun i _ => hsub i, prod_mul_distrib, prod_const, card_univ,
      Fintype.card_fin]
    have hrew : (((p : ℝ) ^ n) ^ r - (p ^ n) ^ r * ∏ i : Fin r, (1 - (p : ℝ) ^ i.val / p ^ n)) /
        (p ^ n) ^ r = 1 - ∏ i : Fin r, (1 - (p : ℝ) ^ i.val / p ^ n) := by
      field_simp
    rw [hrew]
    refine (one_sub_prod_le_sum _ _ (fun i _ => by positivity) (fun i _ => ?_)).trans ?_
    · rw [div_le_one hpn]
      exact pow_le_pow_right₀ hp1 (by have := i.isLt; omega)
    · calc ∑ i : Fin r, (p : ℝ) ^ i.val / p ^ n ≤ ∑ _i : Fin r, (p : ℝ) ^ r / p ^ n :=
            sum_le_sum fun i _ => by gcongr; exact i.isLt.le
        _ = r * p ^ r / p ^ n := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
  · refine hle1.trans ?_
    have hr : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
    rw [le_div_iff₀ (by positivity)]
    calc (1 : ℝ) * p ^ n ≤ 1 * p ^ r := by gcongr; omega
      _ ≤ r * p ^ r := by gcongr

theorem expect_comp_surjective {A B : Type*} [AddCommGroup A] [Fintype A] [AddCommGroup B]
    [Fintype B] (φ : A →+ B) (hφ : Function.Surjective φ) (F : B → ℝ) :
    𝔼 a, F (φ a) = 𝔼 b, F b := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  have hfib : ∀ b, (univ.filter fun a => φ a = b).card = (univ.filter fun a => φ a = 0).card :=
    fun b => AddMonoidHom.card_fiber_eq_of_mem_range φ (hφ b) ⟨0, map_zero φ⟩
  have hsum : ∑ a, F (φ a) = (univ.filter fun a => φ a = 0).card * ∑ b, F b := by
    rw [← Finset.sum_fiberwise univ φ (fun a => F (φ a)), Finset.mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_congr rfl (fun a ha => by rw [(mem_filter.1 ha).2]), sum_const, hfib,
      nsmul_eq_mul]
  have hcard : Fintype.card A = Fintype.card B * (univ.filter fun a => φ a = 0).card := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := φ) (t := univ) (fun a _ => mem_univ _)]
    simp only [hfib, sum_const, card_univ, smul_eq_mul]
  have hk : (0 : ℝ) < (univ.filter fun a => φ a = 0).card := by
    have hk0 : (univ.filter fun a => φ a = 0).Nonempty := ⟨0, by simp⟩
    exact_mod_cast card_pos.2 hk0
  have hB : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  rw [hsum, hcard]
  push_cast
  field_simp

theorem exists_left_inverse_of_linearIndependent {p n r : ℕ} [Fact p.Prime]
    {v : Fin r → Fin n → ZMod p} (hv : LinearIndependent (ZMod p) v) :
    ∃ g : (Fin n → ZMod p) →ₗ[ZMod p] (Fin r → ZMod p), ∀ i, g (v i) = Pi.single i 1 := by
  let f := Fintype.linearCombination (ZMod p) v
  have hker : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro t ht
    rw [Fintype.linearCombination_apply] at ht
    funext i
    exact Fintype.linearIndependent_iff.1 hv t ht i
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective f hker
  refine ⟨g, fun i => ?_⟩
  have := congrArg (fun φ => φ (Pi.single i 1)) hg
  simpa [f, Fintype.linearCombination_apply_single] using this

theorem eq_mul_of_castHom_eq_zero {p q : ℕ} [NeZero q] (hpq : p ∣ q) {x : ZMod q}
    (hx : ZMod.castHom hpq (ZMod p) x = 0) : ∃ y : ZMod q, x = p * y := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at hx
  obtain ⟨m, hm⟩ := hx
  refine ⟨m, ?_⟩
  rw [← ZMod.natCast_zmod_val x, hm]
  push_cast
  ring

theorem eq_sum_single_smul {K : Type*} [Semiring K] {n : ℕ} (u : Fin n → K) :
    u = ∑ j, u j • Pi.single j (1 : K) := by
  funext k
  simp [Finset.sum_apply, Pi.single_apply]

theorem hasLeftInverse_of_linearIndependent {p q e n r : ℕ} [hp : Fact p.Prime] [NeZero q]
    (hq : q = p ^ e) (hpq : p ∣ q) {y : Fin r → Fin n → ZMod q}
    (hy : LinearIndependent (ZMod p) fun i j => ZMod.castHom hpq (ZMod p) (y i j)) :
    HasLeftInverse y := by
  set red := ZMod.castHom hpq (ZMod p) with hred
  obtain ⟨g, hg⟩ := exists_left_inverse_of_linearIndependent hy
  have hlift : ∀ x : ZMod p, red ((x.val : ℕ) : ZMod q) = x := fun x => by
    rw [map_natCast, ZMod.natCast_zmod_val]
  let b : Matrix (Fin r) (Fin n) (ZMod q) := fun k j => ((g (Pi.single j 1) k).val : ZMod q)
  let B := Matrix.mulVecLin b
  let f := Fintype.linearCombination (ZMod q) y
  let N : Module.End (ZMod q) (Fin r → ZMod q) := B ∘ₗ f
  have hgexp : ∀ (u : Fin n → ZMod p) k, g u k = ∑ j, u j * g (Pi.single j 1) k := by
    intro u k
    conv_lhs => rw [eq_sum_single_smul u]
    simp [map_sum, map_smul, Finset.sum_apply]
  have hNred : ∀ t k, red (N t k) = red (t k) := by
    intro t k
    have h1 : N t k = ∑ j, b k j * ∑ i, t i * y i j := by
      simp [N, B, f, Matrix.mulVec, dotProduct, Fintype.linearCombination_apply,
          Finset.sum_apply]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [h1, map_sum]
    simp only [map_mul, map_sum, b, hlift]
    have h2 : ∀ i, g (fun j => red (y i j)) k = if i = k then 1 else 0 := fun i => by
      rw [hg i, Pi.single_apply]
      simp [eq_comm]
    calc ∑ j, g (Pi.single j 1) k * ∑ i, red (t i) * red (y i j)
        = ∑ i, red (t i) * ∑ j, red (y i j) * g (Pi.single j 1) k := by
          simp only [Finset.mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
          ring
      _ = ∑ i, red (t i) * (if i = k then 1 else 0) := by
          refine sum_congr rfl fun i _ => ?_
          rw [← h2 i, hgexp]
      _ = red (t k) := by simp
  have hD : ∀ t, ∃ w, (N - 1) t = p • w := by
    intro t
    have : ∀ k, ∃ w : ZMod q, (N - 1) t k = p * w := fun k =>
      eq_mul_of_castHom_eq_zero hpq (by
        rw [LinearMap.sub_apply, one_apply_eq_self, Pi.sub_apply, ← hred, map_sub, hNred,
          sub_self])
    choose w hw using this
    exact ⟨w, funext fun k => by rw [hw k, Pi.smul_apply, nsmul_eq_mul]⟩
  have hDk : ∀ k t, ∃ w, ((N - 1) ^ k) t = p ^ k • w := by
    intro k
    induction k with
    | zero => exact fun t => ⟨t, by simp⟩
    | succ k ih =>
      intro t
      obtain ⟨w, hw⟩ := ih t
      obtain ⟨w', hw'⟩ := hD w
      refine ⟨w', ?_⟩
      rw [pow_succ', mul_apply_eq_comp, hw, map_nsmul, hw', smul_smul, ← pow_succ]
  have hnil : IsNilpotent (N - 1) := by
    refine ⟨e, LinearMap.ext fun t => ?_⟩
    obtain ⟨w, hw⟩ := hDk e t
    rw [hw, ← hq]
    funext k
    simp [nsmul_eq_mul]
  have hN : IsUnit N := by
    have := hnil.isUnit_one_add
    rwa [add_sub_cancel] at this
  refine ⟨(↑(hN.unit⁻¹) : Module.End (ZMod q) (Fin r → ZMod q)) ∘ₗ B, fun i => ?_⟩
  have hBy : B (y i) = N (Pi.single i 1) := by
    simp [N, f, Fintype.linearCombination_apply_single]
  rw [LinearMap.comp_apply, hBy]
  have hinv : ((↑(hN.unit⁻¹) : Module.End (ZMod q) (Fin r → ZMod q)) * N) (Pi.single i 1) =
      Pi.single i 1 := by
    have h := Units.inv_mul hN.unit
    rw [IsUnit.unit_spec] at h
    rw [h, one_apply_eq_self]
  rwa [mul_apply_eq_comp] at hinv

theorem expect_not_hasLeftInverse_le {p q e n r : ℕ} [Fact p.Prime] [NeZero q] (hq : q = p ^ e)
    (he : 1 ≤ e) :
    𝔼 y : Fin r → Fin n → ZMod q, (if HasLeftInverse y then (0 : ℝ) else 1) ≤
      r * p ^ r / p ^ n := by
  have hpq : p ∣ q := by
    rw [hq]
    exact dvd_pow_self p (by omega)
  let red : (Fin r → Fin n → ZMod q) →+ (Fin r → Fin n → ZMod p) :=
    { toFun := fun y i j => ZMod.castHom hpq (ZMod p) (y i j)
      map_zero' := by funext i j; exact map_zero _
      map_add' := fun y y' => by funext i j; exact map_add _ _ _ }
  have hsurj : Function.Surjective red := fun v =>
    ⟨fun i j => ((v i j).val : ZMod q), funext fun i => funext fun j => by
      change ZMod.castHom hpq (ZMod p) _ = _
      rw [map_natCast, ZMod.natCast_zmod_val]⟩
  calc 𝔼 y : Fin r → Fin n → ZMod q, (if HasLeftInverse y then (0 : ℝ) else 1)
      ≤ 𝔼 y : Fin r → Fin n → ZMod q,
          (if LinearIndependent (ZMod p) (red y) then (0 : ℝ) else 1) :=
        Finset.expect_le_expect fun y _ => by
          by_cases hli : LinearIndependent (ZMod p) (red y)
          · simp only [hasLeftInverse_of_linearIndependent hq hpq hli, ↓reduceIte]
            simp [hli]
          · simp only [hli, ↓reduceIte]
            split_ifs <;> norm_num
    _ = 𝔼 v : Fin r → Fin n → ZMod p,
          (if LinearIndependent (ZMod p) v then (0 : ℝ) else 1) :=
        expect_comp_surjective red hsurj (fun v => if LinearIndependent (ZMod p) v then 0 else 1)
    _ ≤ r * p ^ r / p ^ n := expect_not_linearIndependent_le p n r

end B0057
