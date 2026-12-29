module

public import B0057.Equidistribution
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

@[expose] public section

namespace B0182

open Finset B0057
open scoped Classical BigOperators

def basisFamily (q M n : ℕ) : Fin M → Fin n → ZMod q :=
  fun i j => if (j : ℕ) = (i : ℕ) then 1 else 0

variable {p : ℕ} [hp : Fact p.Prime]

theorem linearIndependent_basisFamily {M n : ℕ} (h : M ≤ n) :
    LinearIndependent (ZMod p) (basisFamily p M n) := by
  have e : basisFamily p M n = (Pi.basisFun (ZMod p) (Fin n)) ∘ Fin.castLE h := by
    funext i j
    simp only [basisFamily, Function.comp, Pi.basisFun_apply, Pi.single_apply, Fin.ext_iff,
      Fin.val_castLE]
  rw [e]
  exact (Pi.basisFun (ZMod p) (Fin n)).linearIndependent.comp _ (Fin.castLE_injective h)

theorem expect_fin_snoc {G M : Type*} [Fintype G] [AddCommMonoid M] [Module ℚ≥0 M] (r : ℕ)
    (f : (Fin (r + 1) → G) → M) :
    𝔼 w, f w = 𝔼 w' : Fin r → G, 𝔼 x, f (Fin.snoc w' x) := by
  rw [← Fintype.expect_equiv (Fin.snocEquiv fun _ => G) (fun z => f (Fin.snoc z.2 z.1)) f
    (fun _ => rfl), expect_prod_type, Finset.expect_comm]

theorem expect_mem_span_le {n : ℕ} {r : ℕ} (v : Fin r → Fin n → ZMod p) :
    𝔼 x : Fin n → ZMod p,
        (if x ∈ Submodule.span (ZMod p) (Set.range v) then (1 : ℝ) else 0) ≤
      (p : ℝ) ^ r / (p : ℝ) ^ n := by
  classical
  set S := Submodule.span (ZMod p) (Set.range v) with hS
  have hcard : Fintype.card S ≤ p ^ r := by
    rw [Module.card_eq_pow_finrank (K := ZMod p) (V := S), ZMod.card]
    exact Nat.pow_le_pow_right hp.out.pos ((finrank_range_le_card v).trans_eq
      (Fintype.card_fin r))
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    Finset.sum_boole]
  push_cast
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have : (univ.filter fun x => x ∈ S).card = Fintype.card S := by
    rw [Fintype.card_subtype]
  rw [this]
  exact_mod_cast hcard

theorem expect_not_linearIndependent_append_le {M n : ℕ} (hMn : M ≤ n) (r : ℕ) :
    𝔼 w : Fin r → Fin n → ZMod p,
        (if LinearIndependent (ZMod p) (Fin.append (basisFamily p M n) w) then (0 : ℝ) else 1) ≤
      r * (p : ℝ) ^ (M + r) / (p : ℝ) ^ n := by
  induction r with
  | zero =>
    have hli : ∀ w : Fin 0 → Fin n → ZMod p,
        LinearIndependent (ZMod p) (Fin.append (basisFamily p M n) w) := by
      intro w
      have e : Fin.append (basisFamily p M n) w = basisFamily p M n :=
        funext fun i => Fin.append_left (basisFamily p M n) w i
      rw [e]
      exact linearIndependent_basisFamily hMn
    simp [hli]
  | succ r ih =>
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_lt.le
    rw [expect_fin_snoc]
    have step : ∀ w' : Fin r → Fin n → ZMod p, 𝔼 x : Fin n → ZMod p,
        (if LinearIndependent (ZMod p) (Fin.append (basisFamily p M n) (Fin.snoc w' x))
          then (0 : ℝ) else 1) ≤
        (if LinearIndependent (ZMod p) (Fin.append (basisFamily p M n) w') then (0 : ℝ) else 1) +
          (p : ℝ) ^ (M + r) / (p : ℝ) ^ n := by
      intro w'
      have hpt : ∀ x : Fin n → ZMod p,
          (if LinearIndependent (ZMod p) (Fin.append (basisFamily p M n) (Fin.snoc w' x))
            then (0 : ℝ) else 1) ≤
          (if LinearIndependent (ZMod p) (Fin.append (basisFamily p M n) w') then (0 : ℝ) else 1) +
            (if x ∈ Submodule.span (ZMod p) (Set.range (Fin.append (basisFamily p M n) w'))
              then (1 : ℝ) else 0) := by
        intro x
        by_cases h1 : LinearIndependent (ZMod p) (Fin.append (basisFamily p M n) w')
        · by_cases h2 : x ∈ Submodule.span (ZMod p) (Set.range (Fin.append (basisFamily p M n) w'))
          · simp only [h1, h2, ↓reduceIte]
            split_ifs <;> norm_num
          · have h3 : LinearIndependent (ZMod p)
                (Fin.append (basisFamily p M n) (Fin.snoc w' x)) := by
              rw [Fin.append_snoc]
              exact linearIndependent_finSnoc.2 ⟨h1, h2⟩
            simp only [h3, h1, h2, ↓reduceIte]
            norm_num
        · simp only [h1, ↓reduceIte]
          split_ifs <;> norm_num
      calc _ ≤ 𝔼 x : Fin n → ZMod p,
            ((if LinearIndependent (ZMod p) (Fin.append (basisFamily p M n) w')
              then (0 : ℝ) else 1) +
            (if x ∈ Submodule.span (ZMod p) (Set.range (Fin.append (basisFamily p M n) w'))
              then (1 : ℝ) else 0)) := Finset.expect_le_expect fun x _ => hpt x
        _ = _ + 𝔼 x : Fin n → ZMod p,
            (if x ∈ Submodule.span (ZMod p) (Set.range (Fin.append (basisFamily p M n) w'))
              then (1 : ℝ) else 0) := by
            rw [Finset.expect_add_distrib, Fintype.expect_const]
        _ ≤ _ := by linarith [expect_mem_span_le (Fin.append (basisFamily p M n) w')]
    calc _ ≤ 𝔼 w' : Fin r → Fin n → ZMod p,
          ((if LinearIndependent (ZMod p) (Fin.append (basisFamily p M n) w')
            then (0 : ℝ) else 1) + (p : ℝ) ^ (M + r) / (p : ℝ) ^ n) :=
          Finset.expect_le_expect fun w' _ => step w'
      _ = _ + (p : ℝ) ^ (M + r) / (p : ℝ) ^ n := by
          rw [Finset.expect_add_distrib, Fintype.expect_const]
      _ ≤ r * (p : ℝ) ^ (M + r) / (p : ℝ) ^ n + (p : ℝ) ^ (M + r) / (p : ℝ) ^ n :=
          by linarith [ih]
      _ ≤ ((r + 1 : ℕ) : ℝ) * (p : ℝ) ^ (M + (r + 1)) / (p : ℝ) ^ n := by
          have hpow : (p : ℝ) ^ (M + r) ≤ (p : ℝ) ^ (M + (r + 1)) :=
            pow_le_pow_right₀ hp1 (by omega)
          have hpn : (0 : ℝ) < (p : ℝ) ^ n := by positivity
          rw [← add_div, div_le_div_iff_of_pos_right hpn]
          push_cast
          nlinarith [mul_le_mul_of_nonneg_left hpow (show (0 : ℝ) ≤ r + 1 by positivity)]

theorem expect_not_hasLeftInverse_basisFamily_le {q e M n s : ℕ} [NeZero q] (hq : q = p ^ e)
    (he : 1 ≤ e) (hMn : M ≤ n) :
    𝔼 c : Fin (s + 1) → Fin n → ZMod q, 𝔼 c' : Fin (s + 1) → Fin n → ZMod q,
        (if HasLeftInverse (Fin.append (basisFamily q M n) (Fin.append c c'))
          then (0 : ℝ) else 1) ≤
      ((s + 1 + (s + 1) : ℕ) : ℝ) * (p : ℝ) ^ (M + (s + 1 + (s + 1))) / (p : ℝ) ^ n := by
  have hpq : p ∣ q := by
    rw [hq]
    exact dvd_pow_self p (by omega)
  set r := s + 1 + (s + 1)
  let red : (Fin r → Fin n → ZMod q) →+ (Fin r → Fin n → ZMod p) :=
    { toFun := fun y i j => ZMod.castHom hpq (ZMod p) (y i j)
      map_zero' := by funext i j; exact map_zero _
      map_add' := fun y y' => by funext i j; exact map_add _ _ _ }
  have hsurj : Function.Surjective red := fun v =>
    ⟨fun i j => ((v i j).val : ZMod q), funext fun i => funext fun j => by
      change ZMod.castHom hpq (ZMod p) _ = _
      rw [map_natCast, ZMod.natCast_zmod_val]⟩
  have hbasis : (fun i j => ZMod.castHom hpq (ZMod p) (basisFamily q M n i j)) =
      basisFamily p M n := by
    funext i j
    simp only [basisFamily]
    split_ifs
    · exact map_one _
    · exact map_zero _
  refine le_trans (le_of_eq (AffineInvariantFamily.expect_append_eq
    (fun w : Fin r → Fin n → ZMod q =>
    if HasLeftInverse (Fin.append (basisFamily q M n) w) then (0 : ℝ) else 1))) ?_
  calc 𝔼 w : Fin r → Fin n → ZMod q,
        (if HasLeftInverse (Fin.append (basisFamily q M n) w) then (0 : ℝ) else 1)
      ≤ 𝔼 w : Fin r → Fin n → ZMod q,
          (if LinearIndependent (ZMod p) (Fin.append (basisFamily p M n) (red w))
            then (0 : ℝ) else 1) := by
        refine Finset.expect_le_expect fun w _ => ?_
        by_cases hli : LinearIndependent (ZMod p) (Fin.append (basisFamily p M n) (red w))
        · have hy : LinearIndependent (ZMod p) fun i j =>
              ZMod.castHom hpq (ZMod p) (Fin.append (basisFamily q M n) w i j) := by
            convert hli using 1
            funext i
            refine Fin.addCases (fun i => ?_) (fun i => ?_) i
            · simp only [Fin.append_left]
              exact congrFun hbasis i
            · simp only [Fin.append_right]
              rfl
          simp only [hasLeftInverse_of_linearIndependent hq hpq hy, ↓reduceIte, hli]
          norm_num
        · simp only [hli, ↓reduceIte]
          split_ifs <;> norm_num
    _ = 𝔼 v : Fin r → Fin n → ZMod p,
          (if LinearIndependent (ZMod p) (Fin.append (basisFamily p M n) v)
            then (0 : ℝ) else 1) :=
        expect_comp_surjective red hsurj
          (fun v => if LinearIndependent (ZMod p) (Fin.append (basisFamily p M n) v) then 0 else 1)
    _ ≤ _ := expect_not_linearIndependent_append_le hMn r

end B0182
