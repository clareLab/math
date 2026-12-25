module

public import B0107.RatioBound
public import B0107.SideInformation
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

universe u

namespace B0107

open Finset

variable {k : ℕ}

def kernelVector (y : Point k) (ε : Point k → ZMod 2) : Message k (ZMod 2) :=
  fun x i => Function.update ε y 1 x * agreementProduct x y i

theorem encoder_add_step_ne {A : Type*} (E : Message k (ZMod 2) → A) (hE : Decodable E)
    (z : Message k (ZMod 2)) (y : Point k) (ε : Point k → ZMod 2) :
    E (z + kernelVector y ε) ≠ E z := by
  obtain ⟨D, hD⟩ := hE
  intro h
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have hS : sideInformation y (z + kernelVector y ε) = sideInformation y z :=
    sideInformation_add y z (kernelVector y ε) (Function.update ε y 1) fun x i => by
      rcases agreementProduct_eq_zero_or_one x y i with h' | h' <;> simp [kernelVector, h', h01]
  have h1 := hD y (z + kernelVector y ε)
  rw [hS, h, hD y z] at h1
  have h2 : (z + kernelVector y ε) y 0 = z y 0 + 1 := by simp [kernelVector, agreementProduct_self]
  rw [h2] at h1
  exact absurd (add_left_cancel (h1.symm.trans (add_zero _).symm)) (by decide)

def rowValue (ℓ : Point k × Coordinate k → ZMod 2) (y x : Point k) : ZMod 2 :=
  ∑ i, ℓ (x, i) * agreementProduct x y i

def indicatorRows (ℓ : Point k × Coordinate k → ZMod 2) : Finset (Point k) :=
  univ.filter fun y => rowValue ℓ y y = 1 ∧ ∀ x, x ≠ y → rowValue ℓ y x = 0

theorem character_step (ℓ : Point k × Coordinate k → ZMod 2) (y : Point k)
    (ε : Point k → ZMod 2) :
    character ℓ (Function.uncurry (kernelVector y ε)) =
      ∏ x, signCharacter (Function.update ε y 1 x * rowValue ℓ y x) := by
  rw [character, ← signCharacter_sum]
  congr 1
  simp only [pairing, Fintype.sum_prod_type, Function.uncurry_apply_pair, kernelVector, rowValue,
    mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun i _ => by ring

theorem sum_character_step (ℓ : Point k × Coordinate k → ZMod 2) (y : Point k) :
    ∑ ε : Point k → ZMod 2, character ℓ (Function.uncurry (kernelVector y ε)) =
      ∏ x, ∑ c : ZMod 2, signCharacter ((if x = y then 1 else c) * rowValue ℓ y x) := by
  rw [Fintype.prod_sum (fun x c => signCharacter ((if x = y then 1 else c) * rowValue ℓ y x))]
  refine sum_congr rfl fun ε _ => ?_
  rw [character_step]
  refine prod_congr rfl fun x _ => ?_
  rw [Function.update_apply]

theorem signCharacter_eq_one_or (a : ZMod 2) : signCharacter a = 1 ∨ signCharacter a = -1 := by
  unfold signCharacter
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem abs_sum_signCharacter_le (t : ZMod 2 → ZMod 2) : |∑ c, signCharacter (t c)| ≤ 2 := by
  rw [sum_zmod_two, abs_le]
  rcases signCharacter_eq_one_or (t 0) with h | h <;>
    rcases signCharacter_eq_one_or (t 1) with h' | h' <;> rw [h, h'] <;> norm_num

theorem row_lower_bound (ℓ : Point k × Coordinate k → ZMod 2) (y : Point k) :
    -(2 : ℝ) ^ Fintype.card (Point k) * (if y ∈ indicatorRows ℓ then 1 else 0) ≤
      ∏ x, ∑ c : ZMod 2, signCharacter ((if x = y then 1 else c) * rowValue ℓ y x) := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  by_cases hy : y ∈ indicatorRows ℓ
  · simp only [hy, ↓reduceIte, mul_one]
    have habs : |∏ x, ∑ c : ZMod 2, signCharacter ((if x = y then 1 else c) * rowValue ℓ y x)|
        ≤ 2 ^ Fintype.card (Point k) := by
      rw [abs_prod]
      calc _ ≤ ∏ _x : Point k, (2 : ℝ) :=
            prod_le_prod₀ (fun _ _ => abs_nonneg _) fun x _ => abs_sum_signCharacter_le _
        _ = 2 ^ Fintype.card (Point k) := by rw [prod_const, card_univ]
    exact (abs_le.1 habs).1
  · simp only [hy, ↓reduceIte, mul_zero]
    simp only [indicatorRows, mem_filter, mem_univ, true_and] at hy
    by_cases hyy : rowValue ℓ y y = 1
    · obtain ⟨x, hx2⟩ := not_forall.1 fun hall => hy ⟨hyy, hall⟩
      have hxy : x ≠ y := fun h => hx2 fun h' => absurd h h'
      have hx : rowValue ℓ y x ≠ 0 := fun h => hx2 fun _ => h
      have hx1 := zmod_two_eq_one_of_ne_zero hx
      refine le_of_eq (prod_eq_zero (mem_univ x) ?_).symm
      rw [sum_zmod_two]
      norm_num [hxy, hx1, signCharacter, h10]
    · have h0 : rowValue ℓ y y = 0 := (zmod_two_eq_zero_or_one _).resolve_right hyy
      refine prod_nonneg fun x _ => ?_
      rw [sum_zmod_two]
      by_cases hxy : x = y
      · subst hxy
        norm_num [h0, signCharacter]
      · rcases zmod_two_eq_zero_or_one (rowValue ℓ y x) with h | h <;>
          norm_num [hxy, h, signCharacter, h10]

theorem card_indicatorRows_le (ℓ : Point k × Coordinate k → ZMod 2) :
    (indicatorRows ℓ).card ≤ (2 * k + 1) * 2 ^ k := by
  classical
  let B : Matrix (Coordinate k × (Fin k → ZMod 2)) (indicatorRows ℓ) (ZMod 2) :=
    Matrix.of fun p x => if oddOffsetRestriction p.1 x.1 = p.2 then ℓ (x.1, p.1) else 0
  have hinj : Function.Injective B.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have hu' : B.mulVec u = 0 := by simpa using hu
    funext y
    have hrow : ∀ x : indicatorRows ℓ, rowValue ℓ y.1 x.1 = if x = y then 1 else 0 := by
      intro x
      have hy := (mem_filter.1 y.2).2
      by_cases hxy : x = y
      · subst hxy
        simpa using hy.1
      · simp only [hxy, ↓reduceIte]
        exact hy.2 x.1 fun h => hxy (Subtype.ext h)
    have h1 : u y = ∑ x : indicatorRows ℓ, rowValue ℓ y.1 x.1 * u x := by
      simp [hrow]
    have h2 : ∑ x : indicatorRows ℓ, rowValue ℓ y.1 x.1 * u x =
        ∑ i, (B.mulVec u) (i, oddOffsetRestriction i y.1) := by
      simp only [rowValue, Matrix.mulVec, dotProduct, B, Matrix.of_apply, sum_mul]
      refine sum_comm.trans (sum_congr rfl fun i _ => sum_congr rfl fun x _ => ?_)
      rw [agreementProduct_eq]
      split_ifs <;> ring
    rw [h1, h2, hu']
    simp
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fun, ZMod.card,
    Fintype.card_coe, Fintype.card_fin] using h

theorem spectrum_lower_bound (ℓ : Point k × Coordinate k → ZMod 2) :
    -((2 : ℝ) ^ Fintype.card (Point k) * ((2 * k + 1) * 2 ^ k)) ≤
      ∑ τ : Point k × (Point k → ZMod 2),
        character ℓ (Function.uncurry (kernelVector τ.1 τ.2)) := by
  rw [Fintype.sum_prod_type]
  simp only [sum_character_step]
  have hcard : ∑ y, (if y ∈ indicatorRows ℓ then (1 : ℝ) else 0) = (indicatorRows ℓ).card := by
    rw [sum_boole, filter_mem_eq_inter, univ_inter]
  have hle : ((indicatorRows ℓ).card : ℝ) ≤ (2 * k + 1) * 2 ^ k := by
    exact_mod_cast card_indicatorRows_le ℓ
  calc -((2 : ℝ) ^ Fintype.card (Point k) * ((2 * k + 1) * 2 ^ k))
      ≤ -((2 : ℝ) ^ Fintype.card (Point k) * (indicatorRows ℓ).card) :=
        neg_le_neg (mul_le_mul_of_nonneg_left hle (by positivity))
    _ = ∑ y, -(2 : ℝ) ^ Fintype.card (Point k) * (if y ∈ indicatorRows ℓ then 1 else 0) := by
        rw [← mul_sum, hcard]
        ring
    _ ≤ _ := sum_le_sum fun y _ => row_lower_bound ℓ y

theorem code_lower_bound {A : Type*} [Fintype A] (E : Message k (ZMod 2) → A)
    (hE : Decodable E) : 2 ^ (k + 1) + (2 * k + 1) ≤ (2 * k + 1) * Fintype.card A := by
  classical
  set c : ℝ := 2 ^ Fintype.card (Point k) * ((2 * k + 1) * 2 ^ k) with hc
  set N : ℝ := 2 ^ Fintype.card (Point k × Coordinate k) with hN
  set T : ℝ := (Fintype.card (Point k × (Point k → ZMod 2)) : ℝ) with hT
  let g : Point k × (Point k → ZMod 2) → Point k × Coordinate k → ZMod 2 :=
    fun τ => Function.uncurry (kernelVector τ.1 τ.2)
  have hfibre : ∀ a : A, ((univ.filter fun w : Point k × Coordinate k → ZMod 2 =>
      E (Function.curry w) = a).card : ℝ) * (T + c) ≤ c * N := by
    intro a
    refine card_mul_le_of_independent g c (by rw [hc]; positivity)
      (fun ℓ _ => spectrum_lower_bound ℓ) _ ?_
    intro w hw τ hτ
    simp only [mem_filter, mem_univ, true_and] at hw hτ
    have hcurry : Function.curry (w + g τ) = Function.curry w + kernelVector τ.1 τ.2 := rfl
    rw [hcurry] at hτ
    exact encoder_add_step_ne E hE (Function.curry w) τ.1 τ.2 (hτ.trans hw.symm)
  have hsum : ∑ a : A, ((univ.filter fun w : Point k × Coordinate k → ZMod 2 =>
      E (Function.curry w) = a).card : ℝ) = N := by
    have h := card_eq_sum_card_fiberwise
      (f := fun w : Point k × Coordinate k → ZMod 2 => E (Function.curry w))
      (s := univ) (t := univ) (fun _ _ => by simp)
    rw [card_univ, Fintype.card_fun, ZMod.card] at h
    rw [hN]
    exact_mod_cast h.symm
  have htotal : N * (T + c) ≤ N * (Fintype.card A * c) := by
    calc N * (T + c) = ∑ a : A, ((univ.filter fun w : Point k × Coordinate k → ZMod 2 =>
          E (Function.curry w) = a).card : ℝ) * (T + c) := by rw [← hsum, sum_mul]
      _ ≤ ∑ _a : A, c * N := sum_le_sum fun a _ => hfibre a
      _ = N * (Fintype.card A * c) := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        ring
  have h1 := le_of_mul_le_mul_left htotal (by rw [hN]; positivity)
  have hT' : T = Fintype.card (Point k) * 2 ^ Fintype.card (Point k) := by
    rw [hT, Fintype.card_prod, Fintype.card_fun (α := Point k) (β := ZMod 2), ZMod.card 2]
    push_cast
    ring
  have hm : (Fintype.card (Point k) : ℝ) = 2 ^ k * 2 ^ (k + 1) := by
    simp only [Fintype.card_fun, ZMod.card]
    push_cast
    rw [← pow_add]
    congr 1
    ring
  rw [hT', hm, hc] at h1
  have key : ((2 : ℝ) ^ Fintype.card (Point k) * 2 ^ k) * (2 ^ (k + 1) + (2 * k + 1)) ≤
      ((2 : ℝ) ^ Fintype.card (Point k) * 2 ^ k) * ((2 * k + 1) * Fintype.card A) := by
    linarith
  have := le_of_mul_le_mul_left key (by positivity)
  exact_mod_cast this

theorem code_lower_bound_bits (k ℓ : ℕ) (E : Message k (ZMod 2) → Fin ℓ → ZMod 2)
    (hE : Decodable E) :
    Real.logb 2 (1 + 2 ^ (k + 1) / (2 * k + 1)) ≤ ℓ ∧
      (k + 1 : ℝ) - Real.logb 2 (2 * k + 1) < ℓ := by
  have h := code_lower_bound E hE
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin] at h
  have hd : (0 : ℝ) < 2 * k + 1 := by positivity
  have hreal : (2 : ℝ) ^ (k + 1) + (2 * k + 1) ≤ (2 * k + 1) * 2 ^ ℓ := by exact_mod_cast h
  have hdiv : (2 : ℝ) ^ (k + 1) / (2 * k + 1) ≤ 2 ^ ℓ - 1 := by
    rw [div_le_iff₀ hd]
    linarith
  have hX : (0 : ℝ) < 2 ^ (k + 1) / (2 * k + 1) := by positivity
  have hlog : Real.logb 2 ((2 : ℝ) ^ ℓ) = ℓ := by
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  have hle : Real.logb 2 (1 + 2 ^ (k + 1) / (2 * k + 1)) ≤ ℓ := by
    rw [← hlog]
    exact Real.logb_le_logb_of_le one_lt_two (by linarith) (by linarith)
  refine ⟨hle, lt_of_lt_of_le ?_ hle⟩
  have hsub : Real.logb 2 (2 ^ (k + 1) / (2 * k + 1)) =
      (k + 1 : ℝ) - Real.logb 2 (2 * k + 1) := by
    rw [Real.logb_div (by positivity) hd.ne', Real.logb_pow, Real.logb_self_eq_one one_lt_two]
    push_cast
    ring
  rw [← hsub]
  exact Real.logb_lt_logb one_lt_two hX (by linarith)

theorem general_lower_bound : Statements.GeneralLowerBound.{u} :=
  ⟨fun _ _ _ E hE => code_lower_bound E hE, fun k ℓ E hE => (code_lower_bound_bits k ℓ E hE).1⟩

end B0107
