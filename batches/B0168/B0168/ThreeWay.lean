module

public import B0168.CoordinateSubspaces
public import B0168.Threshold
public import B0090.LowerBound
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace B0168

open Module Finset

variable {K : Type*} [Field K]

def uncurryThree (M : Type*) : (M → M → M → K) ≃ₗ[K] ((Fin 3 → M) → K) where
  toFun x u := x (u 0) (u 1) (u 2)
  invFun y a b c := y ![a, b, c]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv y := funext fun u => congrArg y (funext fun i => by fin_cases i <;> rfl)

theorem sum_fin_two_fun {M : Type*} [Fintype M] {β : Type*} [AddCommMonoid β]
    (F : (Fin 2 → M) → β) : ∑ u, F u = ∑ a, ∑ b, F ![a, b] := by
  rw [sum_pi_fin_succ]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_pi_fin_succ]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_unique]
  congr 1

theorem sum_fin_three_fun {M : Type*} [Fintype M] {β : Type*} [AddCommMonoid β]
    (F : (Fin 3 → M) → β) : ∑ u, F u = ∑ a, ∑ b, ∑ c, F ![a, b, c] := by
  rw [sum_pi_fin_succ]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_fin_two_fun]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  congr 1

theorem compressN_uncurryThree {M : Type*} [Fintype M] {p : Fin 3 → ℕ} (σ : Fin (p 0) → M)
    (A : ∀ i : Fin 2, Matrix (Fin (p i.succ)) M ℤ) (x : M → M → M → K) (j : ∀ i, Fin (p i)) :
    compressN (Int.castRingHom K) (M := fun _ => M) σ A (uncurryThree M x) j =
      B0090.compress (K := K) (p₁ := p 0) (p₂ := p 1) (p₃ := p 2) σ (A 0) (A 1) x (j 0) (j 1)
        (j 2) := by
  have hR : B0090.compress (K := K) (p₁ := p 0) (p₂ := p 1) (p₃ := p 2) σ (A 0) (A 1) x (j 0)
      (j 1) (j 2) = ∑ a, ∑ b, ((A 0 (j 1) a : ℤ) : K) * ((A 1 (j 2) b : ℤ) : K) *
        x (σ (j 0)) a b := rfl
  rw [hR, compressN_apply, tensorMapOver_apply, sum_fin_two_fun]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Fin.prod_univ_two]
  rfl

theorem tensorMapN_uncurryThree {M : Type*} [Fintype M] {p : Fin 3 → ℕ}
    (A : ∀ i, Matrix (Fin (p i)) M K) (x : M → M → M → K) (j : ∀ i, Fin (p i)) :
    tensorMapN A (uncurryThree M x) j =
      B0090.tensorMap (A 0) (A 1) (A 2) x (j 0) (j 1) (j 2) := by
  rw [tensorMapN_apply, sum_fin_three_fun, B0090.tensorMap_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  rw [Fin.prod_univ_three]
  rfl

theorem surjective_compress_of_compressN {M : Type*} [Fintype M] {p : Fin 3 → ℕ}
    {σ : Fin (p 0) → M} {A : ∀ i : Fin 2, Matrix (Fin (p i.succ)) M ℤ}
    {U : Submodule K (M → M → M → K)}
    (h : Function.Surjective ((compressN (Int.castRingHom K) (M := fun _ => M) σ A).comp
      (U.map (uncurryThree M).toLinearMap).subtype)) :
    Function.Surjective ((B0090.compress (K := K) (p₁ := p 0) (p₂ := p 1) (p₃ := p 2) σ (A 0)
      (A 1)).comp U.subtype) := by
  intro z
  obtain ⟨⟨y, hy⟩, hyz⟩ := h fun j => z (j 0) (j 1) (j 2)
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
  refine ⟨⟨x, hx⟩, funext fun i => funext fun j => funext fun k => ?_⟩
  have h1 := congrFun hyz (Fin.cons i (Fin.cons j (Fin.cons k finZeroElim)) : ∀ l, Fin (p l))
  exact (compressN_uncurryThree σ A x _).symm.trans h1

theorem threeWayCompressionThreshold :
    ∀ (K : Type) [Field K] [CharZero K] (M : Type) [Fintype M] (p₁ p₂ p₃ : ℕ)
      (U : Submodule K (M → M → M → K)),
      Fintype.card M ^ 3 < finrank K U +
        (Fintype.card M + 1 - p₁) * (Fintype.card M + 1 - p₂) * (Fintype.card M + 1 - p₃) →
      ∃ (σ : Fin p₁ → M) (B : Matrix (Fin p₂) M ℤ) (C : Matrix (Fin p₃) M ℤ),
        Function.Injective σ ∧
          Function.Surjective ((B0090.compress (K := K) σ B C).comp U.subtype) := by
  intro K _ _ M _ p₁ p₂ p₃ U h
  rw [pow_succ, pow_two] at h
  obtain ⟨σ, A, hσ, hs⟩ := compressionThreshold K 2 (fun _ => M) ![p₁, p₂, p₃]
    (U.map (uncurryThree M).toLinearMap) (by
      rw [LinearEquiv.finrank_map_eq, Fin.prod_univ_three, Fin.prod_univ_three]
      exact h)
  exact ⟨σ, A 0, A 1, hσ, surjective_compress_of_compressN hs⟩

theorem threeWayDyadicBoxCompression :
    ∀ (K : Type) [Field K] [CharZero K] (t : ℕ) (M : Type) [Fintype M], Fintype.card M ≤ 2 ^ t →
      ∀ U : Submodule K (M → M → M → K), 0 < finrank K U →
      ∃ a b c : ℕ, a ≤ t ∧ b ≤ t ∧ c ≤ t ∧
        ∃ (σ : Fin (2 ^ a) → M) (B : Matrix (Fin (2 ^ b)) M ℤ) (C : Matrix (Fin (2 ^ c)) M ℤ),
          Function.Injective σ ∧ finrank K U ≤ 2 * (t + 1) ^ 2 * 2 ^ (a + b + c) ∧
          Function.Surjective ((B0090.compress (K := K) σ B C).comp U.subtype) := by
  intro K _ _ t M _ hM U hU
  obtain ⟨a, hat, σ, A, hσ, hd, hs⟩ := dyadicBoxCompression K t 2 (fun _ => M) (fun _ => hM)
    (U.map (uncurryThree M).toLinearMap) (by rw [LinearEquiv.finrank_map_eq]; exact hU)
  rw [LinearEquiv.finrank_map_eq, Fin.sum_univ_three] at hd
  exact ⟨a 0, a 1, a 2, hat 0, hat 1, hat 2, σ, A 0, A 1, hσ, hd,
    surjective_compress_of_compressN hs⟩

theorem threeWayProductSupportLowerBound :
    ∀ (K : Type) [Field K] (t : ℕ),
      ∃ U : Submodule K (Fin (2 ^ t) → Fin (2 ^ t) → Fin (2 ^ t) → K),
        (U : Set (Fin (2 ^ t) → Fin (2 ^ t) → Fin (2 ^ t) → K)) =
          {x | ∀ u v w : Fin (2 ^ t), 2 ^ t < ((u : ℕ) + 1) * ((v : ℕ) + 1) * ((w : ℕ) + 1) →
            x u v w = 0} ∧
        (t - 1) * (t - 2) * 2 ^ t ≤ 16 * finrank K U ∧
        ∀ (p₁ p₂ p₃ : ℕ) (A : Matrix (Fin p₁) (Fin (2 ^ t)) K) (B : Matrix (Fin p₂) (Fin (2 ^ t)) K)
          (C : Matrix (Fin p₃) (Fin (2 ^ t)) K),
          Function.Surjective ((B0090.tensorMap A B C).comp U.subtype) → p₁ * p₂ * p₃ ≤ 2 ^ t := by
  intro K _ t
  obtain ⟨U, hU, hd, hs⟩ := productSupportLowerBound K t 2
  replace hd := choose_pred_mul_le hd
  have hfin : finrank K (U.comap (uncurryThree (Fin (2 ^ t))).toLinearMap) = finrank K U := by
    rw [Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]
  refine ⟨U.comap (uncurryThree (Fin (2 ^ t))).toLinearMap, ?_, ?_,
    fun p₁ p₂ p₃ A B C h => ?_⟩
  · ext x
    rw [SetLike.mem_coe, Submodule.mem_comap, ← SetLike.mem_coe, hU, Set.mem_ofPred_eq,
      Set.mem_ofPred_eq]
    constructor
    · intro hx u v w huvw
      exact hx ![u, v, w] (by rw [Fin.prod_univ_three]; exact huvw)
    · intro hx u hu
      rw [Fin.prod_univ_three] at hu
      exact hx (u 0) (u 1) (u 2) hu
  · have hc : (t - 1) * (t - 2) = 2 * (t - 1).choose 2 := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.two_dvd_mul_sub_one (t - 1))]
      congr 1
    have h8 : (2 : ℕ) ^ (2 + 1) = 8 := by norm_num
    rw [h8] at hd
    rw [hfin, hc]
    calc 2 * (t - 1).choose 2 * 2 ^ t = 2 * ((t - 1).choose 2 * 2 ^ t) := by ring
      _ ≤ 2 * (8 * finrank K U) := Nat.mul_le_mul_left 2 hd
      _ = 16 * finrank K U := by ring
  · let A' : ∀ i : Fin 3, Matrix (Fin (![p₁, p₂, p₃] i)) (Fin (2 ^ t)) K :=
      Fin.cons A (Fin.cons B (Fin.cons C finZeroElim))
    have hA : Function.Surjective ((tensorMapN A').comp U.subtype) := by
      intro z
      obtain ⟨⟨x, hx⟩, hxz⟩ := h fun i j k =>
        z (Fin.cons i (Fin.cons j (Fin.cons k finZeroElim)) : ∀ l, Fin (![p₁, p₂, p₃] l))
      refine ⟨⟨uncurryThree (Fin (2 ^ t)) x, hx⟩, funext fun J => ?_⟩
      have h1 := congrFun (congrFun (congrFun hxz (J 0)) (J 1)) (J 2)
      refine (tensorMapN_uncurryThree A' x J).trans (h1.trans (congrArg z ?_))
      funext l
      fin_cases l <;> rfl
    have h2 := hs ![p₁, p₂, p₃] A' hA
    rw [Fin.prod_univ_three] at h2
    exact h2

theorem cube_le_mul_add_sum_mul {q y₁ y₂ y₃ : ℕ} (h₁ : y₁ ≤ q) (h₂ : y₂ ≤ q) (h₃ : y₃ ≤ q) :
    q ^ 3 ≤ y₁ * y₂ * y₃ + (q - y₁ + (q - y₂) + (q - y₃)) * q ^ 2 := by
  obtain ⟨a, ha⟩ : ∃ a, q = y₁ + a := ⟨q - y₁, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, q = y₂ + b := ⟨q - y₂, by omega⟩
  obtain ⟨c, hc⟩ : ∃ c, q = y₃ + c := ⟨q - y₃, by omega⟩
  rw [show q - y₁ = a by omega, show q - y₂ = b by omega, show q - y₃ = c by omega]
  have key : y₁ * y₂ * y₃ + (a + b + c) * q ^ 2 = q ^ 3 + a * b * q + b * c * q + a * c * y₂ := by
    have ha' : (q : ℤ) = y₁ + a := by exact_mod_cast ha
    have hb' : (q : ℤ) = y₂ + b := by exact_mod_cast hb
    have hc' : (q : ℤ) = y₃ + c := by exact_mod_cast hc
    have h : ((y₁ * y₂ * y₃ + (a + b + c) * q ^ 2 : ℕ) : ℤ) =
        ((q ^ 3 + a * b * q + b * c * q + a * c * y₂ : ℕ) : ℤ) := by
      push_cast
      linear_combination (↑b * ↑q + ↑c * ↑y₂ - (q : ℤ) ^ 2) * ha' +
        (↑c * ↑q - ↑y₁ * (q : ℤ)) * hb' - (↑y₁ * (y₂ : ℤ)) * hc'
    exact_mod_cast h
  rw [key]
  exact le_add_right (le_add_right (le_add_right le_rfl))

theorem arrayCompression : B0090.Statements.ArrayCompression := by
  intro K _ _ M _ _ p₁ p₂ p₃ U hp₂ hp₃ hU
  rcases Nat.eq_zero_or_pos p₁ with h0 | hp₁
  · subst h0
    exact ⟨Fin.elim0, 0, 0, fun a => a.elim0, fun z => ⟨0, funext fun i => i.elim0⟩⟩
  refine threeWayCompressionThreshold K M p₁ p₂ p₃ U ?_
  have hq : 1 ≤ Fintype.card M := Fintype.card_pos
  set q := Fintype.card M
  have hq2 : q ≤ q ^ 2 := by nlinarith
  by_cases hbig : q + 1 < p₁ ∨ q + 1 < p₂ ∨ q + 1 < p₃
  · have hs : (q + 1) * q ^ 2 ≤ (p₁ - 1 + (p₂ - 1) + (p₃ - 1)) * q ^ 2 :=
      Nat.mul_le_mul_right _ (by omega)
    have he : (p₁ + p₂ + p₃ - 1) * q ^ 2 = (p₁ - 1 + (p₂ - 1) + (p₃ - 1)) * q ^ 2 + 2 * q ^ 2 := by
      rw [← add_mul]
      congr 1
      omega
    have h3 : (q + 1) * q ^ 2 = q ^ 3 + q ^ 2 := by ring
    omega
  · push Not at hbig
    obtain ⟨hb₁, hb₂, hb₃⟩ := hbig
    have key := cube_le_mul_add_sum_mul (show q + 1 - p₁ ≤ q by omega)
      (show q + 1 - p₂ ≤ q by omega) (show q + 1 - p₃ ≤ q by omega)
    rw [show q - (q + 1 - p₁) = p₁ - 1 by omega, show q - (q + 1 - p₂) = p₂ - 1 by omega,
      show q - (q + 1 - p₃) = p₃ - 1 by omega] at key
    have he : (p₁ + p₂ + p₃ - 1) * q ^ 2 = (p₁ - 1 + (p₂ - 1) + (p₃ - 1)) * q ^ 2 + 2 * q ^ 2 := by
      rw [← add_mul]
      congr 1
      omega
    omega

theorem dyadicBoxCompression_threeWay : B0090.Statements.DyadicBoxCompression := by
  intro K _ _ t M _ hM U hU
  obtain ⟨a, b, c, ha, hb, hc, σ, B, C, hσ, hd, hs⟩ := threeWayDyadicBoxCompression K t M hM U hU
  refine ⟨a, b, c, ha, hb, hc, σ, B, C, hσ, hd.trans ?_, hs⟩
  exact Nat.mul_le_mul_right _
    (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right (by omega) (by omega)))

end B0168
