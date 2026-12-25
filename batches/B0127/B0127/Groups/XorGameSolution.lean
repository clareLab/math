module

public import B0127.Groups.XorGame
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace B0127.Groups

open B0060 B0060.Statements HaltingGameValue

section Algebra

variable {R : Type*} [Ring R]

theorem sum_sgnOf_mul_sum {ι : Type*} [Fintype ι] (Q : ι → R)
    (hQ : ∀ α β, α ≠ β → Q α * Q β = 0) (hQ2 : ∀ α, Q α * Q α = Q α) (f g : ι → Bool) :
    (∑ α, sgnOf (f α) * Q α) * (∑ β, sgnOf (g β) * Q β) = ∑ α, sgnOf (f α ^^ g α) * Q α := by
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_eq_single α (fun β _ hβ => ?_) (fun h => absurd (Finset.mem_univ α) h)]
  · have h2 := hQ2 α
    cases f α <;> cases g α <;> simp [sgnOf, h2]
  · have h0 := hQ α β (Ne.symm hβ)
    cases f α <;> cases g β <;> simp [sgnOf, h0]

theorem mul_mul_mul_eq_zero_left {p₀ p₁ p₂ q : R} (h₁ : Commute q p₁) (h₂ : Commute q p₂)
    (h : p₀ * q = 0) : p₀ * p₁ * p₂ * q = 0 := by
  rw [mul_assoc (p₀ * p₁), ← h₂.eq, ← mul_assoc, mul_assoc p₀, ← h₁.eq, ← mul_assoc, h, zero_mul,
    zero_mul]

theorem mul_mul_mul_eq_zero_mid {p₀ p₁ p₂ q : R} (h₂ : Commute q p₂) (h : p₁ * q = 0) :
    p₀ * p₁ * p₂ * q = 0 := by
  rw [mul_assoc (p₀ * p₁), ← h₂.eq, ← mul_assoc, mul_assoc p₀, h, mul_zero, zero_mul]

theorem mul_mul_mul_eq_zero_right {p₀ p₁ p₂ q : R} (h : p₂ * q = 0) : p₀ * p₁ * p₂ * q = 0 := by
  rw [mul_assoc, h, mul_zero]

theorem mul_mul_mul_eq_zero_left' {p₀ p₁ p₂ q : R} (h : q * p₀ = 0) : q * (p₀ * p₁ * p₂) = 0 := by
  rw [← mul_assoc, ← mul_assoc, h, zero_mul, zero_mul]

theorem mul_mul_mul_eq_zero_mid' {p₀ p₁ p₂ q : R} (h₀ : Commute q p₀) (h : q * p₁ = 0) :
    q * (p₀ * p₁ * p₂) = 0 := by
  rw [← mul_assoc, ← mul_assoc, h₀.eq, mul_assoc p₀, h, mul_zero, zero_mul]

theorem mul_mul_mul_eq_zero_right' {p₀ p₁ p₂ q : R} (h₀ : Commute q p₀) (h₁ : Commute q p₁)
    (h : q * p₂ = 0) : q * (p₀ * p₁ * p₂) = 0 := by
  rw [← mul_assoc, ← mul_assoc, h₀.eq, mul_assoc p₀, h₁.eq, ← mul_assoc, mul_assoc (p₀ * p₁), h,
    mul_zero]

variable [Algebra ℂ R]

theorem halfProj_mul_halfProj_of_ne {Y : R} (hY : Y * Y = 1) {c d : Bool} (h : c ≠ d) :
    halfProj Y c * halfProj Y d = 0 := by
  have hs := halfProj_add Y
  cases c <;> cases d
  · exact absurd rfl h
  · rw [eq_sub_of_add_eq' hs, mul_sub, mul_one, halfProj_idem hY, sub_self]
  · rw [eq_sub_of_add_eq hs, mul_sub, mul_one, halfProj_idem hY, sub_self]
  · exact absurd rfl h

theorem sum_halfProj (Y : R) : ∑ b : Bool, halfProj Y b = 1 := by
  rw [Fintype.sum_bool, add_comm, halfProj_add]

end Algebra

def bitsEquiv : Fin 8 ≃ Bool × Bool × Bool where
  toFun a := (ansBit a 0, ansBit a 1, ansBit a 2)
  invFun b := ⟨b.1.toNat + 2 * b.2.1.toNat + 4 * b.2.2.toNat, by
    rcases b with ⟨_ | _, _ | _, _ | _⟩ <;> decide⟩
  left_inv a := by fin_cases a <;> rfl
  right_inv b := by rcases b with ⟨_ | _, _ | _, _ | _⟩ <;> rfl

section Realization

variable {𝒜 : Type*} [CStarAlgebra 𝒜] (m : ℕ) (T : List (ℕ × ℕ × ℕ × Bool)) (X : ℕ → 𝒜)

noncomputable def tripleProj (t : ℕ × ℕ × ℕ × Bool) (a : ℕ) : 𝒜 :=
  halfProj (X t.1) (ansBit a 0) * halfProj (X t.2.1) (ansBit a 1) *
    halfProj (X t.2.2.1) (ansBit a 2)

noncomputable def letterProj (x a : ℕ) : 𝒜 :=
  if a = 0 then halfProj (X x) false else if a = 1 then halfProj (X x) true else 0

noncomputable def gameProj (x a : ℕ) : 𝒜 :=
  if x < m then letterProj X x a
  else if x - m < T.length then tripleProj X (T.getI (x - m)) a
  else if a = 0 then 1 else 0

variable {X}

section Triple

variable (hsa : ∀ n, IsSelfAdjoint (X n)) (hsq : ∀ n, X n * X n = 1)
  {t : ℕ × ℕ × ℕ × Bool} (ht : CommutingTriple (X t.1) (X t.2.1) (X t.2.2.1) (sgnOf t.2.2.2))
include hsa hsq ht

theorem tripleProj_isStarProjection (a : ℕ) : IsStarProjection (tripleProj X t a) :=
  ((halfProj_proj (hsa _) (hsq _) _).mul (halfProj_proj (hsa _) (hsq _) _)
    (halfProj_commute_halfProj ht.ab _ _)).mul (halfProj_proj (hsa _) (hsq _) _)
    ((halfProj_commute_halfProj ht.ac _ _).mul_left (halfProj_commute_halfProj ht.bc _ _))

omit hsa hsq ht in
theorem sum_tripleProj : ∑ a : Fin 8, tripleProj X t a = 1 := by
  rw [Fintype.sum_equiv bitsEquiv (fun a : Fin 8 => tripleProj X t a)
    (fun b => halfProj (X t.1) b.1 * halfProj (X t.2.1) b.2.1 * halfProj (X t.2.2.1) b.2.2)
    (fun _ => rfl)]
  simp only [Fintype.sum_prod_type, ← Finset.mul_sum, sum_halfProj, mul_one]

omit hsa in
theorem tripleProj_eq_zero {a : ℕ}
    (ha : decide ((ansBit a 0 ^^ ansBit a 1 ^^ ansBit a 2) = t.2.2.2) = false) :
    tripleProj X t a = 0 := by
  have hc : ∀ k l : Fin 3, Commute (![X t.1, X t.2.1, X t.2.2.1] k)
      (![X t.1, X t.2.1, X t.2.2.1] l) := by
    intro k l
    fin_cases k <;> fin_cases l
    all_goals first
      | exact Commute.refl _ | exact ht.ab | exact ht.ac | exact ht.bc
      | exact ht.ab.symm | exact ht.ac.symm | exact ht.bc.symm
  have h := halfProj_prod_eq_zero ![X t.1, X t.2.1, X t.2.2.1] hc
    (fun k => by fin_cases k <;> exact hsq _) t.2.2.2 ht.prod
    (ansBit a 0) (ansBit a 1) (ansBit a 2) (of_decide_eq_false ha)
  rw [tripleProj, mul_assoc]
  exact h

omit hsa in
theorem tripleProj_mul_halfProj {u a : ℕ} {c : Bool} (i : Fin 3)
    (hu : u = ![t.1, t.2.1, t.2.2.1] i) (hc : ansBit a i ≠ c) :
    tripleProj X t a * halfProj (X u) c = 0 := by
  unfold tripleProj
  fin_cases i <;> subst hu
  · exact mul_mul_mul_eq_zero_left (halfProj_commute_halfProj ht.ab _ _)
      (halfProj_commute_halfProj ht.ac _ _) (halfProj_mul_halfProj_of_ne (hsq _) hc)
  · exact mul_mul_mul_eq_zero_mid (halfProj_commute_halfProj ht.bc _ _)
      (halfProj_mul_halfProj_of_ne (hsq _) hc)
  · exact mul_mul_mul_eq_zero_right (halfProj_mul_halfProj_of_ne (hsq _) hc)

omit hsa in
theorem halfProj_mul_tripleProj {u a : ℕ} {c : Bool} (i : Fin 3)
    (hu : u = ![t.1, t.2.1, t.2.2.1] i) (hc : c ≠ ansBit a i) :
    halfProj (X u) c * tripleProj X t a = 0 := by
  unfold tripleProj
  fin_cases i <;> subst hu
  · exact mul_mul_mul_eq_zero_left' (halfProj_mul_halfProj_of_ne (hsq _) hc)
  · exact mul_mul_mul_eq_zero_mid' (halfProj_commute_halfProj ht.ab.symm _ _)
      (halfProj_mul_halfProj_of_ne (hsq _) hc)
  · exact mul_mul_mul_eq_zero_right' (halfProj_commute_halfProj ht.ac.symm _ _)
      (halfProj_commute_halfProj ht.bc.symm _ _) (halfProj_mul_halfProj_of_ne (hsq _) hc)

end Triple

end Realization

end B0127.Groups
