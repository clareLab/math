module

public import B0155.Tableau.Basic
public import B0155.Representation.CoxeterPresentation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace B0155

open Matrix Finset

noncomputable section

section RingIdentities

variable {R : Type*} [Ring R]

theorem add_mul_add_eq_one_of {Φ F : R} (q : Φ * F = -(F * Φ)) (hΦ : Φ * Φ = 1 - F * F) :
    (Φ + F) * (Φ + F) = 1 := by
  calc (Φ + F) * (Φ + F) = Φ * Φ + Φ * F + F * Φ + F * F := by noncomm_ring
    _ = 1 := by rw [q, hΦ]; noncomm_ring

theorem add_mul_add_comm_of {Φ Ψ F G : R} (h1 : Φ * Ψ = Ψ * Φ) (h2 : Φ * G = G * Φ)
    (h3 : Ψ * F = F * Ψ) (h4 : F * G = G * F) : (Φ + F) * (Ψ + G) = (Ψ + G) * (Φ + F) := by
  calc (Φ + F) * (Ψ + G) = Φ * Ψ + Φ * G + F * Ψ + F * G := by noncomm_ring
    _ = Ψ * Φ + G * Φ + F * Ψ + G * F := by rw [h1, h2, h4]
    _ = (Ψ + G) * (Φ + F) := by rw [add_mul, mul_add, mul_add, h3]; abel

theorem braid_of {Φ Ψ F G H : R} (q1 : Φ * F = -(F * Φ)) (q2 : Φ * G = H * Φ)
    (q3 : Φ * H = G * Φ) (q4 : Ψ * G = -(G * Ψ)) (q5 : Ψ * F = H * Ψ) (q6 : Ψ * H = F * Ψ)
    (hΦ : Φ * Φ = 1 - F * F) (hΨ : Ψ * Ψ = 1 - G * G) (q8 : Φ * Ψ * Φ = Ψ * Φ * Ψ)
    (c1 : F * G = G * F) (c2 : F * H = H * F) (c3 : G * H = H * G)
    (rel : F * G = H * F + H * G) :
    (Φ + F) * (Ψ + G) * (Φ + F) = (Ψ + G) * (Φ + F) * (Ψ + G) := by
  have e1 : Φ * Ψ * F = G * Φ * Ψ := by rw [mul_assoc, q5, ← mul_assoc, q3]
  have e2 : Φ * G * Φ = H - H * F * F := by rw [q2, mul_assoc, hΦ]; noncomm_ring
  have e3 : Φ * G * F = -(H * F * Φ) := by rw [q2, mul_assoc, q1]; noncomm_ring
  have e4 : F * Ψ * F = F * H * Ψ := by rw [mul_assoc, q5, ← mul_assoc]
  have f1 : Ψ * Φ * G = F * Ψ * Φ := by rw [mul_assoc, q2, ← mul_assoc, q6]
  have f2 : Ψ * F * Ψ = H - H * G * G := by rw [q5, mul_assoc, hΨ]; noncomm_ring
  have f3 : Ψ * F * G = -(H * G * Ψ) := by rw [q5, mul_assoc, q4]; noncomm_ring
  have f4 : G * Φ * G = G * H * Φ := by rw [mul_assoc, q2, ← mul_assoc]
  have k1 : F * G - H * F = G * H := by rw [rel, c3]; abel
  have k2 : G * F - H * G = F * H := by rw [← c1, rel, c2]; abel
  have k3 : H - H * F * F + F * G * F = H - H * G * G + G * F * G := by
    have hG : G * (H * F + H * G) = H * G * F + H * G * G := by
      rw [mul_add, ← mul_assoc, ← mul_assoc, c3]
    rw [rel, mul_assoc G F G, rel, hG]
    noncomm_ring
  have hL : (Φ + F) * (Ψ + G) * (Φ + F) = Ψ * Φ * Ψ + G * Φ * Ψ + F * Ψ * Φ +
      (F * G - H * F) * Φ + F * H * Ψ + (H - H * F * F + F * G * F) := by
    calc (Φ + F) * (Ψ + G) * (Φ + F) = Φ * Ψ * Φ + Φ * Ψ * F + Φ * G * Φ + Φ * G * F +
          F * Ψ * Φ + F * Ψ * F + F * G * Φ + F * G * F := by noncomm_ring
      _ = _ := by rw [e1, e2, e3, e4, q8]; noncomm_ring
  have hR : (Ψ + G) * (Φ + F) * (Ψ + G) = Ψ * Φ * Ψ + F * Ψ * Φ + G * Φ * Ψ +
      (G * F - H * G) * Ψ + G * H * Φ + (H - H * G * G + G * F * G) := by
    calc (Ψ + G) * (Φ + F) * (Ψ + G) = Ψ * Φ * Ψ + Ψ * Φ * G + Ψ * F * Ψ + Ψ * F * G +
          G * Φ * Ψ + G * Φ * G + G * F * Ψ + G * F * G := by noncomm_ring
      _ = _ := by rw [f1, f2, f3, f4]; noncomm_ring
  rw [hL, hR, k1, k2, k3]
  abel

theorem jucysMurphy_step_of {Φ F C C' : R} (q1 : Φ * F = -(F * Φ)) (hΦ : Φ * Φ = 1 - F * F)
    (qC : Φ * C = C' * Φ) (cF' : F * C' = C' * F) (k : F * C' = F * C + 1) :
    (Φ + F) * C * (Φ + F) + (Φ + F) = C' := by
  have e1 : Φ * C * Φ = C' - C' * F * F := by rw [qC, mul_assoc, hΦ]; noncomm_ring
  have e2 : Φ * C * F = -(C' * F * Φ) := by rw [qC, mul_assoc, q1]; noncomm_ring
  have e3 : C' * F = F * C + 1 := by rw [← cF', k]
  calc (Φ + F) * C * (Φ + F) + (Φ + F) =
        Φ * C * Φ + Φ * C * F + F * C * Φ + F * C * F + Φ + F := by noncomm_ring
    _ = C' - C' * F * F - C' * F * Φ + F * C * Φ + F * C * F + Φ + F := by
        rw [e1, e2]; noncomm_ring
    _ = C' := by rw [e3]; noncomm_ring

end RingIdentities

section PartialPermutation

variable {T : Type*} [Fintype T] [DecidableEq T]

def partialPerm (A : T → Prop) [DecidablePred A] (σ : T → T) (β : T → ℝ) : Matrix T T ℝ :=
  fun V U => if A U ∧ V = σ U then β U else 0

variable (A A' : T → Prop) [DecidablePred A] [DecidablePred A'] (σ σ' : T → T) (β β' : T → ℝ)

theorem mul_partialPerm_apply (M : Matrix T T ℝ) (V U : T) :
    (M * partialPerm A σ β) V U = if A U then M V (σ U) * β U else 0 := by
  rw [Matrix.mul_apply]
  by_cases hA : A U <;> simp [partialPerm, hA]

theorem partialPerm_mul_partialPerm :
    partialPerm A σ β * partialPerm A' σ' β' =
      partialPerm (fun U => A' U ∧ A (σ' U)) (σ ∘ σ') (fun U => β (σ' U) * β' U) := by
  ext V U
  rw [mul_partialPerm_apply]
  simp only [partialPerm, Function.comp_apply]
  by_cases h1 : A' U
  · by_cases h2 : A (σ' U)
    · by_cases h3 : V = σ (σ' U) <;> simp [h1, h2, h3]
    · simp [h1, h2]
  · simp [h1]

theorem partialPerm_mul_diagonal (x : T → ℝ) :
    partialPerm A σ β * diagonal x = partialPerm A σ (fun U => β U * x U) := by
  ext V U
  rw [mul_diagonal]
  simp only [partialPerm]
  split_ifs <;> simp

theorem diagonal_mul_partialPerm (y : T → ℝ) :
    diagonal y * partialPerm A σ β = partialPerm A σ (fun U => y (σ U) * β U) := by
  ext V U
  rw [diagonal_mul]
  simp only [partialPerm]
  split_ifs with h
  · rw [h.2]
  · simp

omit [Fintype T] in
theorem partialPerm_congr (hA : ∀ U, A U ↔ A' U) (h : ∀ U, A U → σ U = σ' U ∧ β U = β' U) :
    partialPerm A σ β = partialPerm A' σ' β' := by
  ext V U
  simp only [partialPerm]
  by_cases h1 : A U
  · have h2 := (hA U).1 h1
    rw [(h U h1).1, (h U h1).2]
    simp [h1, h2]
  · have h2 : ¬ A' U := fun h => h1 ((hA U).2 h)
    simp [h1, h2]

omit [Fintype T] in
theorem partialPerm_eq_diagonal (h : ∀ U, A U → σ U = U) :
    partialPerm A σ β = diagonal (fun U => if A U then β U else 0) := by
  ext V U
  simp only [partialPerm, diagonal_apply]
  by_cases h1 : A U
  · rw [h U h1]
    by_cases h2 : V = U <;> simp [h1, h2]
  · by_cases h2 : V = U
    · subst h2
      simp [h1]
    · simp [h1, h2]

theorem partialPerm_mul_diagonal_eq (x y : T → ℝ) (h : ∀ U, A U → x U = y (σ U)) :
    partialPerm A σ β * diagonal x = diagonal y * partialPerm A σ β := by
  rw [partialPerm_mul_diagonal, diagonal_mul_partialPerm]
  exact partialPerm_congr _ _ _ _ _ _ (fun _ => Iff.rfl) fun U hU => ⟨rfl, by rw [h U hU]; ring⟩

end PartialPermutation

variable {n : ℕ}

theorem isYamanouchi_tableau {k : ℕ} (U : StandardTableau k) : IsYamanouchi U.1 :=
  mem_latticeWords.1 U.2

theorem tableau_ext_of_content {k : ℕ} {U V : StandardTableau k}
    (h : ∀ m, content U.1 m = content V.1 m) : U = V :=
  Subtype.ext (content_injective (isYamanouchi_tableau U) (isYamanouchi_tableau V) h)

theorem succ_val_eq (i : Fin n) : i.succ.val = i.castSucc.val + 1 := by simp

def gapAt (a b : Fin (n + 1)) (U : StandardTableau (n + 1)) : ℤ := content U.1 b - content U.1 a

def IsAdmissible (i : Fin n) (U : StandardTableau (n + 1)) : Prop :=
  IsAdmissibleSwap U.1 i.castSucc i.succ

instance (i : Fin n) : DecidablePred (IsAdmissible i) := fun U => by
  unfold IsAdmissible
  infer_instance

def swapTableau (i : Fin n) (U : StandardTableau (n + 1)) : StandardTableau (n + 1) :=
  if h : IsAdmissible i U then ⟨U.1 ∘ Equiv.swap i.castSucc i.succ, mem_latticeWords.2 h.1⟩
  else U

theorem content_swapTableau {i : Fin n} {U : StandardTableau (n + 1)} (h : IsAdmissible i U)
    (m : Fin (n + 1)) :
    content (swapTableau i U).1 m = content U.1 (Equiv.swap i.castSucc i.succ m) := by
  rw [swapTableau, dite_eq_left h]
  exact content_comp_swap U.1 (succ_val_eq i) h.2 m

theorem isAdmissible_iff (i : Fin n) (U : StandardTableau (n + 1)) :
    IsAdmissible i U ↔ gapAt i.castSucc i.succ U ≤ -2 ∨ 2 ≤ gapAt i.castSucc i.succ U :=
  (isAdmissibleSwap_iff_gap (isYamanouchi_tableau U) (succ_val_eq i)).1

theorem gapAt_of_not_isAdmissible {i : Fin n} {U : StandardTableau (n + 1)}
    (h : ¬ IsAdmissible i U) :
    gapAt i.castSucc i.succ U = 1 ∨ gapAt i.castSucc i.succ U = -1 :=
  (isAdmissibleSwap_iff_gap (isYamanouchi_tableau U) (succ_val_eq i)).2 h

theorem gapAt_ne_zero (i : Fin n) (U : StandardTableau (n + 1)) :
    gapAt i.castSucc i.succ U ≠ 0 := by
  by_cases h : IsAdmissible i U
  · rcases (isAdmissible_iff i U).1 h with h | h <;> omega
  · rcases gapAt_of_not_isAdmissible h with h | h <;> omega

theorem castSucc_ne_succ (i : Fin n) : i.castSucc ≠ i.succ := fun h => by
  have := congrArg Fin.val h
  simp at this

theorem gapAt_swapTableau {i : Fin n} {U : StandardTableau (n + 1)} (h : IsAdmissible i U) :
    gapAt i.castSucc i.succ (swapTableau i U) = -gapAt i.castSucc i.succ U := by
  unfold gapAt
  rw [content_swapTableau h, content_swapTableau h, Equiv.swap_apply_left,
    Equiv.swap_apply_right]
  ring

theorem isAdmissible_swapTableau {i : Fin n} {U : StandardTableau (n + 1)}
    (h : IsAdmissible i U) : IsAdmissible i (swapTableau i U) := by
  have h1 := (isAdmissible_iff i U).1 h
  rw [isAdmissible_iff, gapAt_swapTableau h]
  omega

theorem swapTableau_swapTableau {i : Fin n} {U : StandardTableau (n + 1)}
    (h : IsAdmissible i U) : swapTableau i (swapTableau i U) = U := by
  apply tableau_ext_of_content
  intro m
  rw [content_swapTableau (isAdmissible_swapTableau h), content_swapTableau h,
    Equiv.swap_apply_self]

def seminormalFactor (g : ℤ) : ℝ := if 0 < g then 1 else 1 - 1 / (g : ℝ) ^ 2

theorem seminormalFactor_mul_neg {g : ℤ} (hg : g ≠ 0) :
    seminormalFactor (-g) * seminormalFactor g = 1 - 1 / (g : ℝ) ^ 2 := by
  have hg' : (g : ℝ) ≠ 0 := by exact_mod_cast hg
  unfold seminormalFactor
  by_cases h : 0 < g
  · have h' : ¬ 0 < -g := by omega
    simp only [h, h', ite_true, ite_false]
    push_cast
    ring
  · have h' : 0 < -g := by omega
    simp only [h, h', ite_true, ite_false]
    ring

theorem seminormalFactor_ne_zero {g : ℤ} (hg : g ≤ -2 ∨ 2 ≤ g) : seminormalFactor g ≠ 0 := by
  unfold seminormalFactor
  split_ifs with h
  · norm_num
  · intro h0
    have hg' : (g : ℝ) ≤ -2 := by
      have : g ≤ -2 := by omega
      exact_mod_cast this
    have h4 : (4 : ℝ) ≤ (g : ℝ) ^ 2 := by nlinarith
    have h5 : 1 / (g : ℝ) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
    linarith

abbrev TableauMatrix (n : ℕ) := Matrix (StandardTableau (n + 1)) (StandardTableau (n + 1)) ℝ

def offDiagonalPart (i : Fin n) : TableauMatrix n :=
  partialPerm (IsAdmissible i) (swapTableau i)
    (fun U => seminormalFactor (gapAt i.castSucc i.succ U))

def inverseGap (a b : Fin (n + 1)) : TableauMatrix n :=
  diagonal fun U => 1 / (gapAt a b U : ℝ)

def seminormalMatrix (i : Fin n) : TableauMatrix n :=
  offDiagonalPart i + inverseGap i.castSucc i.succ

theorem offDiagonalPart_mul_diagonal (i : Fin n) (x y : StandardTableau (n + 1) → ℝ)
    (h : ∀ U, IsAdmissible i U → x U = y (swapTableau i U)) :
    offDiagonalPart i * diagonal x = diagonal y * offDiagonalPart i :=
  partialPerm_mul_diagonal_eq _ _ _ _ _ h

theorem offDiagonalPart_mul_inverseGap (i : Fin n) :
    offDiagonalPart i * inverseGap i.castSucc i.succ =
      -(inverseGap i.castSucc i.succ * offDiagonalPart i) := by
  unfold inverseGap
  rw [← neg_mul, diagonal_neg]
  refine offDiagonalPart_mul_diagonal i _ _ fun U hU => ?_
  rw [gapAt_swapTableau hU, Int.cast_neg, div_neg, neg_neg]

theorem offDiagonalPart_mul_self (i : Fin n) :
    offDiagonalPart i * offDiagonalPart i =
      1 - inverseGap i.castSucc i.succ * inverseGap i.castSucc i.succ := by
  unfold offDiagonalPart inverseGap
  rw [partialPerm_mul_partialPerm, diagonal_mul_diagonal, ← diagonal_one, diagonal_sub]
  rw [partialPerm_eq_diagonal]
  · congr 1
    funext U
    have hg := gapAt_ne_zero i U
    by_cases h : IsAdmissible i U
    · simp only [h, isAdmissible_swapTableau h, and_self, ite_true]
      rw [gapAt_swapTableau h, seminormalFactor_mul_neg hg]
      ring
    · simp only [h, false_and, ite_false]
      rcases gapAt_of_not_isAdmissible h with h1 | h1 <;> rw [h1] <;> norm_num
  · intro U hU
    exact swapTableau_swapTableau hU.1

theorem seminormalMatrix_mul_self (i : Fin n) : seminormalMatrix i * seminormalMatrix i = 1 :=
  add_mul_add_eq_one_of (offDiagonalPart_mul_inverseGap i) (offDiagonalPart_mul_self i)

end

end B0155
