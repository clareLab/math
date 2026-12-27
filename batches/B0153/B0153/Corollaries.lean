module

public import B0078.Statements.Main

@[expose] public section

namespace B0153

open Module Matrix B0078

def KroneckerAgreeOnCountableTests : Prop :=
  ∀ (t : ℕ → ℕ × ℕ) (T : ∀ l, Rep ℂ (t l).1 (t l).2),
    ∃ Q : Matrix (Fin 3) (Fin 3) ℂ, (∀ i j, i ≠ j → Q i j ≠ 0) ∧
      (∀ {e₀ e₁ : ℕ} (X : Rep ℂ e₀ e₁),
        finrank ℂ (Rep.Hom X (M.twist Q)) ≤ finrank ℂ (Rep.Hom X (N.twist Q))) ∧
      (∀ {e₀ e₁ : ℕ} (X : Rep ℂ e₀ e₁),
        finrank ℂ (Rep.Hom (M.twist Q) X) ≤ finrank ℂ (Rep.Hom (N.twist Q) X)) ∧
      (∀ l, finrank ℂ (Rep.Hom (T l) (M.twist Q)) = finrank ℂ (Rep.Hom (T l) (N.twist Q)) ∧
        finrank ℂ (Rep.Hom (M.twist Q) (T l)) = finrank ℂ (Rep.Hom (N.twist Q) (T l))) ∧
      ∀ k : ℕ, 1 ≤ k → ∀ {z₀ z₁ : ℕ} (Z : Rep ℂ z₀ z₁),
        ¬ Rep.Degenerates (((M.twist Q).copies k).sum Z) (((N.twist Q).copies k).sum Z)

def ControlledWildAlgebrasCountableTests : Prop :=
  ∀ (A : Type) [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A] (E : ExactFunctor A) {c : ℕ}
    (C : A →ₐ[ℂ] Matrix (Fin c) (Fin c) ℂ), E.IsControlled ⇑C →
  ∀ (t : ℕ → ℕ) (T : ∀ l, A →ₐ[ℂ] Matrix (Fin (t l)) (Fin (t l)) ℂ),
  ∃ (Q : Matrix (Fin 3) (Fin 3) ℂ) (X Y : A →ₐ[ℂ] Matrix (Fin (E.p * (3 * 12 + 3 * 18) +
      E.q * (3 * 12 + 3 * 18))) (Fin (E.p * (3 * 12 + 3 * 18) + E.q * (3 * 12 + 3 * 18))) ℂ),
    (∀ i j, i ≠ j → Q i j ≠ 0) ∧ ⇑X = E.obj (M.twist Q) ∧ ⇑Y = E.obj (N.twist Q) ∧
    (∀ {e : ℕ} (S : A →ₐ[ℂ] Matrix (Fin e) (Fin e) ℂ),
      finrank ℂ (MatRep.Hom ⇑S ⇑X) ≤ finrank ℂ (MatRep.Hom ⇑S ⇑Y)) ∧
    (∀ {e : ℕ} (S : A →ₐ[ℂ] Matrix (Fin e) (Fin e) ℂ),
      finrank ℂ (MatRep.Hom ⇑X ⇑S) ≤ finrank ℂ (MatRep.Hom ⇑Y ⇑S)) ∧
    (∀ l, finrank ℂ (MatRep.Hom ⇑(T l) ⇑X) = finrank ℂ (MatRep.Hom ⇑(T l) ⇑Y) ∧
      finrank ℂ (MatRep.Hom ⇑X ⇑(T l)) = finrank ℂ (MatRep.Hom ⇑Y ⇑(T l))) ∧
    ∀ k : ℕ, 1 ≤ k → ∀ {z : ℕ} (Z : A →ₐ[ℂ] Matrix (Fin z) (Fin z) ℂ),
      ¬ MatRep.Degenerates (MatRep.sum (MatRep.copies k ⇑X) ⇑Z)
        (MatRep.sum (MatRep.copies k ⇑Y) ⇑Z)

def KroneckerAgreeOnFiniteTestsNaturalEntries : Prop :=
  ∀ (m : ℕ) (t : Fin m → ℕ × ℕ) (T : ∀ l, Rep ℂ (t l).1 (t l).2),
    ∃ Q : Matrix (Fin 3) (Fin 3) ℕ, (∀ i j, i ≠ j → Q i j = 1) ∧
      (∀ {e₀ e₁ : ℕ} (X : Rep ℂ e₀ e₁),
        finrank ℂ (Rep.Hom X (M.twist (Q.map (Nat.cast : ℕ → ℂ)))) ≤
          finrank ℂ (Rep.Hom X (N.twist (Q.map (Nat.cast : ℕ → ℂ))))) ∧
      (∀ {e₀ e₁ : ℕ} (X : Rep ℂ e₀ e₁),
        finrank ℂ (Rep.Hom (M.twist (Q.map (Nat.cast : ℕ → ℂ))) X) ≤
          finrank ℂ (Rep.Hom (N.twist (Q.map (Nat.cast : ℕ → ℂ))) X)) ∧
      (∀ l, finrank ℂ (Rep.Hom (T l) (M.twist (Q.map (Nat.cast : ℕ → ℂ)))) =
          finrank ℂ (Rep.Hom (T l) (N.twist (Q.map (Nat.cast : ℕ → ℂ)))) ∧
        finrank ℂ (Rep.Hom (M.twist (Q.map (Nat.cast : ℕ → ℂ))) (T l)) =
          finrank ℂ (Rep.Hom (N.twist (Q.map (Nat.cast : ℕ → ℂ))) (T l))) ∧
      ∀ k : ℕ, 1 ≤ k → ∀ {z₀ z₁ : ℕ} (Z : Rep ℂ z₀ z₁),
        ¬ Rep.Degenerates (((M.twist (Q.map (Nat.cast : ℕ → ℂ))).copies k).sum Z)
          (((N.twist (Q.map (Nat.cast : ℕ → ℂ))).copies k).sum Z)

def ControlledWildAlgebrasFiniteTestsNaturalEntries : Prop :=
  ∀ (A : Type) [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A] (E : ExactFunctor A) {c : ℕ}
    (C : A →ₐ[ℂ] Matrix (Fin c) (Fin c) ℂ), E.IsControlled ⇑C →
  ∀ (m : ℕ) (t : Fin m → ℕ) (T : ∀ l, A →ₐ[ℂ] Matrix (Fin (t l)) (Fin (t l)) ℂ),
  ∃ (Q : Matrix (Fin 3) (Fin 3) ℕ) (X Y : A →ₐ[ℂ] Matrix (Fin (E.p * (3 * 12 + 3 * 18) +
      E.q * (3 * 12 + 3 * 18))) (Fin (E.p * (3 * 12 + 3 * 18) + E.q * (3 * 12 + 3 * 18))) ℂ),
    (∀ i j, i ≠ j → Q i j = 1) ∧ ⇑X = E.obj (M.twist (Q.map (Nat.cast : ℕ → ℂ))) ∧
    ⇑Y = E.obj (N.twist (Q.map (Nat.cast : ℕ → ℂ))) ∧
    (∀ {e : ℕ} (S : A →ₐ[ℂ] Matrix (Fin e) (Fin e) ℂ),
      finrank ℂ (MatRep.Hom ⇑S ⇑X) ≤ finrank ℂ (MatRep.Hom ⇑S ⇑Y)) ∧
    (∀ {e : ℕ} (S : A →ₐ[ℂ] Matrix (Fin e) (Fin e) ℂ),
      finrank ℂ (MatRep.Hom ⇑X ⇑S) ≤ finrank ℂ (MatRep.Hom ⇑Y ⇑S)) ∧
    (∀ l, finrank ℂ (MatRep.Hom ⇑(T l) ⇑X) = finrank ℂ (MatRep.Hom ⇑(T l) ⇑Y) ∧
      finrank ℂ (MatRep.Hom ⇑X ⇑(T l)) = finrank ℂ (MatRep.Hom ⇑Y ⇑(T l))) ∧
    ∀ k : ℕ, 1 ≤ k → ∀ {z : ℕ} (Z : A →ₐ[ℂ] Matrix (Fin z) (Fin z) ℂ),
      ¬ MatRep.Degenerates (MatRep.sum (MatRep.copies k ⇑X) ⇑Z)
        (MatRep.sum (MatRep.copies k ⇑Y) ⇑Z)

end B0153
