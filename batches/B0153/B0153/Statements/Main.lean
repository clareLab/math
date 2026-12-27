module

public import B0078.Statements.Main

@[expose] public section

namespace B0153

open Module Matrix B0078

namespace Statements

/-- R0371 Representations of the 3-Kronecker quiver with Hom order and without stable degeneration
  that agree on any family of fewer than continuum many Hom tests, sharpening R0176: for M and N as
  in R0171, every family (T_l)_{l ∈ I} of finite-dimensional complex representations, every
  P ∈ M₃(ℂ) with nonzero off-diagonal entries and all infinite U₀, U₁, U₂ ⊆ ℂ with |I| < |U_i| for
  each i, there is Q ∈ M₃(ℂ) with Q_ij = P_ij for i ≠ j and Q_ii ∈ U_i for every i such that M^Q
  and N^Q as in R0176, of dimension vector (90, 90), satisfy dim Hom(X, M^Q) ≤ dim Hom(X, N^Q) and
  dim Hom(M^Q, X) ≤ dim Hom(N^Q, X) for every finite-dimensional representation X,
  dim Hom(T_l, M^Q) = dim Hom(T_l, N^Q) and dim Hom(M^Q, T_l) = dim Hom(N^Q, T_l) for every l,
  and for every k ≥ 1 and every finite-dimensional representation Z, (M^Q)^⊕k ⊕ Z does not
  degenerate to (N^Q)^⊕k ⊕ Z -/
def KroneckerAgreeOnTestFamilies : Prop :=
  ∀ (ι : Type) (t : ι → ℕ × ℕ) (T : ∀ l, Rep ℂ (t l).1 (t l).2)
    (P : Matrix (Fin 3) (Fin 3) ℂ), (∀ i j, i ≠ j → P i j ≠ 0) →
  ∀ U : Fin 3 → Set ℂ, (∀ i, (U i).Infinite ∧ Cardinal.mk ι < Cardinal.mk (U i)) →
    ∃ Q : Matrix (Fin 3) (Fin 3) ℂ, (∀ i j, i ≠ j → Q i j = P i j) ∧ (∀ i, Q i i ∈ U i) ∧
      (∀ {e₀ e₁ : ℕ} (X : Rep ℂ e₀ e₁),
        finrank ℂ (Rep.Hom X (M.twist Q)) ≤ finrank ℂ (Rep.Hom X (N.twist Q))) ∧
      (∀ {e₀ e₁ : ℕ} (X : Rep ℂ e₀ e₁),
        finrank ℂ (Rep.Hom (M.twist Q) X) ≤ finrank ℂ (Rep.Hom (N.twist Q) X)) ∧
      (∀ l, finrank ℂ (Rep.Hom (T l) (M.twist Q)) = finrank ℂ (Rep.Hom (T l) (N.twist Q)) ∧
        finrank ℂ (Rep.Hom (M.twist Q) (T l)) = finrank ℂ (Rep.Hom (N.twist Q) (T l))) ∧
      ∀ k : ℕ, 1 ≤ k → ∀ {z₀ z₁ : ℕ} (Z : Rep ℂ z₀ z₁),
        ¬ Rep.Degenerates (((M.twist Q).copies k).sum Z) (((N.twist Q).copies k).sum Z)

/-- R0372 Modules with Hom order and without stable degeneration that agree on any family of fewer
  than continuum many Hom tests, sharpening R0177: for every complex algebra A and for E (with
  parameters p and q) and C as in R0177, every family (T_l)_{l ∈ I} of finite-dimensional
  A-modules, every P ∈ M₃(ℂ) with nonzero off-diagonal entries and all infinite U₀, U₁, U₂ ⊆ ℂ
  with |I| < |U_i| for each i, there is Q ∈ M₃(ℂ) with Q_ij = P_ij for i ≠ j and Q_ii ∈ U_i for
  every i such that X = E(M^Q) and Y = E(N^Q), of dimension 90(p + q), satisfy
  dim Hom(S, X) ≤ dim Hom(S, Y) and dim Hom(X, S) ≤ dim Hom(Y, S) for every finite-dimensional
  A-module S, dim Hom(T_l, X) = dim Hom(T_l, Y) and dim Hom(X, T_l) = dim Hom(Y, T_l) for every l,
  and for every k ≥ 1 and every finite-dimensional A-module Z, X^⊕k ⊕ Z does not degenerate to
  Y^⊕k ⊕ Z -/
def ControlledWildAlgebrasTestFamilies : Prop :=
  ∀ (A : Type) [Ring A] [Algebra ℂ A] (E : ExactFunctor A) {c : ℕ}
    (C : A →ₐ[ℂ] Matrix (Fin c) (Fin c) ℂ), E.IsControlled ⇑C →
  ∀ (ι : Type) (t : ι → ℕ) (T : ∀ l, A →ₐ[ℂ] Matrix (Fin (t l)) (Fin (t l)) ℂ)
    (P : Matrix (Fin 3) (Fin 3) ℂ), (∀ i j, i ≠ j → P i j ≠ 0) →
  ∀ U : Fin 3 → Set ℂ, (∀ i, (U i).Infinite ∧ Cardinal.mk ι < Cardinal.mk (U i)) →
  ∃ (Q : Matrix (Fin 3) (Fin 3) ℂ) (X Y : A →ₐ[ℂ] Matrix (Fin (E.p * (3 * 12 + 3 * 18) +
      E.q * (3 * 12 + 3 * 18))) (Fin (E.p * (3 * 12 + 3 * 18) + E.q * (3 * 12 + 3 * 18))) ℂ),
    (∀ i j, i ≠ j → Q i j = P i j) ∧ (∀ i, Q i i ∈ U i) ∧
    ⇑X = E.obj (M.twist Q) ∧ ⇑Y = E.obj (N.twist Q) ∧
    (∀ {e : ℕ} (S : A →ₐ[ℂ] Matrix (Fin e) (Fin e) ℂ),
      finrank ℂ (MatRep.Hom ⇑S ⇑X) ≤ finrank ℂ (MatRep.Hom ⇑S ⇑Y)) ∧
    (∀ {e : ℕ} (S : A →ₐ[ℂ] Matrix (Fin e) (Fin e) ℂ),
      finrank ℂ (MatRep.Hom ⇑X ⇑S) ≤ finrank ℂ (MatRep.Hom ⇑Y ⇑S)) ∧
    (∀ l, finrank ℂ (MatRep.Hom ⇑(T l) ⇑X) = finrank ℂ (MatRep.Hom ⇑(T l) ⇑Y) ∧
      finrank ℂ (MatRep.Hom ⇑X ⇑(T l)) = finrank ℂ (MatRep.Hom ⇑Y ⇑(T l))) ∧
    ∀ k : ℕ, 1 ≤ k → ∀ {z : ℕ} (Z : A →ₐ[ℂ] Matrix (Fin z) (Fin z) ℂ),
      ¬ MatRep.Degenerates (MatRep.sum (MatRep.copies k ⇑X) ⇑Z)
        (MatRep.sum (MatRep.copies k ⇑Y) ⇑Z)

/-- R0373 Matrix pairs with Hom order and pencil ranks and without stable degeneration that have no
  nonzero homomorphisms to or from any family of fewer than continuum many pairs, sharpening R0175:
  for D, E_M and E_N as in R0172, every family (T_l)_{l ∈ J} of pairs of complex t_l × t_l
  matrices and every infinite U ⊆ ℂ with |J| < |U|, there is c ∈ U such that A = (D + cI, E_M)
  and B = (D + cI, E_N) satisfy dim Hom(X, A) ≤ dim Hom(X, B) and dim Hom(A, X) ≤ dim Hom(B, X)
  for every pair X of complex n × n matrices,
  rank(I ⊗ S₀ + (D + cI) ⊗ S₁ + E_N ⊗ S₂) ≤ rank(I ⊗ S₀ + (D + cI) ⊗ S₁ + E_M ⊗ S₂) for all complex
  p × q matrices S₀, S₁, S₂,
  dim Hom(T_l, A) = dim Hom(T_l, B) = dim Hom(A, T_l) = dim Hom(B, T_l) = 0 for every l, and for
  every k ≥ 1 and every pair Z of complex z × z matrices, B^⊕k ⊕ Z is not in the Zariski closure of
  the simultaneous similarity orbit of A^⊕k ⊕ Z -/
def ShiftedPairsAgreeOnTestFamilies : Prop :=
  ∀ (ι : Type) (t : ι → ℕ) (T : ∀ l, Pair ℂ (t l)) (U : Set ℂ),
    U.Infinite → Cardinal.mk ι < Cardinal.mk U → ∃ c ∈ U,
    (∀ {n : ℕ} (X : Pair ℂ n),
      finrank ℂ (Pair.Hom X (B0078.A.shift c)) ≤ finrank ℂ (Pair.Hom X (B0078.B.shift c))) ∧
    (∀ {n : ℕ} (X : Pair ℂ n),
      finrank ℂ (Pair.Hom (B0078.A.shift c) X) ≤ finrank ℂ (Pair.Hom (B0078.B.shift c) X)) ∧
    (∀ {p q : ℕ} (S : Fin 3 → Matrix (Fin p) (Fin q) ℂ),
      (Pair.pencil (B0078.B.shift c) S).rank ≤ (Pair.pencil (B0078.A.shift c) S).rank) ∧
    (∀ l, finrank ℂ (Pair.Hom (T l) (B0078.A.shift c)) = 0 ∧
      finrank ℂ (Pair.Hom (T l) (B0078.B.shift c)) = 0 ∧
      finrank ℂ (Pair.Hom (B0078.A.shift c) (T l)) = 0 ∧
      finrank ℂ (Pair.Hom (B0078.B.shift c) (T l)) = 0) ∧
    ∀ k : ℕ, 1 ≤ k → ∀ {z : ℕ} (Z : Pair ℂ z),
      ¬ Pair.Degenerates (((B0078.A.shift c).copies k).sum Z) (((B0078.B.shift c).copies k).sum Z)

end Statements

end B0153
