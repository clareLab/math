module

public import B0078.Main

@[expose] public section

open Module Matrix

namespace B0078

noncomputable section

section Generic

variable {K : Type*} [Field K] {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
  [DecidableEq κ]

lemma mul_shift_iff (F : Matrix ι κ K) (X : Matrix κ κ K) (Y : Matrix ι ι K) (c : K) :
    F * X = (Y + c • 1) * F ↔ F * (X + (-c) • 1) = Y * F := by
  constructor
  · intro h
    rw [Matrix.mul_add, h, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.one_mul, neg_smul, add_neg_cancel_right]
  · intro h
    rw [Matrix.add_mul, ← h, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.one_mul, neg_smul, neg_add_cancel_right]

lemma conj_add_smul (G H X : Matrix ι ι K) (c : K) (h : G * H = 1) :
    G * (X + c • 1) * H = G * X * H + c • 1 := by
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, h]

omit [Fintype ι] in
lemma add_smul_one_eq_diagonal (e : ι → K) (c : K) :
    diagonal e + c • (1 : Matrix ι ι K) = diagonal fun r => e r + c := by
  rw [Matrix.smul_one_eq_diagonal, Matrix.diagonal_add]

lemma eq_zero_of_mul_eq_diagonal_mul (F : Matrix ι κ K) (T : Matrix κ κ K) (e : ι → K)
    (he : ∀ r, (scalar κ (e r) - T).det ≠ 0) (h : F * T = diagonal e * F) : F = 0 := by
  ext r b
  have hr : F r ᵥ* (scalar κ (e r) - T) = 0 := by
    funext b'
    have h1 := congrFun (congrFun h r) b'
    rw [Matrix.mul_apply, Matrix.diagonal_mul] at h1
    rw [Matrix.vecMul_sub, Pi.sub_apply, Pi.zero_apply, Matrix.scalar_apply,
      Matrix.vecMul_diagonal, sub_eq_zero]
    rw [show (F r ᵥ* T) b' = ∑ x, F r x * T x b' from rfl, h1, mul_comm]
  exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero (he r) hr) b

lemma eq_zero_of_mul_diagonal_eq_mul (G : Matrix κ ι K) (T : Matrix κ κ K) (e : ι → K)
    (he : ∀ r, (scalar κ (e r) - T).det ≠ 0) (h : G * diagonal e = T * G) : G = 0 := by
  have ht : Gᵀ * Tᵀ = diagonal e * Gᵀ := by
    rw [← Matrix.transpose_mul, ← h, Matrix.transpose_mul, Matrix.diagonal_transpose]
  have he' : ∀ r, (scalar κ (e r) - Tᵀ).det ≠ 0 := by
    intro r
    rw [Matrix.scalar_apply, ← Matrix.diagonal_transpose, ← Matrix.transpose_sub,
      Matrix.det_transpose, ← Matrix.scalar_apply]
    exact he r
  have h0 := eq_zero_of_mul_eq_diagonal_mul Gᵀ Tᵀ e he' ht
  rw [← Matrix.transpose_transpose G, h0, Matrix.transpose_zero]

lemma reindex_fromBlocks_add_smul {p q : ℕ} (X : Matrix (Fin p) (Fin p) K)
    (Y : Matrix (Fin q) (Fin q) K) (c : K) :
    reindex finSumFinEquiv finSumFinEquiv (fromBlocks X 0 0 Y) + c • 1 =
      reindex finSumFinEquiv finSumFinEquiv (fromBlocks (X + c • 1) 0 0 (Y + c • 1)) := by
  rw [show fromBlocks (X + c • 1) 0 0 (Y + c • 1) = fromBlocks X 0 0 Y + c • fromBlocks 1 0 0 1 by
    simp only [fromBlocks_smul, fromBlocks_add, smul_zero, add_zero], fromBlocks_one]
  ext i j
  simp [reindex_apply, submatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]

end Generic

namespace Pair

variable {n m : ℕ}

lemma shift_zero (c : ℂ) (X : Pair ℂ n) : X.shift c 0 = X 0 + c • 1 := rfl

lemma shift_one (c : ℂ) (X : Pair ℂ n) : X.shift c 1 = X 1 := rfl

lemma shift_shift_neg (c : ℂ) (X : Pair ℂ n) : (X.shift c).shift (-c) = X := by
  funext i
  fin_cases i
  · show X 0 + c • 1 + (-c) • 1 = X 0
    rw [neg_smul, add_neg_cancel_right]
  · rfl

lemma shift_neg_shift (c : ℂ) (X : Pair ℂ n) : (X.shift (-c)).shift c = X := by
  have h := shift_shift_neg (-c) X
  rwa [neg_neg] at h

lemma hom_shift_right (c : ℂ) (X : Pair ℂ n) (Y : Pair ℂ m) :
    Hom X (Y.shift c) = Hom (X.shift (-c)) Y := by
  ext F
  change (∀ i, F * X i = Y.shift c i * F) ↔ ∀ i, F * X.shift (-c) i = Y i * F
  rw [Fin.forall_fin_two, Fin.forall_fin_two]
  exact and_congr (mul_shift_iff F (X 0) (Y 0) c) Iff.rfl

lemma hom_shift_left (c : ℂ) (X : Pair ℂ n) (Y : Pair ℂ m) :
    Hom (X.shift c) Y = Hom X (Y.shift (-c)) := by
  rw [hom_shift_right, neg_neg]

lemma conj_shift (g : GL (Fin n) ℂ) (c : ℂ) (X : Pair ℂ n) :
    conj g (X.shift c) = (conj g X).shift c := by
  funext i
  fin_cases i
  · exact conj_add_smul _ _ _ c (Units.mul_inv g)
  · rfl

lemma sum_shift (c : ℂ) (X : Pair ℂ n) (Y : Pair ℂ m) :
    (X.sum Y).shift c = (X.shift c).sum (Y.shift c) := by
  funext i
  fin_cases i
  · exact reindex_fromBlocks_add_smul (X 0) (Y 0) c
  · rfl

lemma copies_shift (c : ℂ) (X : Pair ℂ n) : ∀ k, (X.copies k).shift c = (X.shift c).copies k
  | 0 => by
    funext i
    ext a b
    exact absurd a.2 (by simp)
  | k + 1 => by
    show ((X.copies k).sum X).shift c = ((X.shift c).copies k).sum (X.shift c)
    rw [sum_shift, copies_shift c X k]

def shiftPencil {p q : ℕ} (c : ℂ) (S : Fin 3 → Matrix (Fin p) (Fin q) ℂ) :
    Fin 3 → Matrix (Fin p) (Fin q) ℂ :=
  ![S 0 + c • S 1, S 1, S 2]

lemma pencil_shift {p q : ℕ} (c : ℂ) (X : Pair ℂ n) (S : Fin 3 → Matrix (Fin p) (Fin q) ℂ) :
    pencil (X.shift c) S = pencil X (shiftPencil c S) := by
  have h0 : shiftPencil c S 0 = S 0 + c • S 1 := rfl
  have h1 : shiftPencil c S 1 = S 1 := rfl
  have h2 : shiftPencil c S 2 = S 2 := rfl
  ext ⟨a, r⟩ ⟨b, y⟩
  simp only [pencil, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul,
    shift_zero, shift_one, h0, h1, h2]
  ring

lemma degenerates_shift {X Y : Pair ℂ n} (c : ℂ) (h : Degenerates X Y) :
    Degenerates (X.shift c) (Y.shift c) := by
  classical
  let poly : Fin 2 × Fin n × Fin n → MvPolynomial (Fin 2 × Fin n × Fin n) ℂ :=
    fun x => MvPolynomial.X x + MvPolynomial.C (if x.1 = 0 ∧ x.2.1 = x.2.2 then c else 0)
  have hpoly : ∀ (Z : Pair ℂ n) x, MvPolynomial.eval (flat Z) (poly x) = flat (Z.shift c) x := by
    rintro Z ⟨i, a, b⟩
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · by_cases hab : a = b
      · subst hab
        simp [poly, flat, shift_zero, Matrix.add_apply, Matrix.smul_apply]
      · simp [poly, flat, shift_zero, Matrix.add_apply, Matrix.smul_apply, hab]
    · simp [poly, flat, shift_one]
  have hpull : ∀ (f : MvPolynomial (Fin 2 × Fin n × Fin n) ℂ) (Z : Pair ℂ n),
      MvPolynomial.eval (flat Z) (MvPolynomial.aeval poly f) =
        MvPolynomial.eval (flat (Z.shift c)) f := by
    intro f Z
    have h1 : (MvPolynomial.aeval (flat Z)).comp (MvPolynomial.aeval poly) =
        MvPolynomial.aeval (flat (Z.shift c)) := by
      rw [MvPolynomial.comp_aeval]
      congr 1
      funext x
      exact hpoly Z x
    exact congrArg (fun φ => φ f) h1
  intro f hf
  have h' : ∀ f : MvPolynomial (Fin 2 × Fin n × Fin n) ℂ,
      (∀ y ∈ flat '' Set.range fun g => conj g X, MvPolynomial.eval y f = 0) →
      MvPolynomial.eval (flat Y) f = 0 := h
  rw [← hpull]
  refine h' _ ?_
  rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
  rw [hpull, ← conj_shift]
  exact hf _ ⟨_, ⟨g, rfl⟩, rfl⟩

end Pair

def encVal {d₀ d₁ : ℕ} : Fin d₀ ⊕ (Fin d₀ ⊕ (Fin d₀ ⊕ Fin d₁)) → ℂ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr _)) => 3

lemma encFirst_eq (d₀ d₁ : ℕ) : encFirst d₀ d₁ = diagonal encVal := by
  congr 1

lemma encVal_mem {d₀ d₁ : ℕ} (k : Fin d₀ ⊕ (Fin d₀ ⊕ (Fin d₀ ⊕ Fin d₁))) :
    ∃ j : Fin 4, encVal k = ((j : ℕ) : ℂ) := by
  rcases k with a | a | a | a
  · exact ⟨⟨0, by norm_num⟩, by simp [encVal]⟩
  · exact ⟨⟨1, by norm_num⟩, by simp [encVal]⟩
  · exact ⟨⟨2, by norm_num⟩, by simp [encVal]⟩
  · exact ⟨⟨3, by norm_num⟩, by simp [encVal]⟩

lemma A_zero : A 0 = diagonal (encVal ∘ encIdx 12 18) := by
  show (encFirst 12 18).submatrix (encIdx 12 18) (encIdx 12 18) = _
  rw [encFirst_eq, submatrix_diagonal_equiv]

lemma B_zero : B 0 = A 0 := rfl

lemma hom_shift_eq_bot {s : ℕ} (T : Pair ℂ s) (c : ℂ) (Y : Pair ℂ 54) (hY : Y 0 = A 0)
    (h : ∀ j : Fin 4, (scalar (Fin s) (((j : ℕ) : ℂ) + c) - T 0).det ≠ 0) :
    Pair.Hom T (Y.shift c) = ⊥ ∧ Pair.Hom (Y.shift c) T = ⊥ := by
  have hY0 : Y.shift c 0 = diagonal fun r => encVal (encIdx 12 18 r) + c := by
    rw [Pair.shift_zero, hY, A_zero]
    exact add_smul_one_eq_diagonal _ c
  have he : ∀ r, (scalar (Fin s) (encVal (encIdx 12 18 r) + c) - T 0).det ≠ 0 := by
    intro r
    obtain ⟨j, hj⟩ := encVal_mem (encIdx 12 18 r)
    rw [hj]
    exact h j
  constructor
  · rw [Submodule.eq_bot_iff]
    intro F hF
    have h0 : F * T 0 = Y.shift c 0 * F := hF 0
    rw [hY0] at h0
    exact eq_zero_of_mul_eq_diagonal_mul F (T 0) _ he h0
  · rw [Submodule.eq_bot_iff]
    intro G hG
    have h0 : G * Y.shift c 0 = T 0 * G := hG 0
    rw [hY0] at h0
    exact eq_zero_of_mul_diagonal_eq_mul G (T 0) _ he h0

lemma finite_exceptional_shifts {m : ℕ} {t : Fin m → ℕ} (T : ∀ l, Pair ℂ (t l)) :
    {c : ℕ | ∃ l, ∃ j : Fin 4, ((T l 0).charpoly).IsRoot (((j : ℕ) : ℂ) + c)}.Finite := by
  have e : {c : ℕ | ∃ l, ∃ j : Fin 4, ((T l 0).charpoly).IsRoot (((j : ℕ) : ℂ) + c)} =
      ⋃ l, ⋃ j : Fin 4, (fun c : ℕ => ((j : ℕ) : ℂ) + c) ⁻¹' {x | ((T l 0).charpoly).IsRoot x} := by
    ext c
    simp
  rw [e]
  refine Set.finite_iUnion fun l => Set.finite_iUnion fun j => ?_
  refine Set.Finite.preimage ?_
    (Polynomial.finite_setOfPred_isRoot (Matrix.charpoly_monic (T l 0)).ne_zero)
  intro a _ b _ hab
  exact Nat.cast_injective (add_left_cancel hab)

theorem shiftedPairsAgreeOnFiniteTests : Statements.ShiftedPairsAgreeOnFiniteTests := by
  intro m t T
  obtain ⟨c, hc⟩ := (finite_exceptional_shifts T).exists_notMem
  have hdet : ∀ l (j : Fin 4), (scalar (Fin (t l)) (((j : ℕ) : ℂ) + c) - T l 0).det ≠ 0 := by
    intro l j h
    refine hc ⟨l, j, ?_⟩
    rw [Polynomial.IsRoot, Matrix.eval_charpoly]
    exact h
  obtain ⟨Rin, Rout, Rpen, Rdeg⟩ := pairsHomOrderWithoutStableDegeneration
  refine ⟨c, fun X => ?_, fun X => ?_, fun S => ?_, fun l => ?_, fun k hk {z} Z => ?_⟩
  · rw [Pair.hom_shift_right, Pair.hom_shift_right]
    exact Rin _
  · rw [Pair.hom_shift_left, Pair.hom_shift_left]
    exact Rout _
  · rw [Pair.pencil_shift, Pair.pencil_shift]
    exact Rpen _
  · obtain ⟨hA1, hA2⟩ := hom_shift_eq_bot (T l) c A rfl (hdet l)
    obtain ⟨hB1, hB2⟩ := hom_shift_eq_bot (T l) c B B_zero (hdet l)
    rw [hA1, hA2, hB1, hB2]
    exact ⟨rfl, rfl⟩
  · obtain ⟨Z', rfl⟩ : ∃ Z' : Pair ℂ z, Z = Z'.shift c :=
      ⟨Z.shift (-(c : ℂ)), (Pair.shift_neg_shift (c : ℂ) Z).symm⟩
    intro h
    rw [← Pair.copies_shift, ← Pair.copies_shift, ← Pair.sum_shift, ← Pair.sum_shift] at h
    have h2 := Pair.degenerates_shift (-(c : ℂ)) h
    rw [Pair.shift_shift_neg, Pair.shift_shift_neg] at h2
    exact Rdeg k hk Z' h2

end

end B0078
