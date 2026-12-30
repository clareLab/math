module

public import B0192.Sylvester.UnitPivot
public import B0192.Sylvester.ScalarFactorization

@[expose] public section

namespace B0192

open Matrix

variable {R D E : Type*} [Ring R] [DivisionRing D] [DivisionRing E]
  {ι κ μ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

theorem exists_split_factorization_fin (f : R →+* D) (A : Matrix ι μ D)
    (W : Matrix ι κ R) (L : Matrix κ ι R) (Z : Matrix κ μ D)
    (hw : L * W = 1) (hz : A = W.map f * Z) :
    ∃ (B : Matrix ι (Fin (Fintype.card κ)) R) (T : Matrix (Fin (Fintype.card κ)) ι R)
      (Y : Matrix (Fin (Fintype.card κ)) μ D), T * B = 1 ∧ A = B.map f * Y := by
  let e := (Fintype.equivFin κ).symm
  refine ⟨W.submatrix id e, L.submatrix e id, Z.submatrix e id, ?_, ?_⟩
  · have hh : L.submatrix e id * W.submatrix id e = (L * W).submatrix e e := rfl
    rw [hh, hw, Matrix.submatrix_one_equiv]
  rw [← submatrix_map, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, hz]

theorem exists_split_factorization (f : R →+* D) (g : E →+* D) (A : Matrix ι μ D)
    (h : ∀ (n : ℕ) (Z : Matrix (Fin n) μ D), ¬ IndependentRowsOver g Z →
      ∃ (U V : Matrix (Fin n) (Fin n) R) (i : Fin n), U * V = 1 ∧ V * U = 1 ∧
        ∀ j, (V.map f * Z) i j = 0) :
    ∃ (n : ℕ) (W : Matrix ι (Fin n) R) (L : Matrix (Fin n) ι R) (Z : Matrix (Fin n) μ D),
      L * W = 1 ∧ A = W.map f * Z ∧ IndependentRowsOver g Z := by
  classical
  let p (n : ℕ) := ∃ (W : Matrix ι (Fin n) R) (L : Matrix (Fin n) ι R)
    (Z : Matrix (Fin n) μ D), L * W = 1 ∧ A = W.map f * Z
  have hex : ∃ n, p n := ⟨_, exists_split_factorization_fin f A (1 : Matrix ι ι R) 1 A
    (one_mul _) (by rw [Matrix.map_one _ (map_zero f) (map_one f), Matrix.one_mul])⟩
  let n := Nat.find hex
  obtain ⟨W, L, Z, hw, hz⟩ := Nat.find_spec hex
  refine ⟨n, W, L, Z, hw, hz, ?_⟩
  by_contra hn
  obtain ⟨U, V, i, hu, hv, hi⟩ := h n Z hn
  let J := {k // k ≠ i}
  let e : J → Fin n := Subtype.val
  let B := W * U
  let T := V * L
  let Y := V.map f * Z
  have ht : T * B = 1 := by
    unfold B T
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc L, hw, Matrix.one_mul, hv]
  have hy : A = B.map f * Y := by
    unfold B Y
    rw [Matrix.map_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (U.map f), ← Matrix.map_mul,
      hu, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, hz]
  have ht' : T.submatrix e id * B.submatrix id e = 1 := by
    change (T * B).submatrix e e = _
    rw [ht]
    ext a b
    by_cases h : a = b
    · subst b
      simp
    · have h' : e a ≠ e b := fun he => h (Subtype.ext he)
      simp [h, h']
  have hy' : A = (B.submatrix id e).map f * Y.submatrix e id := by
    rw [hy]
    ext a b
    rw [Matrix.mul_apply, Matrix.mul_apply]
    let F (k : Fin n) := f (B a k) * Y k b
    have hh := Fintype.sum_subtype_add_sum_subtype (fun k => k ≠ i) F
    have h0 : ∑ k : {k // ¬ k ≠ i}, F k = 0 := Finset.sum_eq_zero fun k _ => by
      unfold F
      rw [not_not.mp k.2, show Y i b = 0 from hi b, mul_zero]
    rw [h0, add_zero] at hh
    exact hh.symm
  have hl : Fintype.card J < n := by
    have hh := card_delete i
    rw [Fintype.card_fin] at hh
    exact Nat.lt_of_succ_le hh.le
  exact Nat.find_min hex hl (exists_split_factorization_fin f A _ _ _ ht' hy')

end B0192
