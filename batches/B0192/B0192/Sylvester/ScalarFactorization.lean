module

public import B0192.Sylvester.RestrictionRank

@[expose] public section

namespace B0192

open Matrix

variable {E D : Type*} [DivisionRing E] [DivisionRing D]
  {ι κ μ σ : Type*} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype σ]

def IndependentRowsOver (f : E →+* D) (Z : Matrix κ σ D) : Prop :=
  ∀ c : κ → E, (∀ j, ∑ i, f (c i) * Z i j = 0) → ∀ i, c i = 0

omit [Fintype ι] [Fintype σ] in
theorem IndependentRowsOver.eq_zero {f : E →+* D} {Z : Matrix κ σ D}
    (hi : IndependentRowsOver f Z) (A : Matrix ι κ E) (h : A.map f * Z = 0) : A = 0 := by
  ext i k
  exact hi (fun a => A i a) (fun j => congrArg (fun M => M i j) h) k

omit [Fintype σ] in
theorem exists_scalar_factorization (f : E →+* D) (X : Matrix ι σ D) :
    ∃ (n : ℕ) (W : Matrix ι (Fin n) E) (Z : Matrix (Fin n) σ D),
      X = W.map f * Z ∧ columnRank W = n ∧ IndependentRowsOver f Z := by
  classical
  let p (n : ℕ) := ∃ (W : Matrix ι (Fin n) E) (Z : Matrix (Fin n) σ D), X = W.map f * Z
  have aux {m : ℕ} (W : Matrix ι (Fin m) E) (Z : Matrix (Fin m) σ D) (h : X = W.map f * Z) :
      p (columnRank W) := by
    obtain ⟨B, C, _, _, hb, -⟩ := exists_factorization W
    refine ⟨B, C.map f * Z, h.trans ?_⟩
    rw [← Matrix.mul_assoc, ← Matrix.map_mul, ← hb]
  have hex : ∃ n, p n := by
    obtain ⟨B, C, _, _, hb, -⟩ := exists_factorization (1 : Matrix ι ι E)
    refine ⟨_, B, C.map f * X, ?_⟩
    rw [← Matrix.mul_assoc, ← Matrix.map_mul, ← hb, Matrix.map_one _ (map_zero f) (map_one f),
      Matrix.one_mul]
  let n := Nat.find hex
  obtain ⟨W, Z, hz⟩ := Nat.find_spec hex
  have hmin (W' : Matrix ι (Fin n) E) (h : X = W'.map f * Z) : columnRank W' = n := by
    refine le_antisymm ?_ (Nat.find_min' hex (aux W' Z h))
    simpa using columnRank_le_card W'
  refine ⟨n, W, Z, hz, hmin W hz, fun c hc => ?_⟩
  let R : Matrix Unit (Fin n) E := of fun _ i => c i
  have hr : R.map f * Z = 0 := by
    ext i j
    exact hc j
  obtain ⟨B, hb⟩ := exists_inner_inverse R
  let P := 1 - B * R
  have hp : R * P = 0 := by
    rw [show P = 1 - B * R from rfl, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      hb, sub_self]
  have hw : X = (W * P).map f * Z := by
    have he : P.map f * Z = Z := by
      have he : P.map f = (1 : Matrix (Fin n) (Fin n) E).map f - (B * R).map f := by
        ext i j
        exact map_sub f _ _
      rw [he, Matrix.map_one _ (map_zero f) (map_one f),
        Matrix.map_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hr,
        Matrix.mul_zero, sub_zero]
    rw [Matrix.map_mul, Matrix.mul_assoc, he, ← hz]
  have hl := columnRank_mul_le_right W P
  rw [hmin _ hw] at hl
  have hn := columnRank_add_le_of_mul_eq_zero hp
  rw [Fintype.card_fin] at hn
  have he : R = 0 := eq_zero_of_columnRank_eq_zero (by omega)
  exact fun i => congrArg (fun M => M () i) he

theorem IndependentRowsOver.le_of_factorization {f : E →+* D} {Z : Matrix κ σ D}
    (hi : IndependentRowsOver f Z) (W : Matrix ι κ E) (V : Matrix ι μ E)
    (h : LinearMap.range (mulVecRight (W.map f * Z)) ≤
      LinearMap.range (mulVecRight (V.map f))) :
    LinearMap.range (mulVecRight W) ≤ LinearMap.range (mulVecRight V) := by
  obtain ⟨T, ht⟩ := (range_mulVecRight_le_iff _ _).mp h
  apply (range_mulVecRight_le_iff _ _).mpr
  apply exists_mul_of_left_annihilator
  intro Y hy
  apply hi.eq_zero
  rw [Matrix.map_mul, Matrix.mul_assoc, ht, ← Matrix.mul_assoc, ← Matrix.map_mul, hy,
    Matrix.map_zero _ (map_zero f), Matrix.zero_mul]

end B0192
