module

public import B0203.Regular

@[expose] public noncomputable section

namespace B0203

open B0177 B0177.RankProfile B0179 B0179.RankProfile Matrix

universe u v

section Profiles

variable {R : Type u} [Ring R] (r : SylvesterRank R) {N m : ℕ}

theorem profile_mul_leftInverse {n : Fin N → ℕ} (A : ∀ i, RM R m (n i))
    (P : ∀ i, RM R (n i) m) (hP : ∀ i, P i * A i = 1) :
    profile r (n := fun _ => m) (fun i => A i * P i) = profile r A := by
  refine le_antisymm (profile_le r (n := fun _ => m) (fun i => A i * P i) A P fun i => rfl) ?_
  exact profile_le r A (l := fun _ => m) (fun i => A i * P i) A fun i => by
    rw [Matrix.mul_assoc, hP, Matrix.mul_one]

theorem mul_leftInverse_idempotent {k : ℕ} (A : RM R m k) (P : RM R k m) (hP : P * A = 1) :
    A * P * (A * P) = A * P := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc P, hP, Matrix.one_mul]

theorem profile_submatrix {m' : ℕ} {n l : Fin N → ℕ} (A : ∀ i, RM R m (n i))
    (e : Fin m' ≃ Fin m) (g : ∀ i, Fin (l i) ≃ Fin (n i)) :
    profile r (n := l) (fun i => (A i).submatrix e (g i)) = profile r A := by
  funext S
  have h : columns (n := l) (fun i => (A i).submatrix e (g i)) S =
      (columns A S).submatrix e (Equiv.sigmaCongrRight g) := by
    ext j q
    simp [columns]
  calc profile r (n := l) (fun i => (A i).submatrix e (g i)) S
      = r.rankOn (columns (n := l) (fun i => (A i).submatrix e (g i)) S) :=
        (r.rankOn_eq _ (Equiv.refl _) _).symm
    _ = r.rankOn ((columns A S).submatrix e (Equiv.sigmaCongrRight g)) := by rw [h]
    _ = r.rankOn (columns A S) := r.rankOn_submatrix_equiv _ _ _
    _ = profile r A S := r.rankOn_eq _ (Equiv.refl _) _

end Profiles

namespace Circuit

variable {R : Type u} [Ring R] {n : ℕ}

def selector (k : Fin 3) : Matrix (Fin n) (B0179.Circuit.Space n) R :=
  fromCols (if k = 0 then 1 else 0) (fromCols (if k = 1 then 1 else 0) (if k = 2 then 1 else 0))

theorem selector_mul_blocks (k : Fin 3) (P Q S : RM R n n) :
    selector k * B0179.Circuit.blocks P Q S = ![P, Q, S] k := by
  fin_cases k <;> simp [selector, B0179.Circuit.blocks, fromCols_mul_fromRows]

variable (C : B0179.Circuit)

def labelBlock : C.Label → Fin 3
  | Sum.inl i => i
  | Sum.inr (Sum.inl (p, _)) => B0179.Circuit.source p
  | Sum.inr (Sum.inr _) => 0

theorem selector_mul_labelMatrix (x : Fin C.names → RM R n n) (l : C.Label) :
    selector (R := R) (n := n) (labelBlock C l) * C.labelMatrix x l = 1 := by
  rcases l with i | ⟨p, a⟩ | g
  · fin_cases i <;> simp [labelBlock, B0179.Circuit.labelMatrix, selector_mul_blocks]
  · fin_cases p <;> simp [labelBlock, B0179.Circuit.labelMatrix, selector_mul_blocks,
      B0179.Circuit.source]
  · simp [labelBlock, B0179.Circuit.labelMatrix, selector_mul_blocks]

def leftInverse (i : Fin C.size) : RM R n (n + (n + n)) :=
  (selector (R := R) (labelBlock C (C.index.symm i))).submatrix id (B0179.Circuit.spaceEquiv n)

theorem leftInverse_mul (x : Fin C.names → RM R n n) (i : Fin C.size) :
    leftInverse (R := R) (n := n) C i * C.matrixConfiguration x i = 1 := by
  rw [leftInverse, B0179.Circuit.matrixConfiguration, B0179.Circuit.configuration,
    Matrix.submatrix_mul_equiv, selector_mul_labelMatrix, Matrix.submatrix_id_id]

def idempotentConfiguration (x : Fin C.names → RM R n n) (i : Fin C.size) :
    RM R (n + (n + n)) (n + (n + n)) :=
  C.matrixConfiguration x i * leftInverse C i

theorem idempotentConfiguration_idempotent (x : Fin C.names → RM R n n) (i : Fin C.size) :
    idempotentConfiguration C x i * idempotentConfiguration C x i =
      idempotentConfiguration C x i :=
  mul_leftInverse_idempotent _ _ (leftInverse_mul C x i)

theorem profile_idempotentConfiguration (r : SylvesterRank R) (x : Fin C.names → RM R n n) :
    profile r (n := fun _ => n + (n + n)) (idempotentConfiguration C x) =
      profile r (C.matrixConfiguration x) :=
  profile_mul_leftInverse r _ _ (leftInverse_mul C x)

variable {S : Type v} [Ring S] (f : R →+* S)

theorem selector_map (k : Fin 3) : (selector (R := R) (n := n) k).map f = selector k := by
  fin_cases k <;> simp [selector, fromCols_map, Matrix.map_one _ (map_zero f) (map_one f),
    Matrix.map_zero _ (map_zero f)]

theorem labelMatrix_map (x : Fin C.names → RM R n n) (l : C.Label) :
    (C.labelMatrix x l).map f = C.labelMatrix (fun a => (x a).map f) l := by
  rcases l with i | ⟨p, a⟩ | g
  · fin_cases i <;> simp [B0179.Circuit.labelMatrix, B0179.Circuit.blocks, fromRows_map,
      Matrix.map_one _ (map_zero f) (map_one f), Matrix.map_zero _ (map_zero f)]
  · fin_cases p <;> simp [B0179.Circuit.labelMatrix, B0179.Circuit.blocks, fromRows_map,
      Matrix.map_one _ (map_zero f) (map_one f), Matrix.map_zero _ (map_zero f),
      Matrix.map_neg _ (map_neg f)]
  · simp [B0179.Circuit.labelMatrix, B0179.Circuit.blocks, fromRows_map,
      Matrix.map_one _ (map_zero f) (map_one f), Matrix.map_neg _ (map_neg f)]

theorem idempotentConfiguration_map (x : Fin C.names → RM R n n) (i : Fin C.size) :
    (idempotentConfiguration C x i).map f =
      idempotentConfiguration C (fun a => (x a).map f) i := by
  rw [idempotentConfiguration, idempotentConfiguration, Matrix.map_mul,
    B0179.Circuit.matrixConfiguration, B0179.Circuit.matrixConfiguration,
    B0179.Circuit.configuration, B0179.Circuit.configuration, ← Matrix.submatrix_map,
    labelMatrix_map, leftInverse, leftInverse, ← Matrix.submatrix_map, selector_map]

end Circuit

end B0203
