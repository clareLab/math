module

public import B0203.Configuration

@[expose] public noncomputable section

namespace B0203

open B0177 B0177.RankProfile B0179 B0179.RankProfile Matrix MatrixTest RingExpr TermSystem

universe u v

theorem equations_symm (j : Fin 5) : (Term.equations j).2 = (Term.equations j).1 := by
  revert j
  decide

theorem evaluate_regularityForm_configuration {R : Type u} [Ring R] (r : SylvesterRank R)
    (K : ℤ) {n : ℕ} (X J₀ J₁ : RM R n n) :
    evaluate (regularityForm K) (profile r (n := fun _ => n + n + (n + n + (n + n)))
      (Circuit.idempotentConfiguration circuit
        (assignment Term.equations (paddedTuple X J₀ J₁)))) =
    r.rank X + r.rank (X ^ 2) + 2 * r.rank ((X + 1) * J₀ - J₀ * X) +
      2 * r.rank ((X + 1) * J₁ - J₁ * X) - r.rank (concatCols (J₀ * X) (J₁ * X)) := by
  rw [Circuit.profile_idempotentConfiguration, evaluate_regularityForm, ← rank_eval_paddedTuple]
  have hΔ := evaluate_defect Term.equations (paddedTuple X J₀ J₁) r
  simp only [equations_symm, sub_self, r.rank_zero, Finset.sum_const_zero] at hΔ
  simp only [termRankForm]
  rw [hΔ, evaluate_rankForm Term.equations _ r mem_x,
    evaluate_rankForm Term.equations _ r mem_square,
    evaluate_rankForm Term.equations _ r mem_twistedCommutator_one,
    evaluate_rankForm Term.equations _ r mem_twistedCommutator_two,
    evaluate_rankForm Term.equations _ r mem_combination, mul_zero, add_zero]

def testTuple (R : Type u) [Ring R] (p : ℕ) : Fin 4 → RM R (size p + size p) (size p + size p) :=
  paddedTuple (level R p) (dyadic R p 0) (dyadic R p 1)

def testConfiguration (R : Type u) [Ring R] (p : ℕ) :
    Fin circuit.size → RM R (size p + size p + (size p + size p + (size p + size p)))
      (size p + size p + (size p + size p + (size p + size p))) :=
  Circuit.idempotentConfiguration circuit (assignment Term.equations (testTuple R p))

theorem six_mul (k : ℕ) : 6 * k = k + k + (k + k + (k + k)) := by omega

def integerIdempotents (p : ℕ) (i : Fin circuit.size) :
    RM ℤ (6 * (2 ^ (p + 1) - 1)) (6 * (2 ^ (p + 1) - 1)) :=
  (testConfiguration ℤ p i).submatrix (finCongr (six_mul _)) (finCongr (six_mul _))

theorem integerIdempotents_idempotent (p : ℕ) (i : Fin circuit.size) :
    integerIdempotents p i * integerIdempotents p i = integerIdempotents p i := by
  rw [integerIdempotents, Matrix.submatrix_mul_equiv, testConfiguration,
    Circuit.idempotentConfiguration_idempotent]

variable {R : Type u} [Ring R]

theorem level_map (p : ℕ) : (Int.castRingHom R).mapMatrix (level ℤ p) = level R p := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, level, Matrix.diagonal_apply]
  split_ifs <;> simp

theorem dyadic_map (p b : ℕ) : (Int.castRingHom R).mapMatrix (dyadic ℤ p b) = dyadic R p b := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, dyadic, Matrix.of_apply]
  split_ifs <;> simp

theorem testTuple_map (p : ℕ) (i : Fin 4) :
    (Int.castRingHom R).mapMatrix (testTuple ℤ p i) = testTuple R p i := by
  rw [testTuple, paddedTuple_map, level_map, dyadic_map, dyadic_map]
  rfl

theorem integerIdempotents_map (p : ℕ) (i : Fin circuit.size) :
    (integerIdempotents p i).map (Int.castRingHom R) =
      (testConfiguration R p i).submatrix (finCongr (six_mul _)) (finCongr (six_mul _)) := by
  rw [integerIdempotents, ← Matrix.submatrix_map, testConfiguration, testConfiguration,
    Circuit.idempotentConfiguration_map]
  congr 2
  funext a
  rw [assignment, assignment]
  change (Int.castRingHom R).mapMatrix _ = _
  rw [← eval_map]
  congr 1
  funext k
  exact testTuple_map p k

theorem isRegular_of_integerIdempotents (r : SylvesterRank R) (K : ℤ)
    (h : ∀ p : ℕ, p.Prime → 0 ≤ evaluate (regularityForm K)
      (profile r (n := fun _ => 6 * (2 ^ (p + 1) - 1))
        fun i => (integerIdempotents p i).map (Int.castRingHom R))) :
    r.IsRegular := by
  rw [(matrixInequality.1 R r).2]
  intro p hp
  have hv := h p hp
  simp only [integerIdempotents_map] at hv
  rw [profile_submatrix r (testConfiguration R p) (finCongr (six_mul _))
    (fun _ => finCongr (six_mul _)), testConfiguration, testTuple,
    evaluate_regularityForm_configuration] at hv
  dsimp only
  linarith

end B0203
