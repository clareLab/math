module

public import B0175.Chains.LineRepresentation
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

namespace B0175

open Polynomial Lueck

variable (S : Lueck.Setting) {K : Type*} [Field K]

theorem coefficientMatrix_mul_map_C (A : Matrix (Fin 2) (Fin 2) K[X])
    (N : Matrix (Fin 2) (Fin 2) K) (k : ℕ) :
    coefficientMatrix (A * N.map C) k = coefficientMatrix A k * N := by
  ext i j
  simp [coefficientMatrix, Matrix.mul_apply, coeff_mul_C]

theorem stepMatrix_mul_map_C {N N' Q : Matrix (Fin 2) (Fin 2) K} (h : N * Q = Q * N') :
    stepMatrix N * Q.map C = Q.map C * stepMatrix N' := by
  rw [stepMatrix_mul, stepMatrix, mul_add, mul_one, mul_smul_comm, ← Matrix.map_mul,
    ← Matrix.map_mul, h]

theorem coeff_eval₂_C_mul_X {F : Type*} [CommRing F] (φ : F →+* K) (c : K) (p : F[X]) (k : ℕ) :
    (p.eval₂ (C.comp φ) (C c * X)).coeff k = c ^ k * φ (p.coeff k) := by
  refine Polynomial.induction_on' p (fun p q hp hq => ?_) fun n a => ?_
  · simp [eval₂_add, hp, hq, mul_add]
  · rw [eval₂_monomial, RingHom.comp_apply, mul_pow, ← C_pow, ← mul_assoc, ← C_mul,
      coeff_C_mul_X_pow, coeff_monomial]
    by_cases h : k = n
    · subst h
      rw [ite_eq_left rfl, Finsupp.single_eq_same, mul_comm]
    · rw [ite_eq_right h]
      simp [Ne.symm h]

theorem coefficientMatrix_map_eval₂ {F : Type*} [CommRing F] (φ : F →+* K) (c : K)
    (A : Matrix (Fin 2) (Fin 2) F[X]) (k : ℕ) :
    coefficientMatrix (A.map (eval₂RingHom (C.comp φ) (C c * X))) k =
      c ^ k • (A.map fun q => q.coeff k).map φ := by
  ext i j
  simp [coefficientMatrix, coeff_eval₂_C_mul_X]

theorem rankOne_mul_frame_left (i a b : K) (hi : i * i = -1) :
    rankOne a a * !![i, 1; i * a, b] = (i * (a - b)) • (!![i, 1; i * a, b] * !![0, 1; 0, 0]) := by
  ext p q
  fin_cases p <;> fin_cases q <;> simp [rankOne, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | ring1 | linear_combination (b - a) * hi | linear_combination a * (b - a) * hi

theorem rankOne_mul_frame_right (i a b : K) :
    rankOne b b * !![i, 1; i * a, b] = (i * (a - b)) • (!![i, 1; i * a, b] * !![0, 0; 1, 0]) := by
  ext p q
  fin_cases p <;> fin_cases q <;> simp [rankOne, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem exists_mul_self_eq_neg_one : ∃ i : S.F, i * i = -1 := by
  have hcard : Fintype.card S.F % 4 ≠ 3 := by
    rw [S.card_F, Nat.pow_mod]
    have h4 : S.h % 4 < 4 := Nat.mod_lt _ (by norm_num)
    generalize S.h % 4 = r at h4 ⊢
    interval_cases r <;> norm_num
  obtain ⟨i, hi⟩ := FiniteField.isSquare_neg_one_iff.2 hcard
  exact ⟨i, hi.symm⟩

def frobeniusPower : S.F →+ S.F where
  toFun t := t ^ S.h
  map_zero' := zero_pow S.h_ne_zero
  map_add' := S.add_pow_h

variable (K) [Algebra S.F K] {P : Type*}

def letterCoefficient : P × Bool → S.F →+ K
  | (_, false) => (algebraMap S.F K).toAddMonoidHom.comp (frobeniusPower S)
  | (_, true) => (algebraMap S.F K).toAddMonoidHom

theorem letterCoefficient_injective (f : P × Bool) :
    Function.Injective (letterCoefficient S K f) := by
  rcases f with ⟨x, _ | _⟩
  · refine (injective_iff_map_eq_zero _).2 fun t ht => ?_
    have h : algebraMap S.F K (t ^ S.h) = 0 := ht
    rw [map_eq_zero] at h
    exact (pow_eq_zero_iff S.h_ne_zero).1 h
  · exact (algebraMap S.F K).injective

variable {K}

def crossEmbedding (x y : P) : S.G →* Monoid.CoprodI fun _ : P × Bool => Multiplicative S.F :=
  Monoid.Coprod.lift
    (Monoid.CoprodI.of (M := fun _ : P × Bool => Multiplicative S.F) (i := (x, false)))
    (Monoid.CoprodI.of (M := fun _ : P × Bool => Multiplicative S.F) (i := (y, true)))

theorem lineRepresentation_crossEmbedding_u₁ (ℓ : P × Bool → K) (x y : P) (t : S.F) :
    (lineRepresentation (letterCoefficient S K) ℓ (crossEmbedding S x y (S.u₁ t)) :
      Matrix (Fin 2) (Fin 2) K[X]) =
      stepMatrix (algebraMap S.F K (t ^ S.h) • rankOne (ℓ (x, false)) (ℓ (x, false))) := by
  simp only [crossEmbedding, Setting.u₁, Monoid.Coprod.lift_apply_inl, lineRepresentation_of];
    rfl

theorem lineRepresentation_crossEmbedding_u₂ (ℓ : P × Bool → K) (x y : P) (t : S.F) :
    (lineRepresentation (letterCoefficient S K) ℓ (crossEmbedding S x y (S.u₂ t)) :
      Matrix (Fin 2) (Fin 2) K[X]) =
      stepMatrix (algebraMap S.F K t • rankOne (ℓ (y, true)) (ℓ (y, true))) := by
  simp only [crossEmbedding, Setting.u₂, Monoid.Coprod.lift_apply_inr, lineRepresentation_of];
    rfl

theorem map_toMatrix_u₁ (c : K) (t : S.F) :
    (S.toMatrix (S.u₁ t)).val.map (eval₂RingHom (C.comp (algebraMap S.F K)) (C c * X)) =
      stepMatrix ((algebraMap S.F K (t ^ S.h) * c) • !![0, 1; 0, 0]) := by
  rw [Setting.toMatrix_u₁]
  refine Matrix.ext fun p q => ?_
  fin_cases p <;> fin_cases q <;>
    simp [stepMatrix, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X, map_pow]; ring

theorem map_toMatrix_u₂ (c : K) (t : S.F) :
    (S.toMatrix (S.u₂ t)).val.map (eval₂RingHom (C.comp (algebraMap S.F K)) (C c * X)) =
      stepMatrix ((algebraMap S.F K t * c) • !![0, 0; 1, 0]) := by
  rw [Setting.toMatrix_u₂]
  refine Matrix.ext fun p q => ?_
  fin_cases p <;> fin_cases q <;>
    simp [stepMatrix, eval₂_mul, eval₂_C, eval₂_X]; ring

theorem ker_crossEmbedding (ℓ : P × Bool → K) {x y : P} (hxy : ℓ (x, false) ≠ ℓ (y, true))
    (m : ℕ) :
    ((reductionModPow m).comp ((lineRepresentation (letterCoefficient S K) ℓ).comp
      (crossEmbedding S x y))).ker = S.N m := by
  obtain ⟨i₀, hi₀⟩ := exists_mul_self_eq_neg_one S
  obtain ⟨i, hi_def⟩ : ∃ i, algebraMap S.F K i₀ = i := ⟨_, rfl⟩
  have hi : i * i = -1 := by rw [← hi_def, ← map_mul, hi₀, map_neg, map_one]
  have hi0 : i ≠ 0 := fun h => by
    rw [h, zero_mul] at hi
    exact one_ne_zero (neg_eq_zero.1 hi.symm)
  obtain ⟨a, ha⟩ : ∃ a, ℓ (x, false) = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, ℓ (y, true) = b := ⟨_, rfl⟩
  rw [ha, hb] at hxy
  have hc : i * (a - b) ≠ 0 := mul_ne_zero hi0 (sub_ne_zero.2 hxy)
  let A : S.G → Matrix (Fin 2) (Fin 2) K[X] := fun g =>
    (lineRepresentation (letterCoefficient S K) ℓ (crossEmbedding S x y g) : Matrix _ _ _)
  let B : S.G → Matrix (Fin 2) (Fin 2) K[X] := fun g =>
    (S.toMatrix g).val.map (eval₂RingHom (C.comp (algebraMap S.F K)) (C (i * (a - b)) * X))
  have hA : ∀ g g', A (g * g') = A g * A g' := fun g g' => by simp [A]
  have hB : ∀ g g', B (g * g') = B g * B g' := fun g g' => by
    simp only [B, map_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.map_mul]
  have gen₁ : ∀ t, A (S.u₁ t) * (!![i, 1; i * a, b] : Matrix (Fin 2) (Fin 2) K).map C =
      (!![i, 1; i * a, b] : Matrix (Fin 2) (Fin 2) K).map C * B (S.u₁ t) := fun t => by
    simp only [A, B, lineRepresentation_crossEmbedding_u₁, map_toMatrix_u₁, ha]
    apply stepMatrix_mul_map_C
    rw [smul_mul_assoc, rankOne_mul_frame_left i a b hi, smul_smul, mul_smul_comm]
  have gen₂ : ∀ t, A (S.u₂ t) * (!![i, 1; i * a, b] : Matrix (Fin 2) (Fin 2) K).map C =
      (!![i, 1; i * a, b] : Matrix (Fin 2) (Fin 2) K).map C * B (S.u₂ t) := fun t => by
    simp only [A, B, lineRepresentation_crossEmbedding_u₂, map_toMatrix_u₂, hb]
    apply stepMatrix_mul_map_C
    rw [smul_mul_assoc, rankOne_mul_frame_right i a b, smul_smul, mul_smul_comm]
  have key : ∀ g, A g * (!![i, 1; i * a, b] : Matrix (Fin 2) (Fin 2) K).map C =
      (!![i, 1; i * a, b] : Matrix (Fin 2) (Fin 2) K).map C * B g := by
    intro g
    induction g using Setting.walk_induction with
    | one => simp [A, B]
    | row g t ih => rw [hA, mul_assoc, gen₁, ← mul_assoc, ih, mul_assoc, ← hB]
    | column g t ih => rw [hA, mul_assoc, gen₂, ← mul_assoc, ih, mul_assoc, ← hB]
  have hcoef : ∀ g k, coefficientMatrix (A g) k * !![i, 1; i * a, b] =
      !![i, 1; i * a, b] * ((i * (a - b)) ^ k • (Setting.term g k).map (algebraMap S.F K)) := by
    intro g k
    have h := congrArg (fun M => coefficientMatrix M k) (key g)
    simp only [coefficientMatrix_mul_map_C, coefficientMatrix_map_C_mul] at h
    rw [h]
    congr 1
    exact coefficientMatrix_map_eval₂ _ _ _ k
  have hQ : IsUnit (!![i, 1; i * a, b] : Matrix (Fin 2) (Fin 2) K) := by
    refine (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 ?_)
    rw [Matrix.det_fin_two_of, show i * b - 1 * (i * a) = i * (b - a) by ring]
    exact mul_ne_zero hi0 (sub_ne_zero.2 hxy.symm)
  have h1 : ∀ k, coefficientMatrix (A 1) k =
      coefficientMatrix ((1 : (Matrix (Fin 2) (Fin 2) K[X])ˣ) : Matrix (Fin 2) (Fin 2) K[X]) k :=
    fun k => by simp [A]
  ext g
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.comp_apply, ← map_one (reductionModPow m),
    reductionModPow_eq_iff, Setting.mem_N]
  refine forall₂_congr fun k _ => ?_
  change coefficientMatrix (A g) k = _ ↔ _
  rw [← h1]
  constructor
  · intro h
    have h' := hcoef g k
    rw [h, hcoef 1 k] at h'
    exact (Matrix.map_injective (algebraMap S.F K).injective
      (smul_right_injective _ (pow_ne_zero k hc) (hQ.mul_left_cancel h'))).symm
  · intro h
    apply hQ.mul_right_cancel
    rw [hcoef g k, hcoef 1 k, h]

end B0175
