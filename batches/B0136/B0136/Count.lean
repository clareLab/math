module

public import B0136.DeterminantDegree
public import B0136.PolynomialNonzeros
public import B0136.Existence

@[expose] public section

namespace B0136

open MvPolynomial Finset Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def genericMatrix :
    Matrix (Plane × ι) (Plane × ι) (MvPolynomial ((Plane × ι) × (Plane × ι)) (ZMod 2)) :=
  Matrix.of fun r c => X (r, c)

def affineHyperplanes : Finset (Space × ZMod 2) := univ.filter fun p => p.1 ≠ 0

noncomputable def projectionPolynomial (ι : Type*) [Fintype ι] [DecidableEq ι] :
    MvPolynomial ((Plane × ι) × (Plane × ι)) (ZMod 2) :=
  ∏ p ∈ affineHyperplanes, (hyperplaneMatrix p.1 p.2 (genericMatrix (ι := ι))).det

theorem eval_projectionPolynomial (A : Matrix (Plane × ι) (Plane × ι) (ZMod 2)) :
    eval (fun rc => A rc.1 rc.2) (projectionPolynomial ι) =
      ∏ p ∈ affineHyperplanes, (hyperplaneMatrix p.1 p.2 A).det := by
  rw [projectionPolynomial, map_prod]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [RingHom.map_det]
  congr 1
  ext r c
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, hyperplaneMatrix, graphMatrix,
    genericMatrix, Matrix.of_apply]
  split_ifs <;> simp

theorem hyperplaneMatricesInvertible_iff (A : Matrix (Plane × ι) (Plane × ι) (ZMod 2)) :
    HyperplaneMatricesInvertible A ↔ eval (fun rc => A rc.1 rc.2) (projectionPolynomial ι) ≠ 0 := by
  rw [eval_projectionPolynomial, Finset.prod_ne_zero_iff]
  constructor
  · intro h p hp
    have hp' := (Finset.mem_filter.1 hp).2
    exact ((isUnit_iff_isUnit_det _).1 (h p.1 hp' p.2)).ne_zero
  · intro h t ht ε
    exact (isUnit_iff_isUnit_det _).2
      (isUnit_iff_ne_zero.2 (h (t, ε) (Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩)))

theorem sum_affineHyperplanes_card :
    ∑ p ∈ affineHyperplanes, ∑ q : Plane,
      (if (coordinateMap p.1 (p.2, q)).1 = 0 then 0 else 1) = 28 := by
  decide

theorem totalDegree_projectionPolynomial :
    (projectionPolynomial ι).totalDegree ≤ 28 * Fintype.card ι := by
  refine (totalDegree_finsetProd _ _).trans ?_
  have hrow : ∀ p : Space × ZMod 2,
      (hyperplaneMatrix p.1 p.2 (genericMatrix (ι := ι))).det.totalDegree ≤
        ∑ r : Plane × ι, (if (coordinateMap p.1 (p.2, r.1)).1 = 0 then 0 else 1) := by
    intro p
    apply totalDegree_det_le
    intro r c
    simp only [hyperplaneMatrix, graphMatrix, genericMatrix, Matrix.of_apply]
    split_ifs <;> simp [totalDegree_X]
  calc ∑ p ∈ affineHyperplanes, (hyperplaneMatrix p.1 p.2 (genericMatrix (ι := ι))).det.totalDegree
      ≤ ∑ p ∈ affineHyperplanes, ∑ r : Plane × ι,
          (if (coordinateMap p.1 (p.2, r.1)).1 = 0 then 0 else 1) :=
        Finset.sum_le_sum fun p _ => hrow p
    _ = Fintype.card ι * ∑ p ∈ affineHyperplanes, ∑ q : Plane,
          (if (coordinateMap p.1 (p.2, q)).1 = 0 then 0 else 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        split_ifs <;> simp
    _ = 28 * Fintype.card ι := by
        rw [sum_affineHyperplanes_card, mul_comm]

open Classical in
theorem two_pow_le_card_hyperplaneMatricesInvertible {n : ℕ} (hn : 3 ≤ n) :
    2 ^ (16 * n ^ 2) ≤ 2 ^ (28 * n) *
      #{A : Matrix (Plane × Fin n) (Plane × Fin n) (ZMod 2) | HyperplaneMatricesInvertible A} := by
  classical
  obtain ⟨A₀, hA₀⟩ := exists_hyperplaneMatricesInvertible hn
  have hne : ∃ a, eval a (projectionPolynomial (Fin n)) ≠ 0 :=
    ⟨_, (hyperplaneMatricesInvertible_iff A₀).1 hA₀⟩
  have hdeg : (projectionPolynomial (Fin n)).totalDegree ≤ 28 * n := by
    simpa using totalDegree_projectionPolynomial (ι := Fin n)
  have h := pow_le_pow_mul_card_eval_ne_zero_of_fintype (28 * n) _ hdeg hne
  have hcardσ : Fintype.card ((Plane × Fin n) × (Plane × Fin n)) = 16 * n ^ 2 := by
    simp [Fintype.card_prod]
    ring
  rw [hcardσ] at h
  have hc : #{a : (Plane × Fin n) × (Plane × Fin n) → ZMod 2 |
      eval a (projectionPolynomial (Fin n)) ≠ 0} =
      #{A : Matrix (Plane × Fin n) (Plane × Fin n) (ZMod 2) | HyperplaneMatricesInvertible A} := by
    refine Finset.card_bij (fun a _ => Matrix.of fun r c => a (r, c)) ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rw [hyperplaneMatricesInvertible_iff]
      exact ha
    · intro a _ b _ hab
      funext rc
      exact congrFun (congrFun hab rc.1) rc.2
    · intro A hA
      refine ⟨fun rc => A rc.1 rc.2, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
        exact (hyperplaneMatricesInvertible_iff A).1 hA
      · rfl
  rw [hc] at h
  exact h

end B0136
