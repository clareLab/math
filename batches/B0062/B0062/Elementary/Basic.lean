module

public import B0062.Statements.Main
public import GroupApproximation.Leavitt.ElementaryGroup
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.GroupTheory.Commutator.Basic

@[expose] public section

namespace B0062

open Statements Matrix GroupApproximation

open scoped commutatorElement

noncomputable section

section

variable {n : ℕ} {R : Type*} [Ring R]

theorem EL_eq_elementaryGroup (n : ℕ) (R : Type*) [Ring R] :
    EL n R = elementaryGroup (Fin n) R := by
  unfold EL elementaryGroup
  congr 1
  ext g
  constructor
  · rintro ⟨i, j, r, h, hg⟩
    exact ⟨i, j, h, r, Units.ext hg.symm⟩
  · rintro ⟨i, j, h, a, rfl⟩
    exact ⟨i, j, a, h, rfl⟩

def diagUnit (d : Fin n → Rˣ) : GL (Fin n) R where
  val := Matrix.diagonal fun i => (d i : R)
  inv := Matrix.diagonal fun i => (↑(d i)⁻¹ : R)
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    simp
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    simp

theorem diagUnit_val (d : Fin n → Rˣ) :
    ((diagUnit d : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) =
      Matrix.diagonal fun i => (d i : R) :=
  rfl

theorem diagUnit_mul (d d' : Fin n → Rˣ) : diagUnit d * diagUnit d' = diagUnit (d * d') := by
  apply Units.ext
  simp only [Units.val_mul, diagUnit_val, Matrix.diagonal_mul_diagonal, Pi.mul_apply]

theorem diagUnit_one : diagUnit (1 : Fin n → Rˣ) = 1 := by
  apply Units.ext
  simp [diagUnit_val]

theorem diagUnit_inv (d : Fin n → Rˣ) : (diagUnit d)⁻¹ = diagUnit d⁻¹ := by
  rw [eq_comm, eq_inv_iff_mul_eq_one, diagUnit_mul, inv_mul_cancel, diagUnit_one]

private theorem single_mul_single_eq (a b c d : Fin n) (r s : R) :
    Matrix.single a b r * Matrix.single c d s =
      if b = c then Matrix.single a d (r * s) else 0 := by
  split_ifs with h
  · subst h
    exact Matrix.single_mul_single_same r a b d s
  · exact Matrix.single_mul_single_of_ne r a b c h s

private theorem weyl_eq (i j : Fin n) (h : i ≠ j) (a b : R) (hab : a * b = -1)
    (hba : b * a = -1) :
    (1 + Matrix.single i j a) * (1 + Matrix.single j i b) * (1 + Matrix.single i j a) =
      1 + Matrix.single i j a + Matrix.single j i b + Matrix.single i i (-1) +
        Matrix.single j j (-1) := by
  have e1 : (1 + Matrix.single i j a) * (1 + Matrix.single j i b) * (1 + Matrix.single i j a) =
      1 + Matrix.single i j a + Matrix.single j i b + Matrix.single i j a +
        Matrix.single i j a * Matrix.single j i b + Matrix.single j i b * Matrix.single i j a +
        Matrix.single i j a * Matrix.single i j a +
        Matrix.single i j a * Matrix.single j i b * Matrix.single i j a := by
    noncomm_ring
  rw [e1]
  simp only [single_mul_single_eq, eq_self, h.symm, ↓reduceIte, hab, hba, neg_mul, one_mul,
    add_zero, ← Matrix.single_neg]
  abel

private theorem single_diag_eq (i j : Fin n) (h : i ≠ j) (u : Rˣ) :
    Matrix.diagonal (fun k => ((Function.update (Function.update (1 : Fin n → Rˣ) i u) j u⁻¹ k :
        Rˣ) : R)) =
      1 + Matrix.single i i (-1) + Matrix.single j j (-1) + Matrix.single i i (u : R) +
        Matrix.single j j (↑u⁻¹ : R) := by
  ext a b
  simp only [Matrix.diagonal_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  by_cases hab : a = b
  · subst hab
    by_cases hai : a = i
    · subst hai
      simp [h, Ne.symm h]
    · by_cases haj : a = j
      · subst haj
        simp [Ne.symm hai]
      · simp [hai, haj, Ne.symm hai, Ne.symm haj]
  · have h1 : ¬ (i = a ∧ i = b) := fun h' => hab (h'.1.symm.trans h'.2)
    have h2 : ¬ (j = a ∧ j = b) := fun h' => hab (h'.1.symm.trans h'.2)
    simp [hab, h1, h2]

theorem whitehead (i j : Fin n) (h : i ≠ j) (u : Rˣ) :
    elementaryUnit i j h (u : R) * elementaryUnit j i h.symm (-(↑u⁻¹ : R)) *
        elementaryUnit i j h (u : R) *
        (elementaryUnit i j h (-1 : R) * elementaryUnit j i h.symm (1 : R) *
          elementaryUnit i j h (-1 : R)) =
      diagUnit (Function.update (Function.update 1 i u) j u⁻¹) := by
  apply Units.ext
  show (1 + Matrix.single i j (u : R)) * (1 + Matrix.single j i (-(↑u⁻¹ : R))) *
      (1 + Matrix.single i j (u : R)) *
      ((1 + Matrix.single i j (-1 : R)) * (1 + Matrix.single j i (1 : R)) *
        (1 + Matrix.single i j (-1 : R))) =
    Matrix.diagonal fun k =>
      ((Function.update (Function.update (1 : Fin n → Rˣ) i u) j u⁻¹ k : Rˣ) : R)
  rw [weyl_eq i j h (u : R) (-(↑u⁻¹ : R)) (by simp) (by simp),
    weyl_eq i j h (-1 : R) 1 (by simp) (by simp), single_diag_eq i j h u]
  simp only [add_mul, mul_add, one_mul, mul_one, single_mul_single_eq, eq_self, h, h.symm,
    ↓reduceIte, add_zero]
  simp only [mul_neg, neg_neg, mul_one,
    ← Matrix.single_neg]
  abel

theorem diagUnit_mem (i j : Fin n) (h : i ≠ j) (u : Rˣ) :
    diagUnit (Function.update (Function.update 1 i u) j u⁻¹) ∈ elementaryGroup (Fin n) R := by
  rw [← whitehead i j h u]
  refine Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ ?_ ?_) ?_)
    (Subgroup.mul_mem _ (Subgroup.mul_mem _ ?_ ?_) ?_) <;>
    exact elementaryUnit_mem _ _ _ _

theorem diagUnit_commutator (p q r : Fin n) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (u w : Rˣ) :
    ⁅diagUnit (Function.update (Function.update 1 p u) q u⁻¹),
        diagUnit (Function.update (Function.update 1 p w) r w⁻¹)⁆ =
      diagUnit (Function.update 1 p ⁅u, w⁆) := by
  rw [commutatorElement_def, diagUnit_inv, diagUnit_inv, diagUnit_mul, diagUnit_mul, diagUnit_mul]
  congr 1
  funext k
  simp only [Pi.mul_apply, Pi.inv_apply, Function.update_apply, Pi.one_apply]
  by_cases hkp : k = p
  · subst hkp
    simp [hpq, hpr, commutatorElement_def]
  · by_cases hkq : k = q
    · subst hkq
      simp [hkp, hqr]
    · by_cases hkr : k = r
      · subst hkr
        simp [hkp, hkq]
      · simp [hkp, hkq, hkr]

theorem diagUnit_commutator_mem (p q r : Fin n) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (u w : Rˣ) : diagUnit (Function.update 1 p ⁅u, w⁆) ∈ elementaryGroup (Fin n) R := by
  rw [← diagUnit_commutator p q r hpq hpr hqr u w, commutatorElement_def]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (diagUnit_mem p q hpq u)
    (diagUnit_mem p r hpr w)) (Subgroup.inv_mem _ (diagUnit_mem p q hpq u)))
    (Subgroup.inv_mem _ (diagUnit_mem p r hpr w))

theorem scalar_commutator_mem (u w : Rˣ) :
    diagUnit (fun _ : Fin 3 => ⁅u, w⁆) ∈ elementaryGroup (Fin 3) R := by
  have h : (fun _ : Fin 3 => ⁅u, w⁆) = Function.update (1 : Fin 3 → Rˣ) 0 ⁅u, w⁆ *
      Function.update (1 : Fin 3 → Rˣ) 1 ⁅u, w⁆ * Function.update (1 : Fin 3 → Rˣ) 2 ⁅u, w⁆ := by
    funext k
    fin_cases k <;> simp
  rw [h, ← diagUnit_mul, ← diagUnit_mul]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _
    (diagUnit_commutator_mem (0 : Fin 3) 1 2 (by decide) (by decide) (by decide) u w)
    (diagUnit_commutator_mem (1 : Fin 3) 0 2 (by decide) (by decide) (by decide) u w))
    (diagUnit_commutator_mem (2 : Fin 3) 0 1 (by decide) (by decide) (by decide) u w)

theorem diagUnit_conj_elementaryUnit (d : Fin n → Rˣ) (i j : Fin n) (h : i ≠ j) (r : R) :
    diagUnit d * elementaryUnit i j h r * (diagUnit d)⁻¹ =
      elementaryUnit i j h ((d i : R) * r * (↑(d j)⁻¹ : R)) := by
  apply Units.ext
  rw [diagUnit_inv]
  show Matrix.diagonal (fun k => (d k : R)) * (1 + Matrix.single i j r) *
      Matrix.diagonal (fun k => ((d⁻¹ k : Rˣ) : R)) =
    1 + Matrix.single i j ((d i : R) * r * (↑(d j)⁻¹ : R))
  ext a b
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.add_apply, Matrix.one_apply,
    Matrix.single_apply, Pi.inv_apply]
  by_cases hab : a = b
  · subst hab
    have hai : ¬ (i = a ∧ j = a) := fun h' => h (h'.1.trans h'.2.symm)
    simp [hai]
  · by_cases hij : i = a ∧ j = b
    · obtain ⟨rfl, rfl⟩ := hij
      simp [hab]
    · simp [hab, hij]

end

end

end B0062
