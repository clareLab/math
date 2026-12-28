module

public import B0174.Abelian.RankInstability
public import B0174.Abelian.WordDistance
public import Mathlib.GroupTheory.FreeGroup.Reduce

@[expose] public section

namespace B0174

open Matrix Module B0038 Statements

noncomputable section

universe u

section Ranks

variable {F : Type*} [Field F]

theorem rank_add_le_add {M : ℕ} (A B : Matrix (Fin M) (Fin M) F) :
    (A + B).rank ≤ A.rank + B.rank := by
  have h := rk_add_le (toLin' A) (toLin' B)
  rw [← map_add] at h
  exact h

theorem rank_sub_le_add {M : ℕ} (A B : Matrix (Fin M) (Fin M) F) :
    (A - B).rank ≤ A.rank + B.rank := by
  rw [sub_eq_add_neg]
  refine (rank_add_le_add A (-B)).trans ?_
  have : (-B).rank = B.rank := by
    rw [show -B = 0 - B by rw [zero_sub], rank_sub_comm, sub_zero]
  rw [this]

theorem rank_unit_mul {M : ℕ} (U : (Matrix (Fin M) (Fin M) F)ˣ) (A : Matrix (Fin M) (Fin M) F) :
    ((U : Matrix (Fin M) (Fin M) F) * A).rank = A.rank := by
  refine le_antisymm (Matrix.rank_mul_le_right _ _) ?_
  have h := Matrix.rank_mul_le_right ((U⁻¹ : (Matrix (Fin M) (Fin M) F)ˣ) :
    Matrix (Fin M) (Fin M) F) ((U : Matrix (Fin M) (Fin M) F) * A)
  rwa [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul] at h

theorem rank_mul_unit {M : ℕ} (A : Matrix (Fin M) (Fin M) F) (U : (Matrix (Fin M) (Fin M) F)ˣ) :
    (A * (U : Matrix (Fin M) (Fin M) F)).rank = A.rank := by
  refine le_antisymm (Matrix.rank_mul_le_left _ _) ?_
  have h := Matrix.rank_mul_le_left (A * (U : Matrix (Fin M) (Fin M) F))
    ((U⁻¹ : (Matrix (Fin M) (Fin M) F)ˣ) : Matrix (Fin M) (Fin M) F)
  rwa [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] at h

def glDist (F : Type*) [Field F] (M : ℕ) (u v : Matrix.GeneralLinearGroup (Fin M) F) : ℕ :=
  ((u : Matrix (Fin M) (Fin M) F) - v).rank

theorem isBiInvariant_glDist (M : ℕ) : IsBiInvariantDistance (glDist F M) where
  self u := by simp [glDist]
  symm u v := rank_sub_comm _ _
  triangle u v w := by
    unfold glDist
    rw [show (u : Matrix (Fin M) (Fin M) F) - w = (u - v) + (v - w) by abel]
    exact rank_add_le_add _ _
  left x u v := by
    unfold glDist
    rw [Units.val_mul, Units.val_mul, ← Matrix.mul_sub, rank_unit_mul]
  right x u v := by
    unfold glDist
    rw [Units.val_mul, Units.val_mul, ← Matrix.sub_mul, rank_mul_unit]

theorem pad_self {M : ℕ} (A : Matrix (Fin M) (Fin M) F) : pad M A = A := by
  ext i j
  simp [pad]

theorem rank_pad {n M : ℕ} (hnM : n ≤ M) (A : Matrix (Fin n) (Fin n) F) :
    (pad M A).rank = A.rank := by
  have h : (pad M A).rank = rk (toLin' (pad M A)) := rfl
  have hinj : Function.Injective (padExt (K := F) hnM) := fun x y hxy => by
    rw [← padRes_padExt_apply hnM x, ← padRes_padExt_apply hnM y, hxy]
  have hsurj : Function.Surjective (padRes (K := F) hnM) := fun x =>
    ⟨padExt hnM x, padRes_padExt_apply hnM x⟩
  rw [h, toLin'_pad hnM, rk_comp_comp_eq _ hinj _ hsurj]
  rfl

theorem pad_one_eq_diagonal (M n : ℕ) :
    pad M (1 : Matrix (Fin n) (Fin n) F) =
      Matrix.diagonal fun i : Fin M => if (i : ℕ) < n then 1 else 0 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases hi : (i : ℕ) < n <;> simp [pad, hi]
  · have hv : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
    simp [pad, hij, hv]

theorem rank_pad_one_sub_pad_one (M n n' : ℕ) :
    (pad M (1 : Matrix (Fin n) (Fin n) F) - pad M (1 : Matrix (Fin n') (Fin n') F)).rank ≤
      max n n' - min n n' := by
  classical
  rw [pad_one_eq_diagonal, pad_one_eq_diagonal, Matrix.diagonal_sub, Matrix.rank_diagonal]
  have hcard : Fintype.card {i : Fin M // (if (i : ℕ) < n then (1 : F) else 0) -
      (if (i : ℕ) < n' then 1 else 0) ≠ 0} ≤ Fintype.card (Fin (max n n' - min n n')) := by
    refine Fintype.card_le_of_injective (fun i => ⟨(i.1 : ℕ) - min n n', ?_⟩) ?_
    · have hi := i.2
      by_cases h1 : (i.1 : ℕ) < n <;> by_cases h2 : (i.1 : ℕ) < n' <;> simp [h1, h2] at hi <;>
        omega
    · intro i j hij
      have hi := i.2
      have hj := j.2
      simp only [Fin.mk.injEq] at hij
      have key : ∀ x : {i : Fin M // (if (i : ℕ) < n then (1 : F) else 0) -
          (if (i : ℕ) < n' then 1 else 0) ≠ 0}, min n n' ≤ (x.1 : ℕ) := by
        intro x
        have hx := x.2
        by_cases h1 : (x.1 : ℕ) < n <;> by_cases h2 : (x.1 : ℕ) < n' <;> simp [h1, h2] at hx <;>
          omega
      have ki := key i
      have kj := key j
      exact Subtype.ext (Fin.ext (by omega))
  simpa using hcard

theorem card_sub_le_rank_pad_sub {n n' M : ℕ} (hnM : n ≤ M) (hn'M : n' ≤ M)
    (A : Matrix (Fin n) (Fin n) F) (B : Matrix (Fin n') (Fin n') F) (hA : IsUnit A)
    (hB : IsUnit B) : max n n' - min n n' ≤ (pad M A - pad M B).rank := by
  have hrA : (pad M A).rank = n := by
    rw [rank_pad hnM, Matrix.rank_of_isUnit A hA, Fintype.card_fin]
  have hrB : (pad M B).rank = n' := by
    rw [rank_pad hn'M, Matrix.rank_of_isUnit B hB, Fintype.card_fin]
  have h1 := rank_add_le_add (pad M A - pad M B) (pad M B)
  rw [sub_add_cancel, hrA, hrB] at h1
  have h2 := rank_add_le_add (pad M B - pad M A) (pad M A)
  rw [sub_add_cancel, hrA, hrB, rank_sub_comm] at h2
  omega

def padOne (M : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) F) : Matrix (Fin M) (Fin M) F :=
  pad M A + (1 - pad M (1 : Matrix (Fin n) (Fin n) F))

theorem padOne_mul {n M : ℕ} (hnM : n ≤ M) (A B : Matrix (Fin n) (Fin n) F) :
    padOne M (A * B) = padOne M A * padOne M B := by
  have h1 : pad M A * pad M (1 : Matrix (Fin n) (Fin n) F) = pad M A := by
    rw [← pad_mul hnM, Matrix.mul_one]
  have h2 : pad M (1 : Matrix (Fin n) (Fin n) F) * pad M B = pad M B := by
    rw [← pad_mul hnM, Matrix.one_mul]
  have h3 : pad M (1 : Matrix (Fin n) (Fin n) F) * pad M (1 : Matrix (Fin n) (Fin n) F) =
      pad M (1 : Matrix (Fin n) (Fin n) F) := by
    rw [← pad_mul hnM, Matrix.mul_one]
  unfold padOne
  rw [pad_mul hnM]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    Matrix.one_mul, h1, h2, h3]
  abel

theorem padOne_one {n M : ℕ} : padOne M (1 : Matrix (Fin n) (Fin n) F) = 1 := by
  simp [padOne]

def padOneHom {n M : ℕ} (hnM : n ≤ M) : Matrix (Fin n) (Fin n) F →* Matrix (Fin M) (Fin M) F where
  toFun := padOne M
  map_one' := padOne_one
  map_mul' := padOne_mul hnM

theorem padOne_sub_padOne {n M : ℕ} (A B : Matrix (Fin n) (Fin n) F) :
    padOne M A - padOne M B = pad M (A - B) := by
  rw [padOne, padOne, pad_sub]
  abel

end Ranks

end

end B0174
