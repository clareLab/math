module

public import B0177.Comparison.Monoid

@[expose] public section

namespace B0177

open Matrix MatrixMonoid

universe u

variable {R : Type u} [Ring R]

def ofFinMat {m n : ℕ} (A : RM R m n) : FinMat R :=
  ⟨Fin m, Fin n, A⟩

theorem mk_ofFinMat_zero (m n : ℕ) : mk (ofFinMat (0 : RM R m n)) = 0 := by
  refine mk_eq_mk ?_ (MatrixLE.zero_le _)
  have h := MatrixLE.mul_le (0 : Matrix (Fin m) Empty R) (0 : Matrix Empty Empty R)
    (0 : Matrix Empty (Fin n) R)
  have e : (0 : Matrix (Fin m) Empty R) * (0 : Matrix Empty Empty R) *
      (0 : Matrix Empty (Fin n) R) = 0 := by
    simp
  rw [e] at h
  exact h

theorem mk_directSum {m n s t : ℕ} (A : RM R m n) (B : RM R s t) :
    mk (ofFinMat (directSum A B)) = mk (ofFinMat A) + mk (ofFinMat B) := by
  rw [mk_add]
  exact mk_eq_of_submatrix_equiv finSumFinEquiv.symm finSumFinEquiv.symm rfl

theorem le_mk_upperTriangular {m n s t : ℕ} (A : RM R m n) (C : RM R m t) (B : RM R s t) :
    MatrixMonoid.le (mk (ofFinMat A) + mk (ofFinMat B))
      (mk (ofFinMat (upperTriangular A C B))) := by
  rw [mk_add]
  have h₁ := MatrixLE.erase_le A C B
  have h₂ : MatrixLE (⟨Fin m ⊕ Fin s, Fin n ⊕ Fin t, fromBlocks A C 0 B⟩ : FinMat R)
      (ofFinMat (upperTriangular A C B)) := by
    refine MatrixLE.of_eq_submatrix finSumFinEquiv finSumFinEquiv ?_
    simp [ofFinMat, upperTriangular, Matrix.submatrix_submatrix]
  exact h₁.trans h₂

theorem mul_le_left {l m n : ℕ} (A : RM R l m) (B : RM R m n) :
    MatrixLE (ofFinMat (A * B)) (ofFinMat A) := by
  have h := MatrixLE.mul_le (1 : Matrix (Fin l) (Fin l) R) A B
  rwa [Matrix.one_mul] at h

theorem mul_le_right {l m n : ℕ} (A : RM R l m) (B : RM R m n) :
    MatrixLE (ofFinMat (A * B)) (ofFinMat B) := by
  have h := MatrixLE.mul_le A B (1 : Matrix (Fin n) (Fin n) R)
  rwa [Matrix.mul_one] at h

theorem exists_sylvesterRank_of_extension (S : AddSubmonoid (MatrixMonoid R))
    (v : MatrixMonoid R → ℝ) (hu : unit ∈ S) (hv1 : v unit = 1)
    (hadd : ∀ x ∈ S, ∀ y ∈ S, v (x + y) = v x + v y)
    (hmono : ∀ x ∈ S, ∀ y ∈ S, MatrixMonoid.le x y → v x ≤ v y) :
    ∃ r : SylvesterRank R, ∀ (m n : ℕ) (A : RM R m n), mk (ofFinMat A) ∈ S →
      r.rank A = v (mk (ofFinMat A)) := by
  obtain ⟨w, hwadd, hwmono, hwS⟩ :=
    exists_monotone_extension orderUnitPreorder S v hu hv1 hadd hmono
  have hw0 : w 0 = 0 := by
    have h := hwadd 0 0
    rw [add_zero] at h
    linarith
  refine ⟨⟨fun A => w (mk (ofFinMat A)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro m n A
    rw [← hw0]
    exact hwmono _ _ (orderUnitPreorder.zero_le _)
  · intro m n
    rw [mk_ofFinMat_zero, hw0]
  · change w unit = 1
    rw [hwS _ hu, hv1]
  · intro l m n A B
    exact hwmono _ _ (mul_le_left A B)
  · intro l m n A B
    exact hwmono _ _ (mul_le_right A B)
  · intro m n s t A B
    rw [mk_directSum, hwadd]
  · intro m n s t A C B
    rw [← hwadd]
    exact hwmono _ _ (le_mk_upperTriangular A C B)
  · intro m n A hA
    exact hwS _ hA

end B0177
