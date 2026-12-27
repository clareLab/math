module

public import B0164.Invertible
public import B0164.Statements.Main
public import B0050.Main
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

namespace B0164

open B0099

universe u

variable {F : Type*} [Field F]

def companion₂ : Matrix (Fin 2) (Fin 2) F := !![0, -1; 1, 1]

theorem isUnit_companion₂ : IsUnit (companion₂ : Matrix (Fin 2) (Fin 2) F) := by
  rw [Matrix.isUnit_iff_isUnit_det, companion₂, Matrix.det_fin_two_of]
  norm_num

theorem isUnit_companion₂_sub_one :
    IsUnit ((companion₂ : Matrix (Fin 2) (Fin 2) F) - 1) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
  norm_num [companion₂, Matrix.one_apply]

def companionSum₂ (s : ℕ) : Matrix (Fin (2 * s)) (Fin (2 * s)) F :=
  Matrix.reindexAlgEquiv F F finProdFinEquiv
    (Matrix.blockDiagonalRingHom (Fin 2) (Fin s) F fun _ => companion₂)

theorem isUnit_companionSum₂ (s : ℕ) : IsUnit (companionSum₂ s : Matrix _ _ F) := by
  have h : IsUnit (fun _ : Fin s => (companion₂ : Matrix (Fin 2) (Fin 2) F)) :=
    Pi.isUnit_iff.mpr fun _ => isUnit_companion₂
  rw [companionSum₂]
  exact (h.map (Matrix.blockDiagonalRingHom (Fin 2) (Fin s) F)).map
    (Matrix.reindexAlgEquiv F F finProdFinEquiv)

theorem isUnit_companionSum₂_sub_one (s : ℕ) :
    IsUnit ((companionSum₂ s : Matrix _ _ F) - 1) := by
  have h : (companionSum₂ s : Matrix _ _ F) - 1 = Matrix.reindexAlgEquiv F F finProdFinEquiv
      (Matrix.blockDiagonalRingHom (Fin 2) (Fin s) F ((fun _ => companion₂) - 1)) := by
    rw [companionSum₂, map_sub, map_sub, map_one, map_one]
  have h1 : IsUnit ((fun _ : Fin s => (companion₂ : Matrix (Fin 2) (Fin 2) F)) - 1) :=
    Pi.isUnit_iff.mpr fun _ => isUnit_companion₂_sub_one
  rw [h]
  exact (h1.map (Matrix.blockDiagonalRingHom (Fin 2) (Fin s) F)).map
    (Matrix.reindexAlgEquiv F F finProdFinEquiv)

theorem invertibleNilpotentCentralizerDistance :
    ∀ (F : Type u) [Field F] (q s : ℕ), 1 ≤ q → 1 ≤ s →
      ∃ A B : Matrix (Fin (2 * s * q * (q + 1))) (Fin (2 * s * q * (q + 1))) F,
        minpoly F A = Polynomial.X ^ (2 * q) ∧ IsUnit B ∧ (A * B - B * A).rank = 2 * s ∧
        IsLeast {k : ℕ | ∃ B' : Matrix (Fin (2 * s * q * (q + 1))) (Fin (2 * s * q * (q + 1))) F,
          A * B' = B' * A ∧ (B - B').rank = k} (s * q * (q + 1)) ∧
        ∃ B' : Matrix (Fin (2 * s * q * (q + 1))) (Fin (2 * s * q * (q + 1))) F,
          IsUnit B' ∧ A * B' = B' * A ∧ (B - B').rank = s * q * (q + 1) := by
  intro F _ q s hq hs
  have h2 : 2 * s * q * (q + 1) / 2 = s * q * (q + 1) := by
    rw [show 2 * s * q * (q + 1) = 2 * (s * q * (q + 1)) by ring]
    exact Nat.mul_div_cancel_left _ two_pos
  obtain ⟨A, B, h1, h3, h4, h5, h6⟩ := invertible_centralizer_distance F q (2 * s) hq (by omega)
    (isUnit_companionSum₂ s) (isUnit_companionSum₂_sub_one s)
  rw [h2] at h5 h6
  exact ⟨A, B, h1, h3, h4, h5, h6⟩

theorem choose_two_two_mul_add_one (q : ℕ) : (2 * q + 1).choose 2 = q * (2 * q + 1) := by
  rw [Nat.choose_two_right, show 2 * q + 1 - 1 = 2 * q by omega,
    show (2 * q + 1) * (2 * q) = 2 * (q * (2 * q + 1)) by ring]
  exact Nat.mul_div_cancel_left _ two_pos

theorem centralizerDistanceFactor :
    ∀ (F : Type u) [Field F] (q : ℕ), 1 ≤ q →
      (∀ c h : ℝ, (∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) F), (minpoly F A).natDegree = 2 * q →
          IsUnit B → ∃ B' : Matrix (Fin n) (Fin n) F, A * B' = B' * A ∧
            ((B - B').rank : ℝ) ≤ c * (A * B - B * A).rank + h) →
        (q * (q + 1) : ℝ) / 2 ≤ c) ∧
      (∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) F), (minpoly F A).natDegree = 2 * q →
        ∃ B' : Matrix (Fin n) (Fin n) F, A * B' = B' * A ∧
          (B - B').rank ≤ q * (2 * q + 1) * (A * B - B * A).rank) ∧
      ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) F), (minpoly F A).natDegree = 2 * q → IsUnit B →
        ∃ B' : Matrix (Fin n) (Fin n) F, IsUnit B' ∧ A * B' = B' * A ∧
          (B - B').rank ≤ (2 * q + 2).choose 3 * (A * B - B * A).rank := by
  intro F _ q hq
  refine ⟨fun c h H => ?_, fun n A B hA => ?_, fun n A B hA hB => ?_⟩
  · by_contra hlt
    replace hlt := not_le.mp hlt
    have hδ : 0 < (q * (q + 1) : ℝ) - 2 * c := by linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (h / ((q * (q + 1) : ℝ) - 2 * c))
    obtain ⟨A, B, hA, hB, hAB, ⟨-, hlow⟩, -⟩ :=
      invertibleNilpotentCentralizerDistance F q (N + 1) hq (by omega)
    have hdeg : (minpoly F A).natDegree = 2 * q := by
      rw [hA, Polynomial.natDegree_X_pow]
    obtain ⟨B', hB', hle⟩ := H _ A B hdeg hB
    have h1 := hlow ⟨B', hB', rfl⟩
    rw [hAB] at hle
    have h1' : (((N + 1) * q * (q + 1) : ℕ) : ℝ) ≤ ((B - B').rank : ℝ) := by
      exact_mod_cast h1
    push_cast at h1' hle
    have hN' : h < N * ((q * (q + 1) : ℝ) - 2 * c) := (div_lt_iff₀ hδ).mp hN
    linarith
  · obtain ⟨B', h1, h2⟩ := B0050.commutingApproximation F n A B
    rw [hA, choose_two_two_mul_add_one] at h2
    exact ⟨B', h1, h2⟩
  · obtain ⟨B', hu, h1, h2⟩ := B0050.invertibleCommutingApproximation F n A B hB
    rw [hA] at h2
    exact ⟨B', hu, h1, h2⟩

end B0164
