module

public import B0074.Rank.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.Abel

@[expose] public section

namespace B0074

variable {k K : Type*} [Field k] [Field K] {n N r : ℕ}

def periodicExtension (φ : k →+* K) (g : ℕ → Matrix (Fin n) (Fin n) k) (N : ℕ) (j : ZMod N) :
    Matrix (Fin n) (Fin n) K :=
  φ.mapMatrix (g j.val - ((j.val : k) / N) • g N)

theorem rank_periodicExtension_defect_le [NeZero N] (hN : (N : k) ≠ 0) (φ : k →+* K)
    (g : ℕ → Matrix (Fin n) (Fin n) k)
    (hg : ∀ a b, a ≤ N → b ≤ N → (g (a + b) - g a - g b).rank ≤ r) (a c : ZMod N) :
    (periodicExtension φ g N (a + c) - periodicExtension φ g N a - periodicExtension φ g N c).rank ≤
      2 * r := by
  have hα := ZMod.val_lt a
  have hγ := ZMod.val_lt c
  unfold periodicExtension
  rw [← map_sub, ← map_sub, RingHom.mapMatrix_apply]
  refine (rank_map_le φ _).trans ?_
  by_cases h : a.val + c.val < N
  · have hv : (a + c).val = a.val + c.val := by
      rw [ZMod.val_add, Nat.mod_eq_of_lt h]
    have e : g (a + c).val - ((((a + c).val : ℕ) : k) / N) • g N -
        (g a.val - (((a.val : ℕ) : k) / N) • g N) - (g c.val - (((c.val : ℕ) : k) / N) • g N) =
          g (a.val + c.val) - g a.val - g c.val := by
      rw [hv, Nat.cast_add, add_div, add_smul]
      abel
    rw [e]
    exact (hg _ _ hα.le hγ.le).trans (by omega)
  · have hv : (a + c).val = a.val + c.val - N := by
      rw [ZMod.val_add, Nat.mod_eq_sub_mod (show N ≤ a.val + c.val by omega),
        Nat.mod_eq_of_lt (show a.val + c.val - N < N by omega)]
    have e : g (a + c).val - ((((a + c).val : ℕ) : k) / N) • g N -
        (g a.val - (((a.val : ℕ) : k) / N) • g N) - (g c.val - (((c.val : ℕ) : k) / N) • g N) =
          (g (a.val + c.val) - g a.val - g c.val) -
            (g ((a.val + c.val - N) + N) - g (a.val + c.val - N) - g N) := by
      rw [hv, Nat.sub_add_cancel (show N ≤ a.val + c.val by omega),
        Nat.cast_sub (show N ≤ a.val + c.val by omega), Nat.cast_add, sub_div,
        add_div, div_self hN, sub_smul, add_smul, one_smul]
      abel
    rw [e]
    have h1 := hg _ _ hα.le hγ.le
    have h2 := hg (a.val + c.val - N) N (by omega) le_rfl
    exact (rank_sub_le _ _).trans (by omega)

theorem rank_periodicExtension_one (hN2 : 2 ≤ N) (hN : (N : k) ≠ 0) (φ : k →+* K)
    (g : ℕ → Matrix (Fin n) (Fin n) k) (hg1 : g 1 = 0) (hgN : IsUnit (g N)) :
    (periodicExtension φ g N 1).rank = n := by
  have : Fact (1 < N) := ⟨by omega⟩
  unfold periodicExtension
  rw [ZMod.val_one, hg1, zero_sub, Nat.cast_one, ← neg_smul]
  have hu : IsUnit (-((1 : k) / N) • g N) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, isUnit_iff_ne_zero]
    refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 (div_ne_zero one_ne_zero hN))) ?_
    exact isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 hgN)
  rw [Matrix.rank_of_isUnit _ (hu.map φ.mapMatrix), Fintype.card_fin]

theorem rank_periodicExtension_zero_le [NeZero N] (φ : k →+* K) (g : ℕ → Matrix (Fin n) (Fin n) k)
    (hg : ∀ a b, a ≤ N → b ≤ N → (g (a + b) - g a - g b).rank ≤ r) :
    (periodicExtension φ g N 0).rank ≤ r := by
  unfold periodicExtension
  rw [ZMod.val_zero, Nat.cast_zero, zero_div, zero_smul, sub_zero, RingHom.mapMatrix_apply]
  refine (rank_map_le φ _).trans ?_
  have e : g 0 = -(g (0 + 0) - g 0 - g 0) := by
    rw [add_zero]
    abel
  rw [e, rank_neg]
  exact hg 0 0 (Nat.zero_le _) (Nat.zero_le _)

end B0074
