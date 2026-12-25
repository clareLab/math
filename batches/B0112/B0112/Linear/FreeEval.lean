module

public import B0112.Linear.Padding
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

@[expose] public section

namespace B0112

open Matrix

variable {F : Type*} [Field F]

theorem exists_rank_lift_sub_padding_le {e : Type*} (h : FreeAlgebra F e) : ∃ K : ℕ,
    ∀ (n m : ℕ), m ≤ n → ∀ (X : e → Matrix (Fin n) (Fin n) F)
      (Y : e → Matrix (Fin m) (Fin m) F) (l : ℕ),
      (∀ k, (X k - inclusion m n * Y k * projection m n).rank ≤ l) →
      (FreeAlgebra.lift F X h - inclusion m n * FreeAlgebra.lift F Y h * projection m n).rank ≤
        K * (l + (n - m)) := by
  induction h using FreeAlgebra.induction with
  | grade0 r =>
    refine ⟨1, fun n m hmn X Y l _ => ?_⟩
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      ← smul_sub]
    refine (rank_smul_le _ _).trans ((rank_one_sub_inclusion_mul_projection_le hmn).trans ?_)
    omega
  | grade1 k =>
    refine ⟨1, fun n m hmn X Y l hXY => ?_⟩
    rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
    exact (hXY k).trans (by omega)
  | mul a b iha ihb =>
    obtain ⟨Ka, ha⟩ := iha
    obtain ⟨Kb, hb⟩ := ihb
    refine ⟨Ka + Kb, fun n m hmn X Y l hXY => ?_⟩
    rw [map_mul, map_mul, ← padding_mul_padding hmn]
    calc _ ≤ _ := rank_mul_sub_mul_le _ _ _ _
      _ ≤ Ka * (l + (n - m)) + Kb * (l + (n - m)) :=
          add_le_add (ha n m hmn X Y l hXY) (hb n m hmn X Y l hXY)
      _ = (Ka + Kb) * (l + (n - m)) := by ring
  | add a b iha ihb =>
    obtain ⟨Ka, ha⟩ := iha
    obtain ⟨Kb, hb⟩ := ihb
    refine ⟨Ka + Kb, fun n m hmn X Y l hXY => ?_⟩
    have e : FreeAlgebra.lift F X (a + b) -
        inclusion m n * FreeAlgebra.lift F Y (a + b) * projection m n =
        (FreeAlgebra.lift F X a - inclusion m n * FreeAlgebra.lift F Y a * projection m n) +
          (FreeAlgebra.lift F X b - inclusion m n * FreeAlgebra.lift F Y b * projection m n) := by
      rw [map_add, map_add, Matrix.mul_add, Matrix.add_mul]
      abel
    rw [e]
    calc _ ≤ _ := rank_add_le _ _
      _ ≤ Ka * (l + (n - m)) + Kb * (l + (n - m)) :=
          add_le_add (ha n m hmn X Y l hXY) (hb n m hmn X Y l hXY)
      _ = (Ka + Kb) * (l + (n - m)) := by ring

theorem exists_rank_lift_le_of_mem_span {e : Type*} {r : ℕ} (P : Fin r → FreeAlgebra F e)
    {h : FreeAlgebra F e} (hh : h ∈ TwoSidedIdeal.span (Set.range P)) :
    ∃ K : ℕ, ∀ (n : ℕ) (A : e → Matrix (Fin n) (Fin n) F),
      (FreeAlgebra.lift F A h).rank ≤ K * ∑ i, (FreeAlgebra.lift F A (P i)).rank := by
  induction hh using TwoSidedIdeal.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    refine ⟨1, fun n A => ?_⟩
    rw [one_mul]
    exact Finset.single_le_sum (f := fun i => (FreeAlgebra.lift F A (P i)).rank)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  | zero => exact ⟨0, fun n A => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨Kx, hKx⟩ := hx
    obtain ⟨Ky, hKy⟩ := hy
    refine ⟨Kx + Ky, fun n A => ?_⟩
    rw [map_add, add_mul]
    exact (rank_add_le _ _).trans (add_le_add (hKx n A) (hKy n A))
  | neg x _ hx =>
    obtain ⟨K, hK⟩ := hx
    refine ⟨K, fun n A => ?_⟩
    rw [map_neg, rank_neg]
    exact hK n A
  | left_absorb a x _ hx =>
    obtain ⟨K, hK⟩ := hx
    refine ⟨K, fun n A => ?_⟩
    rw [map_mul]
    exact (rank_mul_le_right _ _).trans (hK n A)
  | right_absorb b x _ hx =>
    obtain ⟨K, hK⟩ := hx
    refine ⟨K, fun n A => ?_⟩
    rw [map_mul]
    exact (rank_mul_le_left _ _).trans (hK n A)

end B0112
