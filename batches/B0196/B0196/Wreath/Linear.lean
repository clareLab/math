module

public import B0196.Wreath.Congr
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

namespace B0196

open Statements Matrix

noncomputable section

def centralizerSubmodule (k : Type*) [Field k] (d : ℕ) (X : Set (Matrix (Fin d) (Fin d) k)) :
    Submodule k (Matrix (Fin d) (Fin d) k) where
  carrier := {M | ∀ Y ∈ X, Y * M = M * Y}
  add_mem' {M M'} hM hM' Y hY := by rw [mul_add, add_mul, hM Y hY, hM' Y hY]
  zero_mem' Y _ := by simp
  smul_mem' c M hM Y hY := by rw [Matrix.mul_smul, Matrix.smul_mul, hM Y hY]

theorem not_injective_of_commuting_subgroups {H : Type*} [Group H] (B : ℕ → Subgroup H)
    (hc : ∀ i j, i ≠ j → ∀ x ∈ B i, ∀ y ∈ B j, Commute x y)
    (hn : ∀ i, ∃ x ∈ B i, ∃ y ∈ B i, ¬ Commute x y) (k : Type*) [Field k] (d : ℕ)
    (ρ : H →* GL (Fin d) k) : ¬ Function.Injective ρ := by
  intro hρ
  let C : ℕ → Submodule k (Matrix (Fin d) (Fin d) k) := fun j =>
    centralizerSubmodule k d {Y | ∃ i < j, ∃ x ∈ B i, Y = (ρ x : Matrix (Fin d) (Fin d) k)}
  have hlt (j : ℕ) : C (j + 1) < C j := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hn j
    refine lt_of_le_of_ne ?_ ?_
    · intro M hM Y ⟨i, hi, z, hz, hY⟩
      exact hM Y ⟨i, Nat.lt_succ_of_lt hi, z, hz, hY⟩
    · intro he
      have hmem : (ρ x : Matrix (Fin d) (Fin d) k) ∈ C j := by
        intro Y ⟨i, hi, z, hz, hY⟩
        subst hY
        have hzx := hc i j (Nat.ne_of_lt hi) z hz x hx
        rw [← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul, hzx.eq]
      rw [← he] at hmem
      apply hxy
      have h1 := hmem (ρ y) ⟨j, Nat.lt_succ_self j, y, hy, rfl⟩
      rw [← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul] at h1
      exact (hρ (Units.val_injective h1)).symm
  have hbound (j : ℕ) : Module.finrank k (C j) + j ≤ d * d := by
    induction j with
    | zero =>
      have := Submodule.finrank_le (C 0)
      simp only [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at this
      omega
    | succ j ih =>
      have := Submodule.finrank_lt_finrank_of_lt (hlt j)
      omega
  have := hbound (d * d + 1)
  omega

theorem restrictedWreath_not_linear {A : Type*} [Group A] (hA : ∃ a b : A, a * b ≠ b * a)
    (k : Type*) [Field k] (d : ℕ) (ρ : restrictedWreath A →* GL (Fin d) k) :
    ¬ Function.Injective ρ := by
  obtain ⟨a, b, hab⟩ := hA
  refine not_injective_of_commuting_subgroups
    (fun i => (restrictedWreath.single (Multiplicative.ofAdd (i : ℤ))).range) ?_ ?_ k d ρ
  · rintro i j hij _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    refine restrictedWreath.commute_single ?_ x y
    intro h
    exact hij (by exact_mod_cast Multiplicative.ofAdd.injective h)
  · intro i
    refine ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, fun h => hab ?_⟩
    apply restrictedWreath.single_injective (Multiplicative.ofAdd (i : ℤ))
    rw [map_mul, map_mul]
    exact h.eq

end

end B0196
