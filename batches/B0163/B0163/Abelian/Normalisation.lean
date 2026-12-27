module

public import B0163.Abelian.Compactness
public import B0163.Rank.Basic

@[expose] public section

namespace B0163

open Matrix

variable {k : Type*} [Field k] {d : ℕ} {Γ : Type*} [AddCommGroup Γ]

theorem rank_sub_one_le_of_defect (f : Γ → GL (Fin d) k) {r : ℕ}
    (hf : ∀ x y, ((f (x + y) : Matrix (Fin d) (Fin d) k) - f x * f y).rank ≤ r) :
    ((f 0 : Matrix (Fin d) (Fin d) k) - 1).rank ≤ r := by
  have h := hf 0 0
  rw [add_zero, show (f 0 : Matrix (Fin d) (Fin d) k) - f 0 * f 0 =
    (f 0 : Matrix (Fin d) (Fin d) k) * (1 - f 0) by rw [Matrix.mul_sub, Matrix.mul_one],
    rank_units_mul, rank_sub_comm] at h
  exact h

theorem exists_hom_of_normalised [AddGroup.FG Γ] (C : ℕ) (hC : 1 ≤ C)
    (hcore : ∀ (H : ℕ) (g : Γ → GL (Fin d) k), g 0 = 1 →
      (∀ x y, ((g (x + y) : Matrix (Fin d) (Fin d) k) - g x * g y).rank ≤ H) →
      ∀ S : Finset Γ, ∃ ρ : Multiplicative Γ →* GL (Fin d) k,
        ∀ x ∈ S, ((g x : Matrix (Fin d) (Fin d) k) - ρ (Multiplicative.ofAdd x)).rank ≤ C * H)
    (r : ℕ) (f : Γ → GL (Fin d) k)
    (hf : ∀ x y, ((f (x + y) : Matrix (Fin d) (Fin d) k) - f x * f y).rank ≤ r) :
    ∃ ρ : Multiplicative Γ →* GL (Fin d) k,
      ∀ x, ((f x : Matrix (Fin d) (Fin d) k) - ρ (Multiplicative.ofAdd x)).rank ≤ 2 * C * r := by
  classical
  have h0 := rank_sub_one_le_of_defect f hf
  let g : Γ → GL (Fin d) k := fun x => if x = 0 then 1 else f x
  have hg0 : g 0 = 1 := by simp [g]
  have hgx : ∀ x, x ≠ 0 → g x = f x := fun x hx => by simp [g, hx]
  have hg : ∀ x y, ((g (x + y) : Matrix (Fin d) (Fin d) k) - g x * g y).rank ≤ 2 * r := by
    intro x y
    by_cases hx : x = 0
    · subst hx
      rw [zero_add, hg0, Units.val_one, Matrix.one_mul, sub_self, Matrix.rank_zero]
      exact Nat.zero_le _
    by_cases hy : y = 0
    · subst hy
      rw [add_zero, hg0, Units.val_one, Matrix.mul_one, sub_self, Matrix.rank_zero]
      exact Nat.zero_le _
    rw [hgx x hx, hgx y hy]
    by_cases hxy : x + y = 0
    · rw [hxy, hg0, Units.val_one]
      have h1 := hf x y
      rw [hxy] at h1
      have h2 := rank_sub_le_sub_add_sub (1 : Matrix (Fin d) (Fin d) k) (f 0 : Matrix _ _ k)
        ((f x : Matrix (Fin d) (Fin d) k) * f y)
      rw [rank_sub_comm 1 (f 0 : Matrix (Fin d) (Fin d) k)] at h2
      omega
    · rw [hgx _ hxy]
      exact (hf x y).trans (by omega)
  refine exists_hom_of_forall_finset (fun x => (f x : Matrix (Fin d) (Fin d) k)) (2 * C * r)
    (fun S => ?_)
  obtain ⟨ρ, hρ⟩ := hcore (2 * r) g hg0 hg S
  refine ⟨ρ, fun x hx => ?_⟩
  by_cases hx0 : x = 0
  · subst hx0
    rw [ofAdd_zero, map_one, Units.val_one]
    exact h0.trans (by nlinarith)
  · have h := hρ x hx
    rw [hgx x hx0, show C * (2 * r) = 2 * C * r by ring] at h
    exact h

end B0163
