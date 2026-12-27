module

public import B0163.Statements.Main
public import B0163.Rank.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace B0163

open Matrix Statements

variable {k : Type*} [Field k] {m n : Type*} [Fintype m] [Fintype n]

theorem rank_smul_of_ne_zero [DecidableEq m] (c : k) (hc : c ≠ 0) (A : Matrix m n k) :
    (c • A).rank = A.rank := by
  have h1 : ∀ (c : k) (A : Matrix m n k), (c • A).rank ≤ A.rank := fun c A => by
    rw [Matrix.smul_eq_diagonal_mul]
    exact Matrix.rank_mul_le_right _ _
  refine le_antisymm (h1 c A) ?_
  have := h1 c⁻¹ (c • A)
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this

variable {G : Type*} [Group G] [Fintype G]

theorem sum_mul_left_eq (φ : G → ℕ) (g : G) : ∑ l, φ (g * l) = ∑ l, φ l :=
  Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun _ => rfl

theorem sum_mul_right_eq (φ : G → ℕ) (g : G) : ∑ l, φ (l * g) = ∑ l, φ l :=
  Fintype.sum_equiv (Equiv.mulRight g) _ _ fun _ => rfl

omit [Group G] in
theorem card_mul_le_of_forall_le {a : ℕ} {φ : G → ℕ} (h : ∀ l, a ≤ φ l) :
    Fintype.card G * a ≤ ∑ l, φ l := by
  have := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => h l
  rwa [Finset.sum_const, Finset.card_univ, smul_eq_mul] at this

theorem exists_card_mul_le_sum (φ : G → ℕ) : ∃ x, Fintype.card G * φ x ≤ ∑ l, φ l := by
  obtain ⟨x, -, hx⟩ := Finset.exists_min_image Finset.univ φ ⟨1, Finset.mem_univ _⟩
  exact ⟨x, card_mul_le_of_forall_le fun l => hx l (Finset.mem_univ _)⟩

variable {N d : ℕ} (α : NormalisedCocycle G)

theorem card_mul_rank_intertwining_le (ρ : G → GL (Fin N) ℂ) (hρ : IsProjectiveRepresentation α ρ)
    (J : Matrix (Fin N) (Fin d) ℂ) (f : G → GL (Fin d) ℂ) (h : ℕ)
    (hf : ∀ g l, ((f g : Matrix (Fin d) (Fin d) ℂ) * f l -
      ((α.α g l : ℂˣ) : ℂ) • (f (g * l) : Matrix (Fin d) (Fin d) ℂ)).rank ≤ h) (g : G) :
    Fintype.card G * ((ρ g : Matrix (Fin N) (Fin N) ℂ) * J -
      J * (f g : Matrix (Fin d) (Fin d) ℂ)).rank ≤
      2 * ∑ l, ((ρ l : Matrix (Fin N) (Fin N) ℂ) * J -
        J * (f l : Matrix (Fin d) (Fin d) ℂ)).rank + Fintype.card G * h := by
  set F : G → Matrix (Fin d) (Fin d) ℂ := fun g => (f g : Matrix (Fin d) (Fin d) ℂ) with hF
  set R : G → Matrix (Fin N) (Fin N) ℂ := fun g => (ρ g : Matrix (Fin N) (Fin N) ℂ) with hR
  set ε : G → Matrix (Fin N) (Fin d) ℂ := fun g => R g * J - J * F g with hε
  set a : G → G → ℂ := fun g l => ((α.α g l : ℂˣ) : ℂ) with ha
  change Fintype.card G * (ε g).rank ≤ 2 * ∑ l, (ε l).rank + Fintype.card G * h
  have key : ∀ l, (ε g).rank ≤ (ε (g * l)).rank + (ε l).rank + h := by
    intro l
    have hρl : R g * R l = a g l • R (g * l) := hρ g l
    have e : ε g * F l = a g l • ε (g * l) - R g * ε l - J * (F g * F l - a g l • F (g * l)) := by
      simp only [hε, Matrix.mul_sub, Matrix.sub_mul, smul_sub, Matrix.mul_smul, Matrix.smul_mul,
        ← Matrix.mul_assoc, hρl]
      abel
    rw [← rank_mul_units (ε g) (f l)]
    change (ε g * F l).rank ≤ _
    rw [e]
    refine (rank_sub_le _ _).trans ?_
    refine Nat.add_le_add ((rank_sub_le _ _).trans (Nat.add_le_add ?_ ?_)) ?_
    · rw [rank_smul_of_ne_zero _ (Units.ne_zero _)]
    · exact Matrix.rank_mul_le_right _ _
    · exact (Matrix.rank_mul_le_right _ _).trans (hf g l)
  have h1 := card_mul_le_of_forall_le key
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_mul_left_eq (fun l => (ε l).rank) g,
    Finset.sum_const, Finset.card_univ, smul_eq_mul] at h1
  omega

end B0163
