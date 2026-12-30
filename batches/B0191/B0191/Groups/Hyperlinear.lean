module

public import B0191.Statements.Estimates

@[expose] public section

namespace B0191

open Statements
open B0062.Statements (IsSofic)

noncomputable section

universe u

def permutationMatrix {m : ℕ} (α : Equiv.Perm (Fin m)) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j => if i = α j then 1 else 0

theorem permutationMatrix_mul {m : ℕ} (α β : Equiv.Perm (Fin m)) :
    permutationMatrix α * permutationMatrix β = permutationMatrix (α * β) := by
  ext i k
  by_cases h : i = α (β k) <;> simp [permutationMatrix, Matrix.mul_apply, h]

theorem permutationMatrix_one {m : ℕ} : permutationMatrix (1 : Equiv.Perm (Fin m)) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [permutationMatrix, Matrix.one_apply, h]

theorem star_permutationMatrix {m : ℕ} (α : Equiv.Perm (Fin m)) :
    star (permutationMatrix α) = permutationMatrix α⁻¹ := by
  ext i j
  simp only [permutationMatrix, Matrix.star_apply, Matrix.of_apply]
  by_cases h : j = α i
  · rw [ite_eq_left h, ite_eq_left (by rw [h]; exact (α.symm_apply_apply i).symm), star_one]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (by rw [h']; exact (α.apply_symm_apply j).symm)),
      star_zero]

theorem permutationMatrix_mem {m : ℕ} (α : Equiv.Perm (Fin m)) :
    permutationMatrix α ∈ Matrix.unitaryGroup (Fin m) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_permutationMatrix, permutationMatrix_mul, mul_inv_cancel,
    permutationMatrix_one]

theorem sum_norm_sq_sub_indicator {m : ℕ} (a b : Fin m) :
    ∑ i, ‖(if i = a then (1 : ℂ) else 0) - (if i = b then 1 else 0)‖ ^ 2 =
      if a = b then 0 else 2 := by
  by_cases hab : a = b
  · subst hab
    simp
  · rw [ite_eq_right hab]
    have h : ∀ i, ‖(if i = a then (1 : ℂ) else 0) - (if i = b then 1 else 0)‖ ^ 2 =
        (if i = a then 1 else 0) + (if i = b then 1 else 0) := by
      intro i
      by_cases ha : i = a
      · subst ha
        simp [hab]
      · by_cases hb : i = b
        · subst hb
          simp [ha]
        · simp [ha, hb]
    rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    norm_num

theorem sum_norm_sq_permutationMatrix_sub {m : ℕ} (α β : Equiv.Perm (Fin m)) :
    ∑ i, ∑ j, ‖(permutationMatrix α - permutationMatrix β) i j‖ ^ 2 =
      2 * ((Finset.univ.filter fun j => α j ≠ β j).card : ℝ) := by
  rw [Finset.sum_comm]
  simp only [Matrix.sub_apply, permutationMatrix, Matrix.of_apply]
  rw [Finset.sum_congr rfl fun j _ => sum_norm_sq_sub_indicator (α j) (β j), Finset.sum_ite,
    Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem norm_trace_permutationMatrix {m : ℕ} (α : Equiv.Perm (Fin m)) :
    ‖(permutationMatrix α).trace‖ = ((Finset.univ.filter fun j => α j = j).card : ℝ) := by
  have h : (permutationMatrix α).trace = ((Finset.univ.filter fun j => j = α j).card : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, permutationMatrix, Matrix.of_apply]
    rw [Finset.sum_boole]
  rw [h, Complex.norm_natCast]
  congr 2
  exact Finset.filter_congr fun j _ => eq_comm

theorem isHyperlinear_of_isSofic {G : Type u} [Group G] (h : IsSofic G) : IsHyperlinear G := by
  intro F ε hε
  obtain ⟨m, σ, hm, h1, hmul, hfix⟩ := h F (ε / 2) (by positivity)
  refine ⟨m, fun g => ⟨permutationMatrix (σ g), permutationMatrix_mem (σ g)⟩, hm, ?_, ?_, ?_⟩
  · apply Subtype.ext
    show permutationMatrix (σ 1) = 1
    rw [h1, permutationMatrix_one]
  · intro g hg k hk
    show ∑ i, ∑ j, ‖(permutationMatrix (σ (g * k)) - permutationMatrix (σ g) *
      permutationMatrix (σ k)) i j‖ ^ 2 ≤ ε * m
    rw [permutationMatrix_mul, sum_norm_sq_permutationMatrix_sub]
    have : ((Finset.univ.filter fun j => (σ (g * k)) j ≠ (σ g * σ k) j).card : ℝ) ≤
        ε / 2 * m := hmul g hg k hk
    linarith
  · intro g hg hg1
    show ‖(permutationMatrix (σ g)).trace‖ ≤ ε * m
    rw [norm_trace_permutationMatrix]
    have := hfix g hg hg1
    have hm' : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith

theorem not_isSofic_of_not_isHyperlinear {G : Type u} [Group G] (h : ¬ IsHyperlinear G) :
    ¬ IsSofic G :=
  fun hs => h (isHyperlinear_of_isSofic hs)

end

end B0191
