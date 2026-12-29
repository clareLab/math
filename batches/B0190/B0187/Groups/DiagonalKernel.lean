module

public import B0187.Groups.TransvectionCommutator

@[expose] public section

namespace B0187

noncomputable section

open GroupApproximation

variable {R S : Type*} [Ring R] [Group S]

theorem commute_of_diagonal (x y : ElementaryGroup 5 R)
    (hx : ∀ a b, a ≠ b → elementaryMatrix x a b = 0)
    (hy : ∀ a b, a ≠ b → elementaryMatrix y a b = 0)
    (i j : Fin 5) (h : i ≠ j) (r : R)
    (he : y * transvection i j h r = transvection i j h r * x) : y = x := by
  apply elementaryMatrix_injective
  ext a b
  by_cases hab : a = b
  · subst b
    have hh := congrArg elementaryMatrix he
    rw [elementaryMatrix_mul, elementaryMatrix_mul, elementaryMatrix_transvection,
      mul_add, add_mul, one_mul, mul_one] at hh
    have h₁ : (elementaryMatrix y * Matrix.single i j r) a a = 0 := by
      by_cases haj : a = j
      · subst a
        simp [hy j i h.symm]
      · simp [haj]
    have h₂ : (Matrix.single i j r * elementaryMatrix x) a a = 0 := by
      by_cases hai : a = i
      · subst a
        simp [hx j i h.symm]
      · simp [hai]
    simpa only [Matrix.add_apply, h₁, h₂, add_zero] using Matrix.ext_iff.mpr hh a a
  · rw [hx a b hab, hy a b hab]

theorem mem_center_of_diagonal_kernel (φ : ElementaryGroup 5 R →* S)
    (hd : ∀ g, φ g = 1 → ∀ i j, i ≠ j → elementaryMatrix g i j = 0)
    (x : ElementaryGroup 5 R) (hx : φ x = 1) : x ∈ Subgroup.center (ElementaryGroup 5 R) := by
  have hc : elementaryGroup (Fin 5) R ≤ Subgroup.centralizer ({x.val} : Set (GL (Fin 5) R)) := by
    change Subgroup.closure {z | ∃ (i j : Fin 5) (h : i ≠ j) (a : R),
      elementaryUnit i j h a = z} ≤ _
    rw [Subgroup.closure_le]
    rintro _ ⟨i, j, h, r, rfl⟩
    let t := transvection i j h r
    let y := t * x * t⁻¹
    have hy : φ y = 1 := by simp [y, hx]
    have he : y * t = t * x := by simp [y, mul_assoc]
    have heq := commute_of_diagonal x y (hd x hx) (hd y hy) i j h r he
    rw [heq] at he
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ rfl
    exact congrArg Subtype.val he
  refine Subgroup.mem_center_iff.mpr fun y => Subtype.ext ?_
  exact (Subgroup.mem_centralizer_iff.mp (hc y.property) x.val rfl).symm

theorem exists_offDiagonal_of_noncentral_kernel (φ : ElementaryGroup 5 R →* S)
    (x : ElementaryGroup 5 R) (hx : φ x = 1) (hne : x ∉ Subgroup.center (ElementaryGroup 5 R)) :
    ∃ (g : ElementaryGroup 5 R) (i j : Fin 5), φ g = 1 ∧ i ≠ j ∧ elementaryMatrix g i j ≠ 0 := by
  by_contra! h
  exact hne (mem_center_of_diagonal_kernel φ (fun g hg i j hij => h g i j hg hij) x hx)

end

end B0187
