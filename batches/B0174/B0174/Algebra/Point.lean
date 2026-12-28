module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace B0174

noncomputable section

theorem exists_eval_ne_zero_of_ne_zero {c : ℕ} (D : MvPolynomial (Fin (c + 1)) ℂ) (hD : D ≠ 0) :
    ∃ (γ₀ : ℂ) (γ : Fin c → ℂ), ∀ t : ℕ,
      MvPolynomial.eval (Fin.cons ((t : ℂ) + γ₀) γ : Fin (c + 1) → ℂ) D ≠ 0 := by
  classical
  set P := MvPolynomial.finSuccEquiv ℂ c D with hP
  have hP0 : P ≠ 0 := fun h => hD ((MvPolynomial.finSuccEquiv ℂ c).injective (by rw [← hP, h,
    map_zero]))
  set lc := P.leadingCoeff with hlc
  have hlc0 : lc ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
  obtain ⟨γ, hγ⟩ : ∃ γ : Fin c → ℂ, MvPolynomial.eval γ lc ≠ 0 := by
    by_contra h
    push Not at h
    exact hlc0 (MvPolynomial.funext fun x => by rw [h x, map_zero])
  set P₁ := Polynomial.map (MvPolynomial.eval γ) P with hP₁
  have hP₁0 : P₁ ≠ 0 := by
    intro h
    have h1 : P₁.coeff P.natDegree = MvPolynomial.eval γ lc := by
      rw [hP₁, Polynomial.coeff_map]
      rfl
    rw [h, Polynomial.coeff_zero] at h1
    exact hγ h1.symm
  obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset (P₁.roots.toFinset.image Complex.im)
  refine ⟨(u : ℂ) * Complex.I, γ, fun t ht => ?_⟩
  rw [MvPolynomial.eval_eq_eval_mv_eval', ← hP, ← hP₁] at ht
  apply hu
  refine Finset.mem_image.mpr ⟨(t : ℂ) + (u : ℂ) * Complex.I, ?_, by simp⟩
  rw [Multiset.mem_toFinset]
  exact (Polynomial.mem_roots hP₁0).mpr ht

end

end B0174
