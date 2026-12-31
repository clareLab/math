module

public import B0198.Statements.Main
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

@[expose] public section

noncomputable section

namespace B0198.Twists

open B0198.Arithmetic NumberField

theorem isRoot_charpoly_of_eigenvector {n : ℕ} (T : Module.End ℚ_[2] (Space n)) (μ : ℤ)
    (x : Space n) (hx : x ≠ 0) (h : T x = (μ : ℚ_[2]) • x) : T.charpoly.IsRoot (μ : ℚ_[2]) :=
  (Module.End.hasEigenvalue_iff_isRoot_charpoly T _).mp
    (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr h, hx⟩)

theorem not_isRoot_of_weil {K : Type} [Field K] [NumberField K] (p : PrimeIdeal K)
    (f : Polynomial ℤ) (hf : f ≠ 0)
    (h : ∀ z ∈ (f.map (Int.castRingHom ℂ)).roots, ‖z‖ = Real.sqrt (Ideal.absNorm p.asIdeal))
    (μ : ℤ) (hμ : μ = 1 ∨ μ = -1) : f.eval μ ≠ 0 := by
  intro h0
  have hm : f.map (Int.castRingHom ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (Int.castRingHom ℂ).injective_int).mpr hf
  have hC : (μ : ℂ) ∈ (f.map (Int.castRingHom ℂ)).roots := by
    rw [Polynomial.mem_roots hm, Polynomial.IsRoot, Polynomial.eval_intCast_map, Int.cast_id, h0,
      map_zero]
  have hn := h _ hC
  have h1 : ‖(μ : ℂ)‖ = 1 := by rcases hμ with rfl | rfl <;> simp
  rw [h1, eq_comm, Real.sqrt_eq_one] at hn
  have hN : Ideal.absNorm p.asIdeal = 1 := by exact_mod_cast hn
  exact p.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp hN)

theorem noFrobeniusSigns_of_weilBound {F L : Type} [Field F] [NumberField F] [Field L]
    [Algebra F L] [IsAlgClosure F L] (A : AbelianRealization F L) (h : WeilBound A) :
    NoFrobeniusSigns L A.rep A.badPrimes := by
  intro p hp P hP hPp φ hφ x hx
  by_contra hx0
  obtain ⟨f, hf, hroots⟩ := h p hp P hP hPp φ hφ
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero] at hf
    exact (LinearMap.charpoly_monic (A.rep φ)).ne_zero hf
  obtain ⟨μ, hμ, hμx⟩ : ∃ μ : ℤ, (μ = 1 ∨ μ = -1) ∧ A.rep φ x = (μ : ℚ_[2]) • x := by
    rcases hx with h1 | h1
    · exact ⟨1, Or.inl rfl, by simp [h1]⟩
    · exact ⟨-1, Or.inr rfl, by simp [h1]⟩
  have hr := isRoot_charpoly_of_eigenvector _ μ x hx0 hμx
  rw [hf, Polynomial.IsRoot, Polynomial.eval_intCast_map, Int.cast_id] at hr
  exact not_isRoot_of_weil p f hf0 hroots μ hμ
    ((Int.castRingHom ℚ_[2]).injective_int (hr.trans (map_zero _).symm))

end B0198.Twists
