module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite

@[expose] public section

namespace B0075

theorem exists_span_reps {K E Y ι : Type} [Field K] [AddCommGroup E] [Module K E] [Fintype ι]
    (u : Y → E) (A : ι → E) (hu : ∀ y, u y ∈ Submodule.span K (Set.range A)) :
    ∃ (q : ℕ) (y : Fin q → Y) (φ : Fin q → Module.Dual K E), q ≤ Fintype.card ι ∧
      ∀ y', u y' = ∑ l, φ l (u y') • u (y l) := by
  obtain ⟨b, hbsub, hbspan, hbli⟩ := exists_linearIndependent K (Set.range u)
  let M := Submodule.span K (Set.range A)
  have hbM : ∀ x ∈ b, x ∈ M := fun x hx => by
    obtain ⟨y, rfl⟩ := hbsub hx; exact hu y
  let v : b → M := fun x => ⟨x.1, hbM x.1 x.2⟩
  have hv : LinearIndependent K v := LinearIndependent.of_comp M.subtype hbli
  have : FiniteDimensional K M := FiniteDimensional.span_of_finite K (Set.finite_range A)
  have : Finite b := hv.finite
  let : Fintype b := Fintype.ofFinite b
  have hcard : Fintype.card b ≤ Fintype.card ι :=
    hv.fintype_card_le_finrank.trans (finrank_range_le_card A)
  let e := (Fintype.equivFin b).symm
  have hy : ∀ l : Fin (Fintype.card b), ∃ y, u y = (e l).1 := fun l => hbsub (e l).2
  choose y hy using hy
  let bas := Module.Basis.span hbli
  have hrange : Set.range ((↑) : b → E) = b := Subtype.range_coe
  have hmem : ∀ y', u y' ∈ Submodule.span K (Set.range ((↑) : b → E)) := fun y' => by
    rw [hrange, hbspan]; exact Submodule.subset_span ⟨y', rfl⟩
  have hext : ∀ x : b, ∃ φ : Module.Dual K E, ∀ z
      (hz : z ∈ Submodule.span K (Set.range ((↑) : b → E))), φ z = bas.repr ⟨z, hz⟩ x := by
    intro x
    obtain ⟨φ, hφ⟩ := LinearMap.exists_extend (bas.coord x)
    exact ⟨φ, fun z hz => by
      have := LinearMap.congr_fun hφ ⟨z, hz⟩
      simpa using this⟩
  choose φ hφ using hext
  refine ⟨Fintype.card b, y, fun l => φ (e l), hcard, fun y' => ?_⟩
  have h1 := congrArg Subtype.val (bas.sum_repr ⟨u y', hmem y'⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul, bas, Module.Basis.span_apply] at h1
  calc u y' = ∑ x : b, (bas.repr ⟨u y', hmem y'⟩ x) • (x : E) := h1.symm
    _ = ∑ l, φ (e l) (u y') • u (y l) :=
        (Fintype.sum_equiv e _ _ fun l => by rw [hφ, hy]).symm

theorem exists_fin_spanning {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
    [FiniteDimensional F M] (G : Set M) : ∃ (n : ℕ) (g : Fin n → M),
      n ≤ Module.finrank F (Submodule.span F G) ∧ (∀ i, g i ∈ G) ∧
        Submodule.span F (Set.range g) = Submodule.span F G := by
  obtain ⟨b, hbG, hspan, hli⟩ := exists_linearIndependent F G
  have : Finite b := hli.finite
  have : Fintype b := Fintype.ofFinite b
  let e := Fintype.equivFin b
  have hrange : Set.range (fun i => (e.symm i : M)) = b := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact (e.symm i).2
    · intro hx
      exact ⟨e ⟨x, hx⟩, by simp⟩
  refine ⟨Fintype.card b, fun i => (e.symm i : M), ?_, fun i => hbG (e.symm i).2, ?_⟩
  · have h := finrank_span_eq_card hli
    rw [Subtype.range_coe] at h
    rw [← hspan, h]
  · rw [hrange, hspan]

end B0075
