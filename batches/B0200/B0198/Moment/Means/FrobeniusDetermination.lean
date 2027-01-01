module

public import B0198.Moment.Means.PrimeChoices
public import B0198.RamifiedCharacters.Arithmetic.DecompositionByFrobenius

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]

theorem cocycle_eq_zero_on_decomposition {Ξ : Type} [AddCommGroup Ξ] (act : Gal(L/F) → Ξ →+ Ξ)
    (hone : ∀ x, act 1 x = x) (p : PrimeIdeal F) (Z : Gal(L/F) → Ξ) (hZ : IsLocallyConstant Z)
    (hmul : ∀ g h, Z (g * h) = Z g + act g (Z h))
    (hin : ∀ g ∈ (primeAbove L p).inertia Gal(L/F), Z g = 0) (hφ : Z (selPhi L p) = 0) :
    ∀ g ∈ decomposition L (.inl p), Z g = 0 := by
  have h1 : Z 1 = 0 := by
    have := hmul 1 1
    rw [mul_one, hone] at this
    simpa using this
  let K : Subgroup Gal(L/F) :=
    { carrier := {g | Z g = 0}
      mul_mem' := fun {g h} hg hh => by
        change Z (g * h) = 0
        rw [hmul, show Z g = 0 from hg, show Z h = 0 from hh, map_zero, add_zero]
      one_mem' := h1
      inv_mem' := fun {g} hg => by
        change Z g⁻¹ = 0
        have := hmul g⁻¹ g
        rw [inv_mul_cancel, h1, show Z g = 0 from hg, map_zero, add_zero] at this
        exact this.symm }
  have hKc : IsClosed (K : Set Gal(L/F)) := (hZ.isClopen_fiber 0).isClosed
  have hpow : B0198.RamifiedCharacters.procyclicSubgroup (selPhi L p) ≤ K :=
    Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.mpr hφ) hKc
  intro g hg
  have over := B0198.RamifiedCharacters.primeAbove_spec (L := L) p
  obtain ⟨s, hs, t, ht, rfl⟩ := (B0198.RamifiedCharacters.decomposition_by_frobenius F L p
    (primeAbove L p) over.1 over.2 (selPhi L p) (selPhi_spec p).1 g).mp hg
  rw [hmul, hin s hs, zero_add, show Z t = 0 from hpow ht, map_zero]

theorem cocycle_eq_on_decomposition {Ξ : Type} [AddCommGroup Ξ] (act : Gal(L/F) → Ξ →+ Ξ)
    (hone : ∀ x, act 1 x = x) (p : PrimeIdeal F) (Y Y' : Gal(L/F) → Ξ)
    (hY : IsLocallyConstant Y) (hY' : IsLocallyConstant Y')
    (hm : ∀ g h, Y (g * h) = Y g + act g (Y h)) (hm' : ∀ g h, Y' (g * h) = Y' g + act g (Y' h))
    (hin : ∀ g ∈ (primeAbove L p).inertia Gal(L/F), Y g = 0)
    (hin' : ∀ g ∈ (primeAbove L p).inertia Gal(L/F), Y' g = 0)
    (hφ : Y (selPhi L p) = Y' (selPhi L p)) :
    ∀ g ∈ decomposition L (.inl p), Y g = Y' g := by
  intro g hg
  have h := cocycle_eq_zero_on_decomposition act hone p (Y - Y') (hY.sub hY')
    (fun g h => by simp only [Pi.sub_apply, hm, hm', map_sub]; abel)
    (fun g hg => by simp only [Pi.sub_apply, hin g hg, hin' g hg, sub_zero])
    (by simp only [Pi.sub_apply, hφ, sub_self]) g hg
  exact sub_eq_zero.mp h

end B0198.Moment.Means
