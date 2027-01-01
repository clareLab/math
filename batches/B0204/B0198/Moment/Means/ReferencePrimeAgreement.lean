module

public import B0198.Moment.Means.EndpointSection

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment B0198.Moment.Cube NumberField
open B0198.RamifiedCharacters (Binary Extension)

variable {D : Datum}

theorem primeRep_agree (hsec : Local.SectionFamilies) (hbig : Arith.IsEnlargedAll)
    (htame : Local.TameGeneratorVanishing) (fr : CubeFrame D) (hk : 0 < fr.k)
    {P : Fin fr.k → PrimeIdeal D.F × PrimeIdeal D.F} {E : Set Gal(D.L/D.F)}
    {f : Gal(D.L/D.F) → PrefixRing D fr.d.lattice fr.k}
    (hf : PrefixProblem fr.d E P (fun i => twistDifference fr.d (P i).1 (P i).2) f)
    (hP : ∀ i, (P i).1 ∉ enlargedSet D ∧ (P i).2 ∉ enlargedSet D)
    {s : Residue D fr.d.lattice 1} {e₀ e e' : PrimeIdeal D.F} {θ θ' : Gal(D.L/D.F) → ZMod 2}
    {Y Y' : Gal(D.L/D.F) → Extension (PrefixRing D fr.d.lattice fr.k)}
    (hY : IsEndpointSection fr s P f e₀ e θ Y) (hY' : IsEndpointSection fr s P f e₀ e' θ' Y')
    (he₀ : e₀ ∉ enlargedSet D) (he₀P : ∀ i, e₀ ≠ (P i).1 ∧ e₀ ≠ (P i).2)
    (hτ : Y (selTau D.L e₀) = Y' (selTau D.L e₀)) :
    ∀ g ∈ (primeAbove D.L e₀).inertia Gal(D.L/D.F), Y g = Y' g := by
  have hη : ∀ i g h, twistDifference fr.d (P i).1 (P i).2 (g * h) =
      twistDifference fr.d (P i).1 (P i).2 g + twistDifference fr.d (P i).1 (P i).2 h :=
    fun i => twistDifference_mul hsec hbig fr.d (hP i).1 (hP i).2
  have hηl : ∀ i, IsLocallyConstant (twistDifference fr.d (P i).1 (P i).2) :=
    fun i => isLocallyConstant_twistDifference hsec hbig fr.d (hP i).1 (hP i).2
  let _ := extensionDistribAction fr.d hk _ hη f hf.2.1
  have : Finite (Residue D fr.d.lattice 1) := residue_finite (lowLattice_isStable fr.d)
  have hodd := odd_of_not_mem_enlargedSet hbig he₀
  have hS : e₀ ∉ D.S := fun h => he₀ ((hbig D).1 h)
  have htriv : ∀ g ∈ (primeAbove D.L e₀).inertia Gal(D.L/D.F),
      ∀ x : Extension (PrefixRing D fr.d.lattice fr.k), g • x = x := fun g hg x =>
    extensionAction_of_trivial fr.d _ f
      (fun i => twistDifference_inertia hsec hbig fr.d (hP i).1 (hP i).2 he₀ (he₀P i).1
        (he₀P i).2 hg)
      (inertia_le_residueKernel fr.d e₀ hS g hg) (hf.2.2.2.2.1 e₀ he₀ he₀P g hg) x
  have hopen : ∀ x : Extension (PrefixRing D fr.d.lattice fr.k),
      IsOpen (MulAction.stabilizer Gal(D.L/D.F) x : Set Gal(D.L/D.F)) := by
    intro x
    refine Subgroup.isOpen_mono (H₁ := prefixKernel fr.d _ hη f hf.2.1) (fun g hg => ?_)
      (isOpen_prefixKernel fr.d _ hη hηl f hf.2.1 hf.1)
    have hg' : g ∈ (residualField D fr.d.lattice).fixingSubgroup ∧
        (∀ i, twistDifference fr.d (P i).1 (P i).2 g = 0) ∧ f g = 0 := hg
    obtain ⟨h1, h2, h3⟩ := hg'
    rw [fixingSubgroup_residualField (lowLattice_isStable fr.d)] at h1
    exact MulAction.mem_stabilizer_iff.mpr (extensionAction_of_trivial fr.d _ f h2 h1 h3 x)
  have hz := (htame D.F D.L e₀ hodd (selTau D.L e₀) (selTau_spec e₀ hodd).1
    (selTau_spec e₀ hodd).2 (Extension (PrefixRing D fr.d.lattice fr.k))
    (ZModModule.isAddPGroup 2 _) hopen (fun g hg => ⟨0, fun x => by
      rw [pow_zero, pow_one]
      exact htriv g hg x⟩) (Y - Y') (IsLocallyConstant.comp₂ hY.1 hY'.1 fun a b => a - b)
    (fun g h => by
      change Y (g * h) - Y' (g * h) = (Y g - Y' g) + g • (Y h - Y' h)
      rw [hY.2.1 g h, hY'.2.1 g h, smul_sub]
      change _ = _ + (extensionAction fr.d _ f g (Y h) - extensionAction fr.d _ f g (Y' h))
      abel)
    (by
      change Y (selTau D.L e₀) - Y' (selTau D.L e₀) = 0
      rw [hτ, sub_self])).1
  intro g hg
  exact sub_eq_zero.mp (hz g hg)

end B0198.Moment.Means
