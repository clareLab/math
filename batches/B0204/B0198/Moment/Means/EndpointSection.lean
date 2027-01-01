module

public import B0198.Moment.Means.SplitSections

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment B0198.Moment.Cube NumberField
open B0198.RamifiedCharacters (Binary Extension)

variable {D : Datum}

theorem exists_endpointSection (hsec : Local.SectionFamilies) (hbig : Arith.IsEnlargedAll)
    (htame : Local.TameGeneratorVanishing) (fr : CubeFrame D) (hk : 0 < fr.k)
    {P : Fin fr.k → PrimeIdeal D.F × PrimeIdeal D.F} {E : Set Gal(D.L/D.F)}
    {f : Gal(D.L/D.F) → PrefixRing D fr.d.lattice fr.k}
    (hf : PrefixProblem fr.d E P (fun i => twistDifference fr.d (P i).1 (P i).2) f)
    (hP : ∀ i, (P i).1 ∉ enlargedSet D ∧ (P i).2 ∉ enlargedSet D)
    [NumberField (prefixField fr.d (fun i => twistDifference fr.d (P i).1 (P i).2) f)]
    (s : Residue D fr.d.lattice 1) {e₀ e : PrimeIdeal D.F} (he₀ : e₀ ∉ enlargedSet D)
    (he : e ∉ enlargedSet D) (hne : e₀ ≠ e)
    (hs₀ : IsSplitIn (prefixField fr.d (fun i => twistDifference fr.d (P i).1 (P i).2) f) e₀)
    (hs : IsSplitIn (prefixField fr.d (fun i => twistDifference fr.d (P i).1 (P i).2) f) e)
    (hcl : B0198.RamifiedCharacters.idealClassModSquares
        (B0198.RamifiedCharacters.primeIntegralIdeal (primeBelow
          (prefixField fr.d (fun i => twistDifference fr.d (P i).1 (P i).2) f) e₀)) =
      B0198.RamifiedCharacters.idealClassModSquares
        (B0198.RamifiedCharacters.primeIntegralIdeal (primeBelow
          (prefixField fr.d (fun i => twistDifference fr.d (P i).1 (P i).2) f) e))) :
    ∃ θ Y, IsEndpointSection fr s P f e₀ e θ Y ∧ (∀ g h, θ (g * h) = θ g + θ h) ∧
      IsLocallyConstant θ ∧ ∀ q : PrimeIdeal D.F, q ∉ enlargedSet D →
        ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), θ g = 0 := by
  set K := prefixField fr.d (fun i => twistDifference fr.d (P i).1 (P i).2) f with hK
  have hη : ∀ i g h, twistDifference fr.d (P i).1 (P i).2 (g * h) =
      twistDifference fr.d (P i).1 (P i).2 g + twistDifference fr.d (P i).1 (P i).2 h :=
    fun i => twistDifference_mul hsec hbig fr.d (hP i).1 (hP i).2
  have hηl : ∀ i, IsLocallyConstant (twistDifference fr.d (P i).1 (P i).2) :=
    fun i => isLocallyConstant_twistDifference hsec hbig fr.d (hP i).1 (hP i).2
  have : IsGalois D.F K := isGalois_prefixField fr.d _ hη hηl f hf.2.1 hf.1
  let _ := extensionDistribAction fr.d hk _ hη f hf.2.1
  let _ : TopologicalSpace Binary := ⊥
  have : DiscreteTopology Binary := ⟨rfl⟩
  let _ : TopologicalSpace (Extension (PrefixRing D fr.d.lattice fr.k)) := ⊥
  have : DiscreteTopology (Extension (PrefixRing D fr.d.lattice fr.k)) := ⟨rfl⟩
  let t : Extension (PrefixRing D fr.d.lattice fr.k) := (0, Pi.single 0 s, 1)
  have ht : ∀ g ∈ K.fixingSubgroup, g • t = t := fun g hg =>
    extensionAction_of_mem_fixingSubgroup fr.d _ hη hηl f hf.2.1 hf.1 hg t
  have ho₀ := odd_of_not_mem_enlargedSet hbig he₀
  have ho := odd_of_not_mem_enlargedSet hbig he
  let p : Bool → PrimeIdeal D.F := fun i => if i then e else e₀
  have hpo : ∀ i, (2 : 𝓞 D.F) ∉ (p i).asIdeal := by
    intro i
    cases i
    · exact ho₀
    · exact ho
  obtain ⟨χ, c, cc, mc, hval, hcob⟩ := B0198.RamifiedCharacters.split_prime_transfer D.F D.L K
    p (fun i => primeBelow K (p i)) hne hpo (fun i => primeBelow_liesOver K (p i))
    (fun i σ hσ => by
      cases i
      · exact stabilizer_trivial_of_split K hs₀ σ hσ
      · exact stabilizer_trivial_of_split K hs σ hσ)
    hcl (Extension (PrefixRing D fr.d.lattice fr.k)) t ht
  have hτ₀ := selTau_spec (L := D.L) e₀ ho₀
  have hτ := selTau_spec (L := D.L) e ho
  obtain ⟨hP₀, hl₀⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) e₀
  obtain ⟨hP₁, hl₁⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) e
  obtain ⟨h₀, hc₀⟩ := (hval false (primeAbove D.L e₀) hP₀ (liesOver_primeBelow K e₀)).2
    (selTau D.L e₀) hτ₀.1
  obtain ⟨h₁, hc₁⟩ := (hval true (primeAbove D.L e) hP₁ (liesOver_primeBelow K e)).2
    (selTau D.L e) hτ.1
  have hχl : IsLocallyConstant χ.val := (IsLocallyConstant.iff_continuous _).mpr χ.property.1
  have hχ₀ := zmod_two_eq_one_of_ne_zero (character_selTau_ne_zero htame K ho₀ χ.val hχl
    χ.property.2.1 (fun Q hQ hl => (hval false Q hQ hl).1) h₀)
  have hχ₁ := zmod_two_eq_one_of_ne_zero (character_selTau_ne_zero htame K ho χ.val hχl
    χ.property.2.1 (fun Q hQ hl => (hval true Q hQ hl).1) h₁)
  have hct₀ : c (selTau D.L e₀) = t := by rw [hc₀, hχ₀, one_smul]
  have hct₁ : c (selTau D.L e) = t := by rw [hc₁, hχ₁, one_smul]
  have hlc : IsLocallyConstant c := (IsLocallyConstant.iff_continuous c).mpr cc
  have hlast : ∀ g x, (extensionAction fr.d (fun i => twistDifference fr.d (P i).1 (P i).2) f g
      x).2.2 = x.2.2 := fun _ _ => rfl
  let θ : Gal(D.L/D.F) → ZMod 2 := fun g => (c g).2.2 - twistDifference fr.d e₀ e g
  have hθadd : ∀ g h, θ (g * h) = θ g + θ h := by
    intro g h
    change (c (g * h)).2.2 - twistDifference fr.d e₀ e (g * h) =
      (c g).2.2 - twistDifference fr.d e₀ e g + ((c h).2.2 - twistDifference fr.d e₀ e h)
    rw [mc g h, twistDifference_mul hsec hbig fr.d he₀ he, Prod.snd_add, Prod.snd_add]
    change (c g).2.2 + (extensionAction fr.d (fun i => twistDifference fr.d (P i).1 (P i).2) f g
      (c h)).2.2 - _ = _
    rw [hlast]
    ring
  have hθlc : IsLocallyConstant θ :=
    IsLocallyConstant.comp₂ (hlc.comp fun x => x.2.2)
      (isLocallyConstant_twistDifference hsec hbig fr.d he₀ he) fun a b => a - b
  have hsc := sectionScalar_tau hsec hbig fr.d he
  have hsc₀ := sectionScalar_tau hsec hbig fr.d he₀
  have hz₁ := sectionScalar_inertia hsec hbig fr.d he₀ he (Ne.symm hne) hτ.1
  have hz₀ := sectionScalar_inertia hsec hbig fr.d he he₀ hne hτ₀.1
  have hθ₁ : θ (selTau D.L e) = 0 := by
    change (c (selTau D.L e)).2.2 - (sectionScalar fr.d e 1 (selTau D.L e) -
      sectionScalar fr.d e₀ 1 (selTau D.L e)) = 0
    rw [hct₁, hsc, hz₁]
    show (1 : ZMod 2) - (1 - 0) = 0
    decide
  have hθ₀ : θ (selTau D.L e₀) = 0 := by
    change (c (selTau D.L e₀)).2.2 - (sectionScalar fr.d e 1 (selTau D.L e₀) -
      sectionScalar fr.d e₀ 1 (selTau D.L e₀)) = 0
    rw [hct₀, hsc₀, hz₀]
    show (1 : ZMod 2) - (0 - 1) = 0
    decide
  refine ⟨θ, c, ⟨hlc, fun g h => mc g h, fun g => (add_sub_cancel _ _).symm, ?_,
    fun h => absurd h.symm hne, fun _ => ⟨by rw [hct₁], by rw [hct₀]⟩⟩, hθadd, hθlc, ?_⟩
  · intro q hq hqP hq0 hqe g hg
    obtain ⟨hPq, hlq⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) q
    obtain ⟨b, hb⟩ := hcob q (odd_of_not_mem_enlargedSet hbig hq)
      (fun i => by cases i; exacts [hq0, hqe]) (primeAbove D.L q) hPq hlq
    rw [hb g hg]
    change extensionAction fr.d _ f g b - b = 0
    rw [extensionAction_of_trivial fr.d _ f
      (fun i => twistDifference_inertia hsec hbig fr.d (hP i).1 (hP i).2 hq (hqP i).1 (hqP i).2
        hg)
      (inertia_le_residueKernel fr.d q (fun h => hq ((hbig D).1 h)) g hg)
      (hf.2.2.2.2.1 q hq hqP g hg), sub_self]
  · intro q hq g hg
    by_cases hqe : q = e
    · subst hqe
      exact homomorphism_inertia_eq_zero htame D.F D.L q ho hτ.1 hτ.2 θ hθlc hθadd hθ₁ g hg
    by_cases hq0 : q = e₀
    · subst hq0
      exact homomorphism_inertia_eq_zero htame D.F D.L q ho₀ hτ₀.1 hτ₀.2 θ hθlc hθadd hθ₀ g hg
    obtain ⟨hPq, hlq⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) q
    obtain ⟨b, hb⟩ := hcob q (odd_of_not_mem_enlargedSet hbig hq)
      (fun i => by cases i; exacts [hq0, hqe]) (primeAbove D.L q) hPq hlq
    change (c g).2.2 - twistDifference fr.d e₀ e g = 0
    rw [hb g hg, twistDifference_inertia hsec hbig fr.d he₀ he hq hq0 hqe hg, Prod.snd_sub]
    change (extensionAction fr.d _ f g b).2.2 - b.2.2 - 0 = 0
    rw [hlast, sub_self, sub_zero]

end B0198.Moment.Means
