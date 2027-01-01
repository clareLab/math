module

public import B0198.Moment.Means.RowSeparation

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment B0198.Moment.Cube NumberField

variable {D : Datum}

theorem conj_mem_prefixKernel (d : LowDatum D) {k : ℕ} (η : Fin k → Gal(D.L/D.F) → ZMod 2)
    (hη : ∀ i g h, η i (g * h) = η i g + η i h) (f : Gal(D.L/D.F) → PrefixRing D d.lattice k)
    (hf : ∀ g h, f (g * h) = f g + prefixAction D d.lattice η g (f h)) {τ : Gal(D.L/D.F)}
    (hτ : τ ∈ prefixKernel d η hη f hf) (σ : Gal(D.L/D.F)) :
    σ * τ * σ⁻¹ ∈ prefixKernel d η hη f hf := by
  have hs := lowLattice_stable d
  have hres := fixingSubgroup_residualField (lowLattice_isStable d)
  have hτ' : τ ∈ (residualField D d.lattice).fixingSubgroup ∧ (∀ i, η i τ = 0) ∧ f τ = 0 := hτ
  obtain ⟨h1, h2, h3⟩ := hτ'
  rw [hres] at h1
  have h1' := (mem_residueKernel_iff hs τ).mp h1
  change σ * τ * σ⁻¹ ∈ (residualField D d.lattice).fixingSubgroup ∧
    (∀ i, η i (σ * τ * σ⁻¹) = 0) ∧ f (σ * τ * σ⁻¹) = 0
  refine ⟨?_, fun i => ?_, ?_⟩
  · rw [hres, mem_residueKernel_iff]
    intro x
    rw [residueAction_mul hs, residueAction_mul hs, h1', ← residueAction_mul hs, mul_inv_cancel,
      residueAction_one hs]
  · rw [hη, hη, h2, add_zero, ← hη, mul_inv_cancel, homomorphism_one (η i) (hη i)]
  · rw [hf, hf σ τ, h3, prefixAction_zero hs, add_zero,
      prefixAction_mul_of_trivial hs η hη h2 h1', ← hf, mul_inv_cancel,
      prefixCocycle_one d η hη f hf]

theorem conj_mem_fixingSubgroup_prefixField (d : LowDatum D) {k : ℕ}
    (η : Fin k → Gal(D.L/D.F) → ZMod 2) (hη : ∀ i g h, η i (g * h) = η i g + η i h)
    (hηl : ∀ i, IsLocallyConstant (η i)) (f : Gal(D.L/D.F) → PrefixRing D d.lattice k)
    (hf : ∀ g h, f (g * h) = f g + prefixAction D d.lattice η g (f h)) (hfl : IsLocallyConstant f)
    {τ : Gal(D.L/D.F)} (hητ : ∀ i, η i τ = 0) (hτ : τ ∈ residueKernel (lowLattice_stable d))
    (hfτ : f τ = 0) (σ : Gal(D.L/D.F)) :
    σ * τ * σ⁻¹ ∈ (prefixField d η f).fixingSubgroup := by
  rw [fixingSubgroup_prefixField d η hη hηl f hf hfl]
  refine conj_mem_prefixKernel d η hη f hf ?_ σ
  change τ ∈ (residualField D d.lattice).fixingSubgroup ∧ (∀ i, η i τ = 0) ∧ f τ = 0
  rw [fixingSubgroup_residualField (lowLattice_isStable d)]
  exact ⟨hτ, hητ, hfτ⟩

theorem mem_fixingSubgroup_iSup {ι : Type*} (K : ι → IntermediateField D.F D.L)
    {g : Gal(D.L/D.F)} (hg : ∀ ν, g ∈ (K ν).fixingSubgroup) :
    g ∈ (⨆ ν, K ν).fixingSubgroup := by
  have h : (⨆ ν, K ν) ≤ IntermediateField.fixedField (Subgroup.zpowers g) :=
    iSup_le fun ν => (IntermediateField.le_fixedField_iff_le_fixingSubgroup (H := _)
      (K := _)).mpr (Subgroup.zpowers_le.mpr (hg ν))
  exact (IntermediateField.le_fixedField_iff_le_fixingSubgroup (H := _) (K := _)).mp h
    (Subgroup.mem_zpowers g)

def vertexPairs {F : Type} [Field F] [NumberField F] {k : ℕ} (P₀ P₁ P₂ : Fin k → PrimeIdeal F)
    (ν : Fin k → Bool) (i : Fin k) : PrimeIdeal F × PrimeIdeal F :=
  (if ν i then P₂ i else P₁ i, P₀ i)

theorem vertexPairs_fst_of_true {F : Type} [Field F] [NumberField F] {k : ℕ}
    {P₀ P₁ P₂ : Fin k → PrimeIdeal F} {ν : Fin k → Bool} {i : Fin k} (h : ν i = true) :
    (vertexPairs P₀ P₁ P₂ ν i).1 = P₂ i := by
  simp [vertexPairs, h]

theorem vertexPairs_fst_of_false {F : Type} [Field F] [NumberField F] {k : ℕ}
    {P₀ P₁ P₂ : Fin k → PrimeIdeal F} {ν : Fin k → Bool} {i : Fin k} (h : ν i = false) :
    (vertexPairs P₀ P₁ P₂ ν i).1 = P₁ i := by
  simp [vertexPairs, h]

theorem vertexPairs_snd {F : Type} [Field F] [NumberField F] {k : ℕ}
    (P₀ P₁ P₂ : Fin k → PrimeIdeal F) (ν : Fin k → Bool) (i : Fin k) :
    (vertexPairs P₀ P₁ P₂ ν i).2 = P₀ i := rfl

theorem vertexPairs_not_mem {k : ℕ} {P₀ P₁ P₂ : Fin k → PrimeIdeal D.F}
    (hS : ∀ i, P₀ i ∉ enlargedSet D ∧ P₁ i ∉ enlargedSet D ∧ P₂ i ∉ enlargedSet D)
    (ν : Fin k → Bool) (i : Fin k) :
    (vertexPairs P₀ P₁ P₂ ν i).1 ∉ enlargedSet D ∧
      (vertexPairs P₀ P₁ P₂ ν i).2 ∉ enlargedSet D := by
  refine ⟨?_, (hS i).1⟩
  change (if ν i then P₂ i else P₁ i) ∉ enlargedSet D
  split_ifs
  · exact (hS i).2.2
  · exact (hS i).2.1

theorem sectionScalar_tau (hsec : Local.SectionFamilies) (hbig : Arith.IsEnlargedAll)
    (d : LowDatum D) {p : PrimeIdeal D.F} (hp : p ∉ enlargedSet D) :
    sectionScalar d p 1 (selTau D.L p) = 1 :=
  ((sectionData_isSectionData hsec d).2.2.2.2.1 p (odd_of_not_mem_enlargedSet hbig hp) hp 1
    rfl).2.2.1

theorem rowCharacter_separates (hsec : Local.SectionFamilies) (hbig : Arith.IsEnlargedAll)
    (fr : CubeFrame D) (hk : 1 ≤ fr.k) {P₀ P₁ P₂ : Fin fr.k → PrimeIdeal D.F}
    (hS : ∀ i, P₀ i ∉ enlargedSet D ∧ P₁ i ∉ enlargedSet D ∧ P₂ i ∉ enlargedSet D)
    (hdist : ∀ i j, P₁ j ≠ P₀ i ∧ P₁ j ≠ P₂ i ∧ (i ≠ j → P₁ j ≠ P₁ i))
    {E : (Fin fr.k → Bool) → Set Gal(D.L/D.F)}
    {f : (Fin fr.k → Bool) → Gal(D.L/D.F) → PrefixRing D fr.d.lattice fr.k}
    (hf : ∀ ν, PrefixProblem fr.d (E ν) (vertexPairs P₀ P₁ P₂ ν)
      (fun i => twistDifference fr.d (vertexPairs P₀ P₁ P₂ ν i).1
        (vertexPairs P₀ P₁ P₂ ν i).2) (f ν))
    {s q : Residue D fr.d.lattice 1} (hβ : betaResidue D fr.d.lattice s q = 1)
    {e₀ e₀' : (Fin fr.k → Bool) → PrimeIdeal D.F} {A A' : PrimeIdeal D.F}
    {Y Y' : (Fin fr.k → Bool) → Gal(D.L/D.F) →
      B0198.RamifiedCharacters.Extension (PrefixRing D fr.d.lattice fr.k)}
    {θ θ' : (Fin fr.k → Bool) → Gal(D.L/D.F) → ZMod 2}
    (hY : ∀ ν, IsEndpointSection fr s (vertexPairs P₀ P₁ P₂ ν) (f ν) (e₀ ν) A (θ ν) (Y ν))
    (hY' : ∀ ν, IsEndpointSection fr s (vertexPairs P₀ P₁ P₂ ν) (f ν) (e₀' ν) A' (θ' ν) (Y' ν))
    (hA : A ∉ enlargedSet D) (hAP : ∀ i, A ≠ P₀ i ∧ A ≠ P₁ i ∧ A ≠ P₂ i)
    (hA0 : ∀ ν, A ≠ e₀ ν) (hA0' : ∀ ν, A ≠ e₀' ν) (hAA' : A ≠ A') :
    ∃ g, rowCharacter fr Y
        (fun ν => extensionAction fr.d (fun i => twistDifference fr.d
          (vertexPairs P₀ P₁ P₂ ν i).1 (vertexPairs P₀ P₁ P₂ ν i).2) (f ν))
        (fun ν => (hY ν).2.1) (prefixCompositum fr (vertexPairs P₀ P₁ P₂) f)
        (extensionAction_compositum hsec hbig fr hf (vertexPairs_not_mem hS)) q g ≠
      rowCharacter fr Y'
        (fun ν => extensionAction fr.d (fun i => twistDifference fr.d
          (vertexPairs P₀ P₁ P₂ ν i).1 (vertexPairs P₀ P₁ P₂ ν i).2) (f ν))
        (fun ν => (hY' ν).2.1) (prefixCompositum fr (vertexPairs P₀ P₁ P₂) f)
        (extensionAction_compositum hsec hbig fr hf (vertexPairs_not_mem hS)) q g := by
  have hP := vertexPairs_not_mem hS
  have hτI := (selTau_spec (L := D.L) A (odd_of_not_mem_enlargedSet hbig hA)).1
  have hτK := inertia_le_residueKernel fr.d A (fun h => hA ((hbig D).1 h)) _ hτI
  have hAP' : ∀ ν i, A ≠ (vertexPairs P₀ P₁ P₂ ν i).1 ∧ A ≠ (vertexPairs P₀ P₁ P₂ ν i).2 := by
    intro ν i
    refine ⟨?_, (hAP i).1⟩
    change A ≠ (if ν i then P₂ i else P₁ i)
    split_ifs
    · exact (hAP i).2.2
    · exact (hAP i).2.1
  have hσI : ∀ j, selTau D.L (P₁ j) ∈ (primeAbove D.L (P₁ j)).inertia Gal(D.L/D.F) :=
    fun j => (selTau_spec (L := D.L) (P₁ j) (odd_of_not_mem_enlargedSet hbig (hS j).2.1)).1
  have hη : ∀ ν i g h, twistDifference fr.d (vertexPairs P₀ P₁ P₂ ν i).1
      (vertexPairs P₀ P₁ P₂ ν i).2 (g * h) =
      twistDifference fr.d (vertexPairs P₀ P₁ P₂ ν i).1 (vertexPairs P₀ P₁ P₂ ν i).2 g +
        twistDifference fr.d (vertexPairs P₀ P₁ P₂ ν i).1 (vertexPairs P₀ P₁ P₂ ν i).2 h :=
    fun ν i => twistDifference_mul hsec hbig fr.d (hP ν i).1 (hP ν i).2
  have hητ : ∀ ν i, twistDifference fr.d (vertexPairs P₀ P₁ P₂ ν i).1
      (vertexPairs P₀ P₁ P₂ ν i).2 (selTau D.L A) = 0 :=
    fun ν i => twistDifference_inertia hsec hbig fr.d (hP ν i).1 (hP ν i).2 hA (hAP' ν i).1
      (hAP' ν i).2 hτI
  have hfτ : ∀ ν, f ν (selTau D.L A) = 0 := fun ν => (hf ν).2.2.2.2.1 A hA (hAP' ν) _ hτI
  have hne : ∀ ν i j, ν j = true → P₁ j ≠ (vertexPairs P₀ P₁ P₂ ν i).1 := by
    intro ν i j hν
    change P₁ j ≠ (if ν i then P₂ i else P₁ i)
    split_ifs with hνi
    · exact (hdist i j).2.1
    · intro he
      by_cases hij : i = j
      · subst hij
        exact hνi hν
      · exact (hdist i j).2.2 hij he
  have hfσ : ∀ ν j, f ν (selTau D.L (P₁ j)) = 0 := by
    intro ν j
    cases hν : ν j
    · have h := ((hf ν).2.2.2.2.2 j).1
      rw [vertexPairs_fst_of_false hν] at h
      exact h
    · exact (hf ν).2.2.2.2.1 (P₁ j) (hS j).2.1 (fun i => ⟨hne ν i j hν, (hdist i j).1⟩) _
        (hσI j)
  have hησ : ∀ ν i j, i ≠ j → twistDifference fr.d (vertexPairs P₀ P₁ P₂ ν i).1
      (vertexPairs P₀ P₁ P₂ ν i).2 (selTau D.L (P₁ j)) = 0 := by
    intro ν i j hij
    refine twistDifference_inertia hsec hbig fr.d (hP ν i).1 (hP ν i).2 (hS j).2.1 ?_
      (hdist i j).1 (hσI j)
    change P₁ j ≠ (if ν i then P₂ i else P₁ i)
    split_ifs
    · exact (hdist i j).2.1
    · exact (hdist i j).2.2 hij
  have hone : ∃! ν : Fin fr.k → Bool, ∀ i, twistDifference fr.d (vertexPairs P₀ P₁ P₂ ν i).1
      (vertexPairs P₀ P₁ P₂ ν i).2 (selTau D.L (P₁ i)) = 1 := by
    refine ⟨fun _ => false, fun i => ?_, fun ν hν => ?_⟩
    · rw [vertexPairs_snd, vertexPairs_fst_of_false (ν := fun _ => false) rfl]
      unfold twistDifference
      rw [sectionScalar_tau hsec hbig fr.d (hS i).2.1,
        sectionScalar_inertia hsec hbig fr.d (hS i).1 (hS i).2.1 (hdist i i).1 (hσI i)]
      decide
    · funext i
      cases hνi : ν i
      · rfl
      · exfalso
        have h := hν i
        rw [vertexPairs_snd, vertexPairs_fst_of_true hνi, twistDifference_inertia hsec hbig fr.d
          (hS i).2.2 (hS i).1 (hS i).2.1 (hdist i i).2.1 (hdist i i).1 (hσI i)] at h
        exact absurd h (by decide)
  obtain ⟨g₀, hg₀⟩ := exists_conj_rowSign fr
    (fun ν i => twistDifference fr.d (vertexPairs P₀ P₁ P₂ ν i).1 (vertexPairs P₀ P₁ P₂ ν i).2)
    hη f (fun ν => (hf ν).2.1) Y (fun ν => (hY ν).2.1) hητ hτK hfτ
    (fun ν => ((hY ν).2.2.2.2.2 (hA0 ν)).1) hβ (fun j => selTau D.L (P₁ j))
    (fun j => inertia_le_residueKernel fr.d (P₁ j) (fun h => (hS j).2.1 ((hbig D).1 h)) _ (hσI j))
    hfσ hησ hone hk
  have hg : g₀ * selTau D.L A * g₀⁻¹ ∈
      (prefixCompositum fr (vertexPairs P₀ P₁ P₂) f).fixingSubgroup :=
    mem_fixingSubgroup_iSup (fun ν => prefixField fr.d (fun i => twistDifference fr.d
      (vertexPairs P₀ P₁ P₂ ν i).1 (vertexPairs P₀ P₁ P₂ ν i).2) (f ν)) fun ν =>
      conj_mem_fixingSubgroup_prefixField fr.d (fun i => twistDifference fr.d
        (vertexPairs P₀ P₁ P₂ ν i).1 (vertexPairs P₀ P₁ P₂ ν i).2) (hη ν)
        (fun i => isLocallyConstant_twistDifference hsec hbig fr.d (hP ν i).1 (hP ν i).2) (f ν)
        (hf ν).2.1 (hf ν).1 (hητ ν) hτK (hfτ ν) g₀
  have hY'0 : ∀ ν, Y' ν (g₀ * selTau D.L A * g₀⁻¹) = 0 := fun ν =>
    section_conj_eq_zero fr.d (fun i => twistDifference fr.d (vertexPairs P₀ P₁ P₂ ν i).1
      (vertexPairs P₀ P₁ P₂ ν i).2) (hη ν) (f ν) (hf ν).2.1 (hY' ν).2.1 (hητ ν) hτK (hfτ ν)
      ((hY' ν).2.2.2.1 A hA (hAP' ν) (hA0' ν) hAA' _ hτI) g₀
  refine ⟨(prefixCompositum fr (vertexPairs P₀ P₁ P₂) f).fixingSubgroupEquiv ⟨_, hg⟩, ?_⟩
  rw [rowCharacter_apply, rowCharacter_apply, hg₀, rowSign_eq_one fr Y' q hY'0]
  decide

end B0198.Moment.Means
