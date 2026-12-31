module

public import B0198.RamifiedCharacters.Core.CupReciprocity
public import B0198.RamifiedCharacters.Core.InertiaReference
public import B0198.RamifiedCharacters.Core.DetectionMass

public section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField B0198.RamifiedCharacters Topology Filter

theorem hom_sum_apply {ι U : Type} [AddCommGroup U] (s : Finset ι) (f : ι → U →+ ZMod 2)
    (x : U) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s his h =>
    rw [Finset.sum_insert his, Finset.sum_insert his, AddMonoidHom.add_apply, h]

theorem isLocallyConstant_finset_sum {ι G U : Type} [TopologicalSpace G] [AddCommMonoid U]
    (s : Finset ι) (f : ι → G → U) (hf : ∀ i ∈ s, IsLocallyConstant (f i)) :
    IsLocallyConstant fun g => ∑ i ∈ s, f i g := by
  classical
  induction s using Finset.induction_on with
  | empty => exact IsLocallyConstant.of_constant _ fun _ _ => by simp
  | insert i s his h =>
    simp only [Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self i s)).comp₂
      (h fun j hj => hf j (Finset.mem_insert_of_mem hj)) (· + ·)

theorem zmod_two_sub_eq : ∀ A B C : ZMod 2, A - B = B + C - (A + C) := by decide

variable {D : Datum}

theorem smallRank_of_detection (hS : IsEnlargedSet D (enlargedSet D))
    (hrec : Local.BinaryCupReciprocity) (hsec : Local.SectionFamilies) {X : ℕ}
    {a : SquareClass D.F} (hdet : DetGood' D X a) : SmallRank' D X a := by
  classical
  intro d hd l hinv hsum
  by_contra hne
  obtain ⟨t₀, ht₀, hl₀⟩ : ∃ t ∈ smallPrimes D X a, l t ≠ 0 := by
    by_contra h
    exact hne fun t ht => Classical.byContradiction fun h' => h ⟨t, ht, h'⟩
  have hT := lattice_stable d
  have : Finite (Residue D d.lattice 1) := residue_finite hT
  have hR : IsSectionData d (sectionData d) := Classical.epsilon_spec (hsec D d)
  let inst : DistribMulAction Gal(D.L/D.F) (Residue D d.lattice 1) :=
    { smul := residueAction D d.lattice 1
      one_smul := residueAction_one_of_stable hT
      mul_smul := residueAction_mul hT
      smul_zero := residueAction_zero_of_stable hT 1
      smul_add := residueAction_add hT }
  have hopen : ∀ x : Residue D d.lattice 1,
      IsOpen (MulAction.stabilizer Gal(D.L/D.F) x : Set Gal(D.L/D.F)) :=
    fun x => isOpen_of_mul_mem _ (isOpen_fixingSubgroup_residualField hT) _
      fun g hg n hn => by
        show residueAction D d.lattice 1 (g * n) x = x
        rw [residueAction_mul hT, residueAction_eq_of_mem hT hn x]
        exact hg
  have hdual : ∀ g (f : Residue D d.lattice 1 →+ ZMod 2) x,
      dualAction D d.lattice g f x = f (residueAction D d.lattice 1 g⁻¹ x) :=
    fun g f x => dual_apply (residueAction D d.lattice 1) (residueAction_add hT)
      (residueAction_zero_of_stable hT 1) g f x
  have hnot : ∀ p : PrimeIdeal D.F, p ∉ enlargedSet D → (2 : 𝓞 D.F) ∉ p.asIdeal :=
    fun p hp h => hp (hS.1 (D.dyadic p h))
  have hfin : (smallPrimes D X a).Finite :=
    (oddSupport_finite (enlargedSet D) a).subset fun p hp => hp.1
  set Ps := hfin.toFinset
  have hmem : ∀ {t}, t ∈ Ps → t ∈ smallPrimes D X a := fun ht => hfin.mem_toFinset.1 ht
  have hout : ∀ {t}, t ∈ Ps → t ∉ enlargedSet D := fun ht => (hmem ht).1.1
  have hinvt : ∀ t ∈ smallPrimes D X a, dualAction D d.lattice (selPhi D.L t) (l t) = l t := by
    intro t ht
    apply AddMonoidHom.ext
    intro x
    rw [hdual]
    have e := hinv t ht (residueAction D d.lattice 1 (selPhi D.L t)⁻¹ x)
    rw [← residueAction_mul hT, mul_inv_cancel, residueAction_one_of_stable hT] at e
    exact e.symm
  have hRd : ∀ {t}, t ∈ Ps → IsLocallyConstant (sectionDual d t (l t)) ∧
      (∀ g h, sectionDual d t (l t) (g * h) =
        sectionDual d t (l t) g + dualAction D d.lattice g (sectionDual d t (l t) h)) ∧
      sectionDual d t (l t) (selTau D.L t) = l t ∧
      ∀ q : PrimeIdeal D.F, q ∉ enlargedSet D → q ≠ t →
        ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), sectionDual d t (l t) g = 0 :=
    fun {t} ht => hR.2.1 t (hnot t (hout ht)) (hout ht) (l t) (hinvt t (hmem ht))
  let z : Gal(D.L/D.F) → (Residue D d.lattice 1 →+ ZMod 2) :=
    fun g => ∑ t ∈ Ps, sectionDual d t (l t) g
  have hz_apply : ∀ g x, z g x = ∑ t ∈ Ps, sectionDual d t (l t) g x :=
    fun g x => hom_sum_apply _ _ x
  have hzc : IsLocallyConstant z :=
    isLocallyConstant_finset_sum Ps _ fun t ht => (hRd ht).1
  have hzw' : ∀ g h x, z (g * h) x = z g x + z h (residueAction D d.lattice 1 g⁻¹ x) := by
    intro g h x
    rw [hz_apply, hz_apply, hz_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [(hRd ht).2.1 g h, AddMonoidHom.add_apply, hdual]
  have hzw : ∀ g h x, z (g * h) x = z g x + z h (g⁻¹ • x) := hzw'
  have hzcr : ∀ g h, z (g * h) = z g + dualAction D d.lattice g (z h) := by
    intro g h
    apply AddMonoidHom.ext
    intro x
    rw [AddMonoidHom.add_apply, hdual, hzw']
  have hz_inertia : ∀ p : PrimeIdeal D.F, p ∉ enlargedSet D → p ∉ Ps →
      ∀ g ∈ (primeAbove D.L p).inertia Gal(D.L/D.F), z g = 0 := by
    intro p hp hpP g hg
    apply AddMonoidHom.ext
    intro x
    rw [hz_apply, AddMonoidHom.zero_apply]
    refine Finset.sum_eq_zero fun t ht => ?_
    rw [(hRd ht).2.2.2 p hp (fun e => hpP (e ▸ ht)) g hg, AddMonoidHom.zero_apply]
  have hz_tau : ∀ {t}, t ∈ Ps → z (selTau D.L t) = l t := by
    intro t ht
    have hτ := (selTau_spec_of_odd (L := D.L) t (hnot t (hout ht))).1
    apply AddMonoidHom.ext
    intro x
    rw [hz_apply, Finset.sum_eq_single t, (hRd ht).2.2.1]
    · intro t' ht' hne
      rw [(hRd ht').2.2.2 t (hout ht) (fun e => hne e.symm) _ hτ, AddMonoidHom.zero_apply]
    · intro h
      exact absurd ht h
  have hzphi : ∀ i ∈ largePrimes D X a, IsSplitIn (referenceField d) i →
      z (selPhi D.L i) = 0 := by
    intro i hi hsplit
    have hiS : i ∉ enlargedSet D := hi.1.1
    have hiodd := hnot i hiS
    have hiP : i ∉ Ps := fun h => not_lt.2 (hmem h).2 hi.2
    apply AddMonoidHom.ext
    intro s
    have hsinv : residueAction D d.lattice 1 (selPhi D.L i) s = s :=
      residueAction_eq_of_mem hT
        (fixingSubgroup_referenceField_le hd (hsplit _ (selPhi_spec i).2)) s
    obtain ⟨huc, hucr, hutau, hu0⟩ : IsLocallyConstant (sectionV d i s) ∧
        (∀ g h, sectionV d i s (g * h) =
          sectionV d i s g + residueAction D d.lattice 1 g (sectionV d i s h)) ∧
        sectionV d i s (selTau D.L i) = s ∧
        ∀ q : PrimeIdeal D.F, q ∉ enlargedSet D → q ≠ i →
          ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), sectionV d i s g = 0 :=
      hR.1 i hiodd hiS s hsinv
    have hold : ∀ v : Place D.F, IsOld (enlargedSet D) v →
        ∃ b : decomposition D.L v → ZMod 2, IsLocallyConstant b ∧
          ∀ g h : decomposition D.L v,
            z g (g • sectionV d i s h) = b g + b h - b (g * h) := by
      intro v hv
      obtain ⟨y, hy⟩ := hR.2.2.2.2.2.1 i hiodd hiS hsplit s v hv
      refine ⟨fun g => z g.1 (g.1 • y), ?_, fun g h => ?_⟩
      · have hc := cup_isLocallyConstant hopen (u := fun _ => y) (IsLocallyConstant.const y) hzc
        exact (hc.comp_continuous (continuous_id.prodMk continuous_const :
          Continuous fun g : Gal(D.L/D.F) => (g, (1 : Gal(D.L/D.F))))).comp_continuous
          continuous_subtype_val
      · have e1 := hzw g.1 h.1 ((g.1 * h.1) • y)
        have e2 : g.1⁻¹ • (g.1 * h.1) • y = h.1 • y := by
          rw [← mul_smul, ← mul_assoc, inv_mul_cancel, one_mul]
        show z g.1 (g.1 • sectionV d i s h.1) =
          z g.1 (g.1 • y) + z h.1 (h.1 • y) - z (g.1 * h.1) ((g.1 * h.1) • y)
        have e3 : sectionV d i s h.1 = h.1 • y - y := hy h.1 h.2
        rw [e3, smul_sub, ← mul_smul, map_sub, e1, e2]
        exact zmod_two_sub_eq _ _ _
    have hdisj : Disjoint Ps {i} := Finset.disjoint_singleton_right.2 hiP
    have key := reciprocity_sum hrec tame_cup_error hopen (enlargedSet D)
      (fun p hp => hS.1 (D.dyadic p hp))
      (fun p hp g hg x => residueAction_eq_of_mem hT (inertia_le_fixingSubgroup hT hS.1 hp hg) x)
      (selTau D.L) (selPhi D.L) (fun p hp => selTau_spec_of_odd (L := D.L) p (hnot p hp))
      (fun p _ => (selPhi_spec p).1) (sectionV d i s) z huc hzc hucr hzw Ps {i} hdisj
      (fun p hp => hout hp) (fun p hp => (Finset.mem_singleton.1 hp) ▸ hiS)
      (fun p hp hpi g hg => hu0 p hp (fun e => hpi (Finset.mem_singleton.2 e)) g hg)
      hz_inertia hold
    rw [Finset.sum_singleton, hutau] at key
    have hfirst : ∑ p ∈ Ps, z (selTau D.L p) (sectionV d i s (selPhi D.L p)) = 0 :=
      calc ∑ p ∈ Ps, z (selTau D.L p) (sectionV d i s (selPhi D.L p)) =
            ∑ p ∈ Ps, l p (sectionV d i s (selPhi D.L p)) :=
          Finset.sum_congr rfl fun t ht => by rw [hz_tau ht]
        _ = ∑ᶠ t ∈ smallPrimes D X a, l t (sectionV d i s (selPhi D.L t)) :=
          (finsum_mem_eq_finite_toFinset_sum _ hfin).symm
        _ = 0 := hsum i hi hsplit s
    rw [hfirst, zero_add] at key
    rw [key, AddMonoidHom.zero_apply]
  have ht₀P : t₀ ∈ Ps := hfin.mem_toFinset.2 ht₀
  have hev : DetectionEvent D (referenceField d) (dualAction D d.lattice) X a := by
    refine ⟨z, hzc, hzcr, ⟨selTau D.L t₀, inertia_le_referenceField hS hd (hout ht₀P)
      (selTau_spec_of_odd (L := D.L) t₀ (hnot t₀ (hout ht₀P))).1, by rw [hz_tau ht₀P]; exact hl₀⟩,
      fun p hp hc g hg => hz_inertia p hp (fun hpP => ?_) g hg,
      fun p hp hodd hlt hsplit => hzphi p ⟨⟨hp, hodd⟩, hlt⟩ hsplit⟩
    have hm := hmem hpP
    rcases hc with he | hlt
    · exact hm.1.2 he
    · exact not_lt.2 hm.2 hlt
  exact (hdet.2 d hd).1 hev

theorem smallRankOfDetection_of (hbig : ∀ D : Datum, IsEnlargedSet D (enlargedSet D))
    (hrec : Local.BinaryCupReciprocity) (hsec : Local.SectionFamilies) :
    SmallRankOfDetection :=
  fun D _ _ hdet => smallRank_of_detection (hbig D) hrec hsec hdet

theorem firstMomentBoundsPaired_of_sections
    (hfin : B0198.Arithmetic.Statements.FiniteDiscriminantSublevels.{0})
    (hbig : ∀ D : Datum, IsEnlargedSet D (enlargedSet D)) (hsup : Arith.SupportMoments)
    (hdet : Arith.FrobeniusDetection)
    (hden : ∀ (F : Type) [Field F] [NumberField F], ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
      c * X ≤ Nat.card (sample (Set.univ : Set (SquareClass F)) X))
    (hrec : Local.BinaryCupReciprocity) (hsec : Local.SectionFamilies)
    (hmean : FullCountMeans) (hreq : RequiredChoicesMass) :
    Main.FirstMomentBoundsPaired :=
  firstMomentBoundsPaired_of_detection hfin hbig hsup hdet hden hmean
    (smallRankOfDetection_of hbig hrec hsec) hreq

end B0198.Moment
