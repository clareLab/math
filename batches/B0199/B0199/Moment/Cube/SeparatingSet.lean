module

public import B0199.Moment.Cube.ResidueModule
public import B0199.Moment.Cube.StrictLabelReduction
public import B0199.Moment.Local.PhaseConditions
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Topology Filter

theorem exists_separating_finset {G W : Type} [AddCommGroup W] (N : ℕ) :
    ∀ V : Set (G → W), V.Finite → 0 ∈ V → (∀ a ∈ V, ∀ b ∈ V, a + b ∈ V) →
      V.ncard ≤ 2 ^ N → ∃ E : Finset G, E.card ≤ N ∧ ∀ z ∈ V, (∀ g ∈ E, z g = 0) → z = 0 := by
  classical
  induction N with
  | zero =>
    intro V hV h0 _ hc
    refine ⟨∅, by simp, fun z hz _ => ?_⟩
    have h1 : V.ncard ≤ 1 := by simpa using hc
    exact (Set.ncard_le_one hV).mp h1 z hz 0 h0
  | succ N ih =>
    intro V hV h0 hadd hc
    by_cases h : ∀ z ∈ V, z = 0
    · exact ⟨∅, by simp, fun z hz _ => h z hz⟩
    push Not at h
    obtain ⟨z, hz, hne⟩ := h
    obtain ⟨g, hg⟩ := Function.ne_iff.mp hne
    let V' : Set (G → W) := {b | b ∈ V ∧ b g = 0}
    have hV'f : V'.Finite := hV.subset fun b hb => hb.1
    have hcard : 2 * V'.ncard ≤ V.ncard := by
      have hdisj : Disjoint V' ((fun b => z + b) '' V') := by
        rw [Set.disjoint_left]
        intro a ha hat
        obtain ⟨b, hb, rfl⟩ := hat
        have e : z g + b g = 0 := ha.2
        rw [hb.2, add_zero] at e
        exact hg e
      have hsub : V' ∪ (fun b => z + b) '' V' ⊆ V := by
        rintro a (ha | ⟨b, hb, rfl⟩)
        · exact ha.1
        · exact hadd z hz b hb.1
      have himg : ((fun b => z + b) '' V').ncard = V'.ncard :=
        Set.ncard_image_of_injective _ (add_right_injective z)
      have hle := Set.ncard_le_ncard hsub hV
      rw [Set.ncard_union_eq hdisj hV'f (hV'f.image _), himg] at hle
      omega
    obtain ⟨E, hE, hsep⟩ := ih V' hV'f ⟨h0, rfl⟩
      (fun a ha b hb => ⟨hadd a ha.1 b hb.1, by
        change a g + b g = 0
        rw [ha.2, hb.2, add_zero]⟩) (by rw [pow_succ] at hc; omega)
    refine ⟨insert g E, (Finset.card_insert_le _ _).trans (by omega), fun w hw hwE => ?_⟩
    exact hsep w ⟨hw, hwE g (Finset.mem_insert_self _ _)⟩ fun e he =>
      hwE e (Finset.mem_insert_of_mem he)

section Roots

variable {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L]

theorem eq_of_sub_mem_prime (q : PrimeIdeal K) (P : Ideal (𝓞 L)) {p : ℕ} (hp : p.Prime)
    (hq : (p : 𝓞 K) ∉ q.asIdeal) [P.LiesOver q.asIdeal] {a b : 𝓞 L} (ha : a ^ p = 1)
    (hb : b ^ p = 1) (hab : a - b ∈ P) : a = b := by
  have hbb : b * b ^ (p - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel hp.one_le, hb]
  set c := a * b ^ (p - 1) with hc
  have hcp : c ^ p = 1 := by
    rw [hc, mul_pow, ha, ← pow_mul, mul_comm (p - 1) p, pow_mul, hb, one_pow, one_mul]
  have hc1 : c - 1 ∈ P := by
    have e : c - 1 = (a - b) * b ^ (p - 1) := by rw [hc, sub_mul, hbb]
    rw [e]
    exact P.mul_mem_right _ hab
  by_cases e : c = 1
  · calc a = a * (b * b ^ (p - 1)) := by rw [hbb, mul_one]
      _ = c * b := by rw [hc]; ring
      _ = b := by rw [e, one_mul]
  exfalso
  have : Fact p.Prime := ⟨hp⟩
  have prim : IsPrimitiveRoot c p := IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime hcp e)
  have hm : Ideal.Quotient.mk P c = 1 := by
    rw [← map_one (Ideal.Quotient.mk P), Ideal.Quotient.eq]
    exact hc1
  have hsum := congrArg (Ideal.Quotient.mk P) (prim.geom_sum_eq_zero hp.one_lt)
  rw [map_sum, map_zero] at hsum
  simp only [map_pow, hm, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one] at hsum
  have hpP : (p : 𝓞 L) ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact hsum
  apply hq
  rw [Ideal.mem_of_liesOver P q.asIdeal, map_natCast]
  exact hpP

theorem inertia_fixes_root (q : PrimeIdeal K) (P : Ideal (𝓞 L)) {p : ℕ} (hp : p.Prime)
    (hq : (p : 𝓞 K) ∉ q.asIdeal) [P.LiesOver q.asIdeal] (g : Gal(L/K))
    (hg : g ∈ P.inertia Gal(L/K)) (ξ : L) (hξ : ξ ^ p = 1) : g ξ = ξ := by
  let a : 𝓞 L := ⟨ξ, IsIntegral.of_pow hp.pos (by rw [hξ]; exact isIntegral_one)⟩
  have ha : a ^ p = 1 := RingOfIntegers.ext hξ
  have hga : (g • a) ^ p = 1 := by rw [← smul_pow', ha, smul_one]
  have e := eq_of_sub_mem_prime q P hp hq hga ha (Ideal.mem_inertia.mp hg a)
  exact congrArg (fun t : 𝓞 L => (t : L)) e

end Roots

variable {D : Datum}

variable (T : Set (SpaceP D.p D.n))

def residualSubgroup : Subgroup Gal(D.L/D.F) where
  carrier := {g | (∀ x : Residue D T 1, residueAct D T 1 g x = x) ∧
    g (zetaL D : D.L) = zetaL D}
  mul_mem' {g h} hg hh := ⟨fun x => by rw [residueAct_mul, hh.1, hg.1], by
    rw [AlgEquiv.mul_apply, hh.2, hg.2]⟩
  one_mem' := ⟨residueAct_one T, rfl⟩
  inv_mem' {g} hg := ⟨fun x => by
    conv_lhs => rw [← hg.1 x]
    rw [← residueAct_mul, inv_mul_cancel, residueAct_one], by
    conv_lhs => rw [← hg.2]
    rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]⟩

theorem residualSubgroup_normal (hζ : Main.ZetaSpec) : (residualSubgroup T).Normal where
  conj_mem n hn g := ⟨fun x => by
    rw [residueAct_mul, residueAct_mul, hn.1, ← residueAct_mul, mul_inv_cancel, residueAct_one],
    by
    have : NeZero D.p := ⟨(Fact.out : D.p.Prime).ne_zero⟩
    have hz := IsPrimitiveRoot.coe_units_iff.mpr (hζ D)
    have hp : (g⁻¹ (zetaL D : D.L)) ^ D.p = 1 := by rw [← map_pow, hz.pow_eq_one, map_one]
    obtain ⟨i, -, hi⟩ := hz.eq_pow_of_pow_eq_one hp
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← hi, map_pow, hn.2, hi, ← AlgEquiv.mul_apply,
      mul_inv_cancel, AlgEquiv.one_apply]⟩

theorem residualField_eq :
    residualField D T = IntermediateField.fixedField (residualSubgroup T) := by
  rw [residualField]
  congr 1
  exact Subgroup.closure_eq (residualSubgroup T)

variable {T}

theorem isOpen_residualSubgroup (hT : IsStableLatticeP D.p D.ρ D.Z T) :
    IsOpen (residualSubgroup T : Set Gal(D.L/D.F)) := by
  have := residue_one_finite hT
  set ζ : D.L := (zetaL D : D.L)
  have hint : IsIntegral D.F ζ := (Algebra.IsAlgebraic.isAlgebraic ζ).isIntegral
  have : FiniteDimensional D.F (IntermediateField.adjoin D.F {ζ}) :=
    IntermediateField.adjoin.finiteDimensional hint
  have h1 : (⋂ x : Residue D T 1, {g : Gal(D.L/D.F) | residueAct D T 1 g x = x}) ∈
      𝓝 (1 : Gal(D.L/D.F)) :=
    (isOpen_iInter_of_finite fun x => isOpen_setOf_residueAct_eq hT x).mem_nhds
      (Set.mem_iInter.mpr fun x => residueAct_one T x)
  have h2 : ((IntermediateField.adjoin D.F {ζ}).fixingSubgroup : Set Gal(D.L/D.F)) ∈
      𝓝 (1 : Gal(D.L/D.F)) :=
    (IntermediateField.adjoin D.F {ζ}).fixingSubgroup_isOpen.mem_nhds (one_mem _)
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  filter_upwards [h1, h2] with g hg hz
  exact ⟨fun x => Set.mem_iInter.mp hg x, (IntermediateField.mem_fixingSubgroup_iff _ _).mp hz ζ
    (IntermediateField.mem_adjoin_simple_self D.F ζ)⟩

theorem fixingSubgroup_residualField (hT : IsStableLatticeP D.p D.ρ D.Z T) :
    (residualField D T).fixingSubgroup = residualSubgroup T := by
  have : IsGalois D.F D.L := {}
  rw [residualField_eq]
  exact InfiniteGalois.fixingSubgroup_fixedField
    { toSubgroup := residualSubgroup T,
      isClosed' := Subgroup.isClosed_of_isOpen _ (isOpen_residualSubgroup hT) }

theorem finiteDimensional_residualField (hT : IsStableLatticeP D.p D.ρ D.Z T) :
    FiniteDimensional D.F (residualField D T) := by
  have : IsGalois D.F D.L := {}
  refine (InfiniteGalois.isOpen_iff_finite _).mp ?_
  rw [fixingSubgroup_residualField hT]
  exact isOpen_residualSubgroup hT

theorem isGalois_residualField (hζ : Main.ZetaSpec) (hT : IsStableLatticeP D.p D.ρ D.Z T) :
    IsGalois D.F (residualField D T) := by
  have : IsGalois D.F D.L := {}
  refine (InfiniteGalois.normal_iff_isGalois _).mp ?_
  rw [fixingSubgroup_residualField hT]
  exact residualSubgroup_normal T hζ

theorem roots_mem_residualField (hζ : Main.ZetaSpec) (x : D.L) (hx : x ^ D.p = 1) :
    x ∈ residualField D T := by
  have : NeZero D.p := ⟨(Fact.out : D.p.Prime).ne_zero⟩
  obtain ⟨i, -, rfl⟩ := (IsPrimitiveRoot.coe_units_iff.mpr (hζ D)).eq_pow_of_pow_eq_one hx
  refine pow_mem ?_ i
  rw [residualField_eq, IntermediateField.mem_fixedField_iff]
  exact fun g hg => hg.2

theorem inertia_le_residualField (hS : Arith.EnlargedSetSpec) (hζ : Main.ZetaSpec)
    (hT : IsStableLatticeP D.p D.ρ D.Z T) (q : PrimeIdeal D.F) (hq : q ∉ enlargedSet D) :
    (primeAbove D.L q).inertia Gal(D.L/D.F) ≤ (residualField D T).fixingSubgroup := by
  have hpq : (D.p : 𝓞 D.F) ∉ q.asIdeal := fun h => hq ((hS D).2.1 q h)
  have hqS : q ∉ D.S := fun h => hq ((hS D).1 h)
  have := (primeAbove_spec (L := D.L) q).2
  rw [fixingSubgroup_residualField hT]
  intro g hg
  exact ⟨fun x => residueAct_eq_self T (rho_inertia hqS hg) x,
    inertia_fixes_root q _ Fact.out hpq g hg _
      (IsPrimitiveRoot.coe_units_iff.mpr (hζ D)).pow_eq_one⟩

theorem separatingSet_spec (d : LowDatum D) (Z : Set (PrimeIdeal D.F)) (E : Finset Gal(D.L/D.F))
    (hE : IsSeparatingSet d Z ↑E) :
    IsSeparatingSet d Z ↑(separatingSet d Z) ∧ (separatingSet d Z).card ≤ E.card := by
  classical
  have hex : ∃ n, ∃ E : Finset Gal(D.L/D.F), IsSeparatingSet d Z ↑E ∧ E.card = n :=
    ⟨_, E, hE, rfl⟩
  obtain ⟨E₀, hE₀, hc⟩ := Nat.find_spec hex
  have h := Classical.epsilon_spec (p := fun E : Finset Gal(D.L/D.F) => IsSeparatingSet d Z ↑E ∧
    ∀ E' : Finset Gal(D.L/D.F), IsSeparatingSet d Z ↑E' → E.card ≤ E'.card)
    ⟨E₀, hE₀, fun E' hE' => by rw [hc]; exact Nat.find_min' hex ⟨E', hE', rfl⟩⟩
  exact ⟨h.1, h.2 E hE⟩

theorem card_bound_of_encard {X : Type} (V : Set X) (C t : ℕ) (h : V.encard ≤ C ^ (1 + t)) :
    V.Finite ∧ V.ncard ≤ 2 ^ (C * (1 + t)) := by
  rw [← Nat.cast_pow] at h
  obtain ⟨hf, hc⟩ := Set.encard_le_coe_iff_finite_ncard_le.mp h
  refine ⟨hf, hc.trans ?_⟩
  rw [pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _

theorem cocycles_closed {M : Type} [AddCommGroup M] [DistribMulAction Gal(D.L/D.F) M]
    (Z : Finset (PrimeIdeal D.F)) :
    let V := {z : Gal(D.L/D.F) → M | IsLocallyConstant z ∧ (∀ g h, z (g * h) = z g + g • z h) ∧
      ∀ q : PrimeIdeal D.F, q ∉ enlargedSet D → q ∉ Z →
        ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), z g = 0}
    0 ∈ V ∧ ∀ a ∈ V, ∀ b ∈ V, a + b ∈ V := by
  refine ⟨⟨IsLocallyConstant.const 0, fun g h => by simp, fun _ _ _ _ _ => rfl⟩,
    fun a ha b hb => ⟨IsLocallyConstant.comp₂ ha.1 hb.1 (· + ·), fun g h => ?_,
      fun q h1 h2 g hg => ?_⟩⟩
  · simp only [Pi.add_apply]
    rw [ha.2.1, hb.2.1, smul_add]
    abel
  · simp only [Pi.add_apply]
    rw [ha.2.2 q h1 h2 g hg, hb.2.2 q h1 h2 g hg, add_zero]

theorem separatingSetSpec_of (hcc : Arith.CocycleCountP) (hS : Arith.EnlargedSetSpec)
    (hL : Main.LowLatticesSpec) (hζ : Main.ZetaSpec) : SeparatingSetSpec := by
  intro D d
  have hT : IsStableLatticeP D.p D.ρ D.Z d.lattice := (hL D).1 _ d.1.1.2
  have hfin := finiteDimensional_residualField hT
  have hgal := isGalois_residualField hζ hT
  have hmu : ∀ x : D.L, x ^ D.p = 1 → x ∈ residualField D d.lattice :=
    fun x hx => roots_mem_residualField hζ x hx
  have hunr := inertia_le_residualField hS hζ hT
  let _ := residueAction d.lattice
  let _ := residueOneModule D d.lattice
  have := residue_one_finite hT
  obtain ⟨C₁, hC₁⟩ := hcc D.p D.F D.L (enlargedSet D) (residualField D d.lattice) hfin hgal hmu
    hunr (Residue D d.lattice 1) (fun g hg x => by
      rw [fixingSubgroup_residualField hT] at hg
      exact hg.1 x)
  let _ : DistribMulAction Gal(D.L/D.F) (ZMod D.p) :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl,
      smul_zero := fun _ => rfl, smul_add := fun _ _ _ => rfl }
  have : NeZero D.p := ⟨(Fact.out : D.p.Prime).ne_zero⟩
  obtain ⟨C₂, hC₂⟩ := hcc D.p D.F D.L (enlargedSet D) (residualField D d.lattice) hfin hgal hmu
    hunr (ZMod D.p) (fun _ _ _ => rfl)
  refine ⟨C₁ + C₂, fun Z => ?_⟩
  obtain ⟨hf₁, hc₁⟩ := card_bound_of_encard _ C₁ Z.card (hC₁ Z)
  obtain ⟨hf₂, hc₂⟩ := card_bound_of_encard _ C₂ Z.card (hC₂ Z)
  obtain ⟨h0₁, ha₁⟩ := cocycles_closed (M := Residue D d.lattice 1) Z
  obtain ⟨h0₂, ha₂⟩ := cocycles_closed (M := ZMod D.p) Z
  obtain ⟨E₁, hE₁, hs₁⟩ := exists_separating_finset _ _ hf₁ h0₁ ha₁ hc₁
  obtain ⟨E₂, hE₂, hs₂⟩ := exists_separating_finset _ _ hf₂ h0₂ ha₂ hc₂
  classical
  obtain ⟨hsep, hcard⟩ := separatingSet_spec d ↑Z (E₁ ∪ E₂)
    ⟨fun z hz hc ht hE => hs₁ z ⟨hz, hc, ht⟩ fun g hg =>
      hE g (Finset.mem_coe.mpr (Finset.mem_union_left _ hg)),
    fun z hz hc ht hE => hs₂ z ⟨hz, hc, ht⟩ fun g hg =>
      hE g (Finset.mem_coe.mpr (Finset.mem_union_right _ hg))⟩
  refine ⟨hsep, ?_⟩
  calc (separatingSet d ↑Z).card ≤ (E₁ ∪ E₂).card := hcard
    _ ≤ E₁.card + E₂.card := Finset.card_union_le _ _
    _ ≤ C₁ * (1 + Z.card) + C₂ * (1 + Z.card) := add_le_add hE₁ hE₂
    _ = (C₁ + C₂) * (1 + Z.card) := (add_mul _ _ _).symm

theorem strictLabelInjective_of_tame (hT : Local.TameGeneratorP) (hsec : Local.SectionFamiliesP)
    (hS : Arith.EnlargedSetSpec) (hL : Main.LowLatticesSpec) (hsep : SeparatingSetSpec) :
    StrictLabelInjective :=
  strictLabelInjective_of (fun D => (hS D).1) (fun D d => (hsec D d).2.2.2.2.1) hsep
    (tame_vanish_inertia hT hS hL)

theorem specifiedFacts_of_tame (hT : Local.TameGeneratorP) (hsec : Local.SectionFamiliesP)
    (hS : Arith.EnlargedSetSpec) (hL : Main.LowLatticesSpec) (hsep : SeparatingSetSpec) :
    SpecifiedFacts :=
  specifiedFacts_of_injective (strictLabelInjective_of_tame hT hsec hS hL hsep)

end B0199.Moment.Cube
