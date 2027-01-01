module

public import B0198.Moment.Local.ConstantEntry
public import B0198.Moment.Local.UnramifiedCoboundary
public import B0198.RamifiedCharacters.Arithmetic.UnramifiedSquareRoot

@[expose] public section

namespace B0198.Moment.Local

open B0198.Arithmetic B0198.Twists NumberField B0198.Moment B0198.RamifiedCharacters
open Topology Filter

variable {D : Datum} {k : ℕ}

theorem residue_finite_level {T : Set (Space D.n)} (hT : IsStableLattice D.ρ T) (n : ℕ) :
    Finite (Residue D T n) := by
  obtain ⟨⟨M, hM⟩, -⟩ := id hT
  have hc : IsCompact T := by
    rw [hM]
    have h1 : IsCompact (integralPoints D.n) := by
      have e : integralPoints D.n = Set.pi Set.univ fun _ => Metric.closedBall (0 : ℚ_[2]) 1 := by
        ext x
        simp [integralPoints]
      rw [e]
      exact isCompact_univ_pi fun _ => isCompact_closedBall 0 1
    exact h1.image (LinearMap.continuous_of_finiteDimensional (M : Space D.n →ₗ[ℚ_[2]] Space D.n))
  have e : (Lat D T : Set (Space D.n)) = T := Set.ext fun y => mem_lat_iff hT
  have : CompactSpace (Lat D T) := isCompact_iff_compactSpace.mp (by rw [e]; exact hc)
  have ho : IsOpen ((scaled D T n).addSubgroupOf (Lat D T) : Set (Lat D T)) :=
    (AddSubgroup.isOpen_of_mem_nhds _ (scaled_mem_nhds hT n)).preimage continuous_subtype_val
  exact AddSubgroup.quotient_finite_of_isOpen _ ho

theorem quadraticCharacter_inertia {p : PrimeIdeal D.F} (odd : (2 : 𝓞 D.F) ∉ p.asIdeal)
    (a : SquareClass D.F) (hev : Even (ord p (Quotient.out a))) {i : Gal(D.L/D.F)}
    (hi : i ∈ (primeAbove D.L p).inertia Gal(D.L/D.F)) : quadraticCharacter D.L a i = 1 := by
  have over := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) p
  have fix := unramified_square_root D.F D.L p (primeAbove D.L p) odd over.1 over.2
    (Quotient.out a) (even_iff_two_dvd.mp hev) (squareRoot D.L a) (squareRoot_sq D.L a) i hi
  unfold quadraticCharacter
  simp [fix]

theorem inertia_fixes_root {p : PrimeIdeal D.F} (odd : (2 : 𝓞 D.F) ∉ p.asIdeal)
    {i : Gal(D.L/D.F)} (hi : i ∈ (primeAbove D.L p).inertia Gal(D.L/D.F)) :
    i • rootSystem D.L 2 = rootSystem D.L 2 := by
  have over := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) p
  have h4 : (rootSystem D.L 2 : D.L) ^ 4 = 1 := by
    rw [← Units.val_pow_eq_pow_val, root_four, Units.val_one]
  have hint : IsIntegral ℤ (rootSystem D.L 2 : D.L) :=
    IsIntegral.of_pow (by norm_num : 0 < 4) (by rw [h4]; exact isIntegral_one)
  let z : 𝓞 D.L := ⟨(rootSystem D.L 2 : D.L), hint⟩
  have hz : z ^ 4 = 1 := Subtype.ext (by
    change (rootSystem D.L 2 : D.L) ^ 4 = 1
    exact h4)
  have hiz : (i • z) ^ 4 = 1 := by rw [← smul_pow', hz, smul_one]
  have hmem : i • z - z ∈ primeAbove D.L p := (Ideal.mem_inertia.mp hi) z
  have := over.2
  have h2P : (2 : 𝓞 D.L) ∉ primeAbove D.L p := fun h =>
    odd ((Ideal.mem_of_liesOver (primeAbove D.L p) p.asIdeal 2).mpr (by rwa [map_ofNat]))
  have h4P : ((4 : ℕ) : 𝓞 D.L) ∉ primeAbove D.L p := by
    intro h
    apply h2P
    apply over.1.mem_of_pow_mem 2
    rw [show (2 : 𝓞 D.L) ^ 2 = ((4 : ℕ) : 𝓞 D.L) by norm_num]
    exact h
  have e := root_reduction_injective over.1 h4P hiz hz hmem
  apply Units.ext
  have := congrArg (fun x : 𝓞 D.L => (x : D.L)) e
  exact this

theorem cyclotomicFour_inertia {p : PrimeIdeal D.F} (odd : (2 : 𝓞 D.F) ∉ p.asIdeal)
    {i : Gal(D.L/D.F)} (hi : i ∈ (primeAbove D.L p).inertia Gal(D.L/D.F)) :
    cyclotomicFour (D := D) i = 1 := by
  have : IsAlgClosed D.L := IsAlgClosure.isAlgClosed (R := D.F)
  have : CharZero D.L := charZero_of_injective_algebraMap (algebraMap D.F D.L).injective
  have hp : IsPrimitiveRoot (rootSystem D.L 2) 4 := by
    have h := (rootSystem_spec D.L 2).1
    norm_num at h
    exact h
  have e := (cyclotomicFour_root (D := D) i).symm.trans (inertia_fixes_root odd hi)
  have e2 : rootSystem D.L 2 ^ (cyclotomicFour (D := D) i).val = rootSystem D.L 2 ^ 1 := by
    rw [pow_one]; exact e
  have := hp.pow_inj (ZMod.val_lt _) (by norm_num) e2
  apply ZMod.val_injective
  rw [this]
  rfl

theorem cyclotomicFour_locallyConstant (v : Place D.F) :
    IsLocallyConstant fun g : decomposition D.L v => cyclotomicFour (D := D) g.1 := by
  have : IsAlgClosed D.L := IsAlgClosure.isAlgClosed (R := D.F)
  have : CharZero D.L := charZero_of_injective_algebraMap (algebraMap D.F D.L).injective
  have hp : IsPrimitiveRoot (rootSystem D.L 2) 4 := by
    have h := (rootSystem_spec D.L 2).1
    norm_num at h
    exact h
  have ho := ((B0198.Cohomology.unitsModule D.F D.L).orbit
    (Additive.ofMul (rootSystem D.L 2))).comp_continuous
    (f := fun g : decomposition D.L v => (g.1 : (B0198.Cohomology.unitsModule D.F D.L).G))
    continuous_subtype_val
  rw [IsLocallyConstant.iff_eventually_eq] at ho ⊢
  intro g₀
  filter_upwards [ho g₀] with g hg
  have e : g.1 • rootSystem D.L 2 = g₀.1 • rootSystem D.L 2 := congrArg Additive.toMul hg
  rw [cyclotomicFour_root, cyclotomicFour_root] at e
  exact ZMod.val_injective _ (hp.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) e)

theorem cube_eq_zero_of_signs (w : CubeGroup k) (h : ∀ ε : Corner k, cornerSign ε w = 1) :
    w = 0 := by
  have b1 : ∀ x : ZMod 2, zmodSign x = 1 → x = 0 := by decide
  obtain ⟨w₁, wa, wb⟩ := w
  refine Prod.ext (funext fun j => b1 _ ?_) (Prod.ext (b1 _ ?_) (b1 _ ?_))
  · have := h (fun l => decide (l = j), false, false)
    rw [cornerSign_eq] at this
    unfold cornerSum at this
    simpa [Finset.sum_ite_eq'] using this
  · have := h (fun _ => false, true, false)
    rw [cornerSign_eq] at this
    unfold cornerSum at this
    simpa using this
  · have := h (fun _ => false, false, true)
    rw [cornerSign_eq] at this
    unfold cornerSum at this
    simpa using this

theorem isLocallyConstant_pi {X ι Y : Type} [TopologicalSpace X] [Finite ι] (F : X → ι → Y)
    (h : ∀ i, IsLocallyConstant fun x => F x i) : IsLocallyConstant F := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [Filter.eventually_all.mpr fun i =>
    (IsLocallyConstant.iff_eventually_eq _).mp (h i) x] with y hy
  exact funext hy

theorem transported_congr {G W : Type} [Group G] [AddCommGroup W] (q : Refinement W)
    (T : G → W →+ W) (i : G → Bits) (X c : G → Coefficients W) (α : G → R) {g g' h h' : G}
    (h1 : X g = X g') (h2 : X h = X h') (h3 : X (g * h) = X (g' * h')) (h4 : c g = c g')
    (h5 : T g = T g') (h6 : i g = i g') (h7 : i h = i h') (h8 : α g = α g') :
    transportedCochain q T i X c α g h = transportedCochain q T i X c α g' h' := by
  unfold transportedCochain
  rw [h1, h2, h3, h4, h5, h6, h7, h8]

theorem unramified_local_entry_at_level (hcol : Main.LocalColumnLaws) :
    UnramifiedLocalEntryAtLevel := by
  intro D d k hk p odd hS a₀ η f Z₁ Z₂ a c C hL hev hZun hdet
  have hT := lowDatum_stable d
  have hL' := hL
  obtain ⟨hηlc, -, hZ1lc, hZ2lc, hηadd, -, -, -, hcal, hchar, -, hCc, -⟩ := hL'
  have over := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) p
  have hχε : ∀ ε (i : decomposition D.L (.inl p)),
      i.1 ∈ (primeAbove D.L p).inertia Gal(D.L/D.F) → quadraticCharacter D.L (a ε) i.1 = 1 :=
    fun ε i hi => quadraticCharacter_inertia odd (a ε) (hev ε) hi
  let ε₀ : Corner k := (fun _ => false, false, false)
  have cs0 : ∀ w : CubeGroup k, cornerSign ε₀ w = 1 := fun w => by
    rw [cornerSign_eq]
    simp [cornerSum, ε₀, zmodSign]
  have hχ0 : ∀ i : decomposition D.L (.inl p), i.1 ∈ (primeAbove D.L p).inertia Gal(D.L/D.F) →
      quadraticCharacter D.L a₀ i.1 = 1 := fun i hi => by
    have h := hchar ε₀ i
    rw [cs0, mul_one, hχε ε₀ i hi] at h
    exact (Units.ext h).symm
  have hw0 : ∀ i : decomposition D.L (.inl p), i.1 ∈ (primeAbove D.L p).inertia Gal(D.L/D.F) →
      localVector η Z₁ Z₂ i.1 = 0 := fun i hi => by
    apply cube_eq_zero_of_signs
    intro ε
    have h := hchar ε i
    rw [hχε ε i hi, hχ0 i hi, Units.val_one, one_mul] at h
    exact h.symm
  have htw : ∀ (n : ℕ) (b : SquareClass D.F) (i : decomposition D.L (.inl p)),
      i.1 ∈ (primeAbove D.L p).inertia Gal(D.L/D.F) → quadraticCharacter D.L b i.1 = 1 →
      ∀ x : Residue D d.lattice n, twistedAction D d.lattice n b i.1 x = x := by
    intro n b i hi hb x
    have hρ : D.ρ i.1 = 1 := D.unram p hS (primeAbove D.L p) over.1 over.2 i.1 hi
    rw [twistedAction_of_trivial hT le_rfl (fun y _ => by
      rw [hρ, one_apply_eq_self, sub_self]; exact zero_mem _) b x, hb]
    simp
  have hA1 : ∀ i : decomposition D.L (.inl p), i.1 ∈ (primeAbove D.L p).inertia Gal(D.L/D.F) →
      ∀ x : GroupRing D d.lattice k (k + 4),
        groupRingAction a₀ (localVector η Z₁ Z₂ i.1) i.1 x = x := fun i hi x => by
    rw [hw0 i hi]
    funext e
    unfold groupRingAction
    rw [add_zero]
    exact htw _ a₀ i hi (hχ0 i hi) _
  have : Finite (Residue D d.lattice (k + 4)) := residue_finite_level hT (k + 4)
  let A := ringActionHom (n := k + 4) hT a₀ (localVector η Z₁ Z₂) (localVector_mul hL)
  have hwlc : IsLocallyConstant fun g : decomposition D.L (.inl p) => localVector η Z₁ Z₂ g.1 :=
    (isLocallyConstant_pi _ hηlc).prodMk ((hZ1lc.comp fun z => z.2.2).prodMk
      (hZ2lc.comp fun z => z.2.2))
  have hA : IsLocallyConstant A := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g₀
    have e1 := (IsLocallyConstant.iff_eventually_eq _).mp hwlc g₀
    have e2 : ∀ᶠ g in 𝓝 g₀, ∀ (x : GroupRing D d.lattice k (k + 4)) (e : CubeGroup k),
        twistedAction D d.lattice (k + 4) a₀ g.1 (x (e + localVector η Z₁ Z₂ g₀.1)) =
          twistedAction D d.lattice (k + 4) a₀ g₀.1 (x (e + localVector η Z₁ Z₂ g₀.1)) :=
      Filter.eventually_all.mpr fun x => Filter.eventually_all.mpr fun e =>
        (IsLocallyConstant.iff_eventually_eq _).mp
          ((twistedAction_orbit d a₀ (k + 4) _).comp_continuous continuous_subtype_val) g₀
    filter_upwards [e1, e2] with g h1 h2
    refine DFunLike.ext _ _ fun x => ?_
    change groupRingAction a₀ (localVector η Z₁ Z₂ g.1) g.1 x =
      groupRingAction a₀ (localVector η Z₁ Z₂ g₀.1) g₀.1 x
    rw [h1]
    funext e
    exact h2 x e
  let φ : decomposition D.L (.inl p) := ⟨selPhi D.L p, (selPhi_spec (L := D.L) p).2⟩
  obtain ⟨Cl, hClc', hClcr, -, hClI, hClcor⟩ := unramified_local_interpolant hcol D d (k + 1)
    (by omega) p odd hS A hA (fun g hg => DFunLike.ext _ _ fun x => hA1 g hg x) a
    (fun ε => specializationHom ε) hev
    (fun ε g x => specialization_corner hT ε a₀ (a ε) _ g.1 (hchar ε g) x) c hcal φ rfl (C φ)
    (fun ε => hCc ε φ)
  have hCl : IsLocalInterpolant d k (.inl p) a₀ (localVector η Z₁ Z₂) a c Cl :=
    ⟨hClc', hClcr, hClcor⟩
  refine ⟨Cl, hCl, fun q Tm hq => ⟨level_cocycle hk hL hCl hq, ?_⟩⟩
  have hcI : ∀ ε (i : decomposition D.L (.inl p)),
      i.1 ∈ (primeAbove D.L p).inertia Gal(D.L/D.F) → c ε i = 0 := fun ε i hi =>
    ((hcol D d (k + 1) (by omega) (a ε)).1 p odd hS (hev ε) (c ε) |>.mp (hcal ε)).2.2 i hi
  have hcr : ∀ ε, ∀ g h,
      c ε (g * h) = c ε g + twistedAction D d.lattice (k + 1) (a ε) g.1 (c ε h) :=
    fun ε => (localAllowed_crossed d (k + 1) (a ε) (.inl p) (hcal ε)).2
  have hCinv : ∀ g i : decomposition D.L (.inl p), i.1 ∈ (primeAbove D.L p).inertia Gal(D.L/D.F) →
      C (g * i) = C g ∧ C (i * g) = C g := by
    intro g i hi
    obtain ⟨z1, z1', z2, z2'⟩ := hZun g i hi
    refine ⟨hdet _ _ (fun ε => ?_) z1 z2, hdet _ _ (fun ε => ?_) z1' z2'⟩
    · rw [hcr, hcI ε i hi, (actionLaws hT.2 (k + 1) (a ε)).2.2.1, add_zero]
    · rw [hcr, hcI ε i hi, zero_add, htw _ (a ε) i hi (hχε ε i hi)]
  have normal := inertia_normal (F := D.F) (primeAbove D.L p)
  have hconj : ∀ h i : decomposition D.L (.inl p),
      i.1 ∈ (primeAbove D.L p).inertia Gal(D.L/D.F) →
        (h⁻¹ * i * h).1 ∈ (primeAbove D.L p).inertia Gal(D.L/D.F) := by
    intro h i hi
    have := normal.conj_mem' i (Subgroup.mem_subgroupOf.mpr hi) h
    exact Subgroup.mem_subgroupOf.mp this
  have hTm : ∀ g i : decomposition D.L (.inl p), i.1 ∈ (primeAbove D.L p).inertia Gal(D.L/D.F) →
      Tm (g * i) = Tm g := by
    intro g i hi
    refine DFunLike.ext _ _ fun t => ?_
    rw [levelStructure_eq hT hq, levelStructure_eq hT hq]
    have e : (fun j => η j (g * i).1) = (fun j => η j g.1) + fun j => η j i.1 :=
      funext fun j => hηadd g i j
    have ei : (fun j => η j i.1) = 0 := funext fun j =>
      congrFun (congrArg Prod.fst (hw0 i hi)) j
    rw [e, Subgroup.coe_mul, levelMap_mul hT a₀ _ _ g.1 i.1 t, ei]
    congr 1
    funext x
    rw [levelMap_apply, add_zero]
    exact htw 2 a₀ i hi (hχ0 i hi) _
  obtain ⟨b, hb, hbz⟩ := unramified_local_coboundary D.F D.L p odd
    (fun g => cyclotomicFour g.1)
    (levelCochain q Tm (fun g => (Z₁ g.1).2.2) (fun g => (Z₂ g.1).2.2) (fun g => (Z₁ g.1).1)
      C Cl)
    (cyclotomicFour_locallyConstant _) (levelCochain_locallyConstant hL hClc' hq)
    (fun g h => cyclotomicFour_mul g.1 h.1) (fun g => two_mul_cyclotomicFour g.1)
    (fun g i hi => by
      change cyclotomicFour (g.1 * i.1) = cyclotomicFour g.1
      rw [cyclotomicFour_mul, cyclotomicFour_inertia odd hi, mul_one])
    (fun g h i hi => by
      obtain ⟨z1, -, z2, -⟩ := hZun g i hi
      obtain ⟨z1h, -, z2h, -⟩ := hZun h i hi
      refine ⟨transported_congr _ _ _ _ _ _ (congrArg components (hCinv g i hi).1) rfl ?_
        ?_ (hTm g i hi) ?_ rfl ?_, transported_congr _ _ _ _ _ _ rfl
          (congrArg components (hCinv h i hi).1) ?_ rfl rfl rfl ?_ rfl⟩
      · change components (C (g * i * h)) = components (C (g * h))
        rw [show g * i * h = g * h * (h⁻¹ * i * h) by group, (hCinv _ _ (hconj h i hi)).1]
      · rw [hClcr, hClI i hi, map_zero, add_zero]
      · change (⟨decide ((Z₁ (g * i).1).2.2 = 1), decide ((Z₂ (g * i).1).2.2 = 1)⟩ : Bits) =
          ⟨decide ((Z₁ g.1).2.2 = 1), decide ((Z₂ g.1).2.2 = 1)⟩
        rw [z1, z2]
      · change ((Z₁ (g * i).1).1.val : R) = ((Z₁ g.1).1.val : R)
        rw [z1]
      · change components (C (g * (h * i))) = components (C (g * h))
        rw [← mul_assoc, (hCinv _ _ hi).1]
      · change (⟨decide ((Z₁ (h * i).1).2.2 = 1), decide ((Z₂ (h * i).1).2.2 = 1)⟩ : Bits) =
          ⟨decide ((Z₁ h.1).2.2 = 1), decide ((Z₂ h.1).2.2 = 1)⟩
        rw [z1h, z2h])
    (fun g h l => level_cocycle_identity hk hL hCl hq g h l)
  exact unit_boundary _ _ b hb hbz

end B0198.Moment.Local
