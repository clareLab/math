module

public import B0198.RamifiedCharacters.Core.GeneratingColumns

public section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField B0198.RamifiedCharacters

variable {D : Datum}

theorem cocycle_one {a : SquareClass D.F}
    (u : cocycles (B0198.Twists.twist D.ρ (quadraticCharacter D.L a))) : u.1 1 = 0 := by
  have h : u.1 (1 * 1) = u.1 1 + B0198.Twists.twist D.ρ (quadraticCharacter D.L a) 1 (u.1 1) :=
    u.2.2 1 1
  rw [mul_one, twist_one] at h
  calc u.1 1 = (u.1 1 + u.1 1) - u.1 1 := by abel
    _ = u.1 1 - u.1 1 := by rw [← h]
    _ = 0 := sub_self _

theorem lattice_residue_mem {T : Set (Space D.n)} (hT : IsStableLattice D.ρ T)
    {a : SquareClass D.F} (u : cocycles (B0198.Twists.twist D.ρ (quadraticCharacter D.L a)))
    {I : Type} (w : I → Space D.n)
    (hspan : T = (affineDifferenceSpan
      (fun g => (B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g).restrictScalars ℤ_[2])
      u.1 w : Set (Space D.n)))
    (G : AddSubgroup (Residue D T 1 × ZMod 2))
    (hgen : ∀ g i j (h : B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g (w i) - u.1 g -
      w j ∈ Lat D T), ((toResidue D T 1 ⟨_, h⟩, 0) : Residue D T 1 × ZMod 2) ∈ G)
    (y : Space D.n) (hy : y ∈ Lat D T) :
    ((toResidue D T 1 ⟨y, hy⟩, 0) : Residue D T 1 × ZMod 2) ∈ G := by
  have toLat : ∀ x, x ∈ affineDifferenceSpan
      (fun g => (B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g).restrictScalars ℤ_[2])
      u.1 w → x ∈ Lat D T := fun x hx => (mem_lat_iff hT x).2 (by rw [hspan]; exact hx)
  have hyS := (mem_lat_iff hT y).1 hy
  rw [hspan, SetLike.mem_coe] at hyS
  unfold affineDifferenceSpan at hyS
  refine Submodule.span_induction (p := fun x _ => ∀ hx : x ∈ Lat D T,
    ((toResidue D T 1 ⟨x, hx⟩, 0) : Residue D T 1 × ZMod 2) ∈ G) ?_ ?_ ?_ ?_ hyS hy
  · rintro x ⟨g, i, j, rfl⟩ hx
    exact hgen g i j hx
  · intro hx
    have h0 : toResidue D T 1 ⟨0, hx⟩ = 0 := (toResidue_eq_zero_iff 1 _).2 (zero_mem _)
    rw [h0]
    exact zero_mem G
  · intro x z hxm hzm hx hz hxz
    have hxL := toLat x hxm
    have hzL := toLat z hzm
    convert add_mem (hx hxL) (hz hzL) using 1
    rw [Prod.mk_add_mk, add_zero, ← toResidue_add]
    rfl
  · intro r x hxm hx hrx
    have hxL := toLat x hxm
    obtain ⟨m, hm⟩ : ∃ m : ℕ, m = PadicInt.zmodRepr r := ⟨_, rfl⟩
    obtain ⟨s, hs⟩ : (2 : ℤ_[2]) ∣ r - m := by
      have h := PadicInt.sub_zmodRepr_mem r
      rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton, ← hm] at h
      exact_mod_cast h
    have hr : algebraMap ℤ_[2] ℚ_[2] r = (m : ℚ_[2]) + 2 * algebraMap ℤ_[2] ℚ_[2] s := by
      rw [show r = (m : ℤ_[2]) + 2 * s by rw [← hs]; ring, map_add, map_mul, map_natCast,
        map_ofNat]
    have hsx : algebraMap ℤ_[2] ℚ_[2] s • x ∈ Lat D T :=
      lat_smul hT (PadicInt.norm_le_one s) hxL
    have e1 : r • x = m • x + (2 : ℚ_[2]) • (algebraMap ℤ_[2] ℚ_[2] s • x) := by
      rw [← algebraMap_smul ℚ_[2] r x, hr, add_smul, mul_smul, Nat.cast_smul_eq_nsmul]
    have e2 : toResidue D T 1 ⟨r • x, hrx⟩ = m • toResidue D T 1 ⟨x, hxL⟩ := by
      have h3 : m • toResidue D T 1 ⟨x, hxL⟩ = toResidue D T 1 (m • ⟨x, hxL⟩) :=
        (QuotientAddGroup.mk_nsmul _ _ _).symm
      rw [h3, toResidue_eq_iff, AddSubgroup.coe_nsmul]
      show m • x - r • x ∈ scaled D T 1
      rw [e1, sub_add_cancel_left]
      exact neg_mem (two_smul_mem_scaled hsx)
    rw [e2]
    convert nsmul_mem (hx hxL) m using 1
    rw [Prod.smul_mk, smul_zero]

theorem exists_liftableColumn (hS : D.S ⊆ enlargedSet D) {X : ℕ} {a : SquareClass D.F}
    (hdet : ∀ T ∈ lowLattices D,
      ¬ DetectionEvent D (residualField D T) (residueAction D T 1) X a)
    (hgen : IsGenerating D.L D.ρ D.S D.C a) (hP : (largePrimes D X a).Nonempty) :
    ∃ d : LowDatum D, ∃ c ∈ representatives d 3 a, IsFull d 3 X a c ∧
      (∀ g, residueMap D d.lattice 3 1 (c g) = d.column g) ∧
        ∀ j, 3 ≤ j → HasLift d 3 j a c := by
  obtain ⟨u, sel, gen⟩ := id hgen
  have : Finite (largePrimes D X a) := (largePrimes_finite X a).to_subtype
  have hpS : ∀ p ∈ largePrimes D X a, p ∉ D.S := fun p hp h => hp.1.1 (hS h)
  have hodd2 : ∀ p : PrimeIdeal D.F, p ∉ enlargedSet D → (2 : 𝓞 D.F) ∉ p.asIdeal :=
    fun p hp h => hp (hS (D.dyadic p h))
  choose w hw using fun p : largePrimes D X a =>
    selmer_new sel (v := .inl p.1) (fun h => hpS p.1 p.2 h)
  obtain ⟨p₀, hp₀⟩ := hP
  obtain ⟨T, hTmem, e, u', sel', huT, hwT, hloc, hspan⟩ :=
    lowLattice_representative u sel gen w ⟨p₀, hp₀⟩
      (fun p => decomposition D.L (.inl p.1)) (fun p g hg => hw p g hg)
  obtain ⟨w', hw'⟩ : ∃ w' : largePrimes D X a → Space D.n,
      ∀ p, w' p = e (w p - w ⟨p₀, hp₀⟩) := ⟨_, fun _ => rfl⟩
  have hT : IsStableLattice D.ρ T := (lowLattices_spec D).1 T hTmem
  have hu : ∀ g, u'.1 g ∈ Lat D T := fun g => (mem_lat_iff hT _).2 (huT g)
  have hw'L : ∀ p, w' p ∈ Lat D T := fun p => (mem_lat_iff hT _).2 (by rw [hw']; exact hwT p)
  have hloc' : ∀ p : largePrimes D X a, ∀ g ∈ decomposition D.L (.inl p.1),
      u'.1 g = B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g (w' p) - w' p := by
    intro p g hg
    rw [hw']
    exact hloc p g hg
  have hfun : (fun i => e (w i - w ⟨p₀, hp₀⟩)) = w' := funext fun i => (hw' i).symm
  rw [hfun] at hspan
  obtain ⟨v, hvdef⟩ : ∃ v : Gal(D.L/D.F) → Residue D T 1,
      v = fun g => toResidue D T 1 ⟨u'.1 g, hu g⟩ := ⟨_, rfl⟩
  have hv1 : ∀ g, v g = toResidue D T 1 ⟨u'.1 g, hu g⟩ := fun g => by rw [hvdef]
  have vloc : IsLocallyConstant v := by
    rw [hvdef]
    exact reduction_isLocallyConstant hT 1 u' hu
  have vcross : ∀ g h, v (g * h) = v g + residueAction D T 1 g (v h) := by
    intro g h
    rw [hv1, hv1, hv1, ← twistedAction_level_one T a]
    exact reduction_crossed hT 1 u' hu g h
  have vzero : ∀ g, u'.1 g ∈ scaled D T 1 → v g = 0 := fun g h => by
    rw [hv1]
    exact (toResidue_eq_zero_iff 1 _).2 h
  have hlow : ∀ h ∈ (residualField D T).fixingSubgroup, v h = 0 := by
    by_contra hne
    push Not at hne
    refine hdet T hTmem ⟨v, vloc, vcross, hne, ?_, ?_⟩
    · intro p hpS' hcase g hg
      have odd := hodd2 p hpS'
      have hpS₁ : p ∉ D.S := fun h => hpS' (hS h)
      have hgD : g ∈ decomposition D.L (.inl p) := Ideal.inertia_le_stabilizer _ hg
      by_cases he : Even (ord p (Quotient.out a))
      · obtain ⟨x, hx⟩ := selmer_new sel' (v := .inl p) (fun h => hpS₁ h)
        apply vzero
        rw [hx g hgD, twist_inertia a p odd hpS₁ he g hg x, sub_self]
        exact zero_mem _
      · have hp : p ∈ largePrimes D X a := ⟨⟨hpS', he⟩, hcase.resolve_left he⟩
        apply vzero
        rw [hloc' ⟨p, hp⟩ g hgD]
        rcases twist_inertia_sign a hpS₁ hg (w' ⟨p, hp⟩) with h | h
        · rw [h, sub_self]
          exact zero_mem _
        · rw [h, ← neg_add', ← two_smul ℚ_[2]]
          exact neg_mem (two_smul_mem_scaled (hw'L _))
    · intro p hpS' hodd hlarge hsplit
      have hp : p ∈ largePrimes D X a := ⟨⟨hpS', hodd⟩, hlarge⟩
      have hφ := (selPhi_spec (L := D.L) p).2
      apply vzero
      rw [hloc' ⟨p, hp⟩ _ hφ]
      have hK := reduction_of_mem_fixingSubgroup hT (hsplit _ hφ) _ (hw'L ⟨p, hp⟩)
      have h2 := twist_add_mem_scaled hT a (selPhi D.L p) (hw'L ⟨p, hp⟩)
      have e2 : B0198.Twists.twist D.ρ (quadraticCharacter D.L a) (selPhi D.L p) (w' ⟨p, hp⟩) -
          w' ⟨p, hp⟩ = (B0198.Twists.twist D.ρ (quadraticCharacter D.L a) (selPhi D.L p)
            (w' ⟨p, hp⟩) + D.ρ (selPhi D.L p) (w' ⟨p, hp⟩)) -
          (D.ρ (selPhi D.L p) (w' ⟨p, hp⟩) - w' ⟨p, hp⟩) - (2 : ℚ_[2]) • w' ⟨p, hp⟩ := by
        rw [two_smul]
        abel
      rw [e2]
      exact sub_mem (sub_mem h2 hK) (two_smul_mem_scaled (hw'L _))
  have hv : IsLowColumn D T v := by
    refine ⟨vloc, vcross, fun g h hh => ?_⟩
    rw [vcross, hlow h hh, residueAction_zero_of_stable hT, add_zero]
  let d : LowDatum D := ⟨⟨T, hTmem⟩, ⟨v, (lowColumns_spec hT v).2 hv⟩⟩
  let c : Gal(D.L/D.F) → Residue D d.lattice 3 := fun g => toResidue D T 3 ⟨u'.1 g, hu g⟩
  refine ⟨d, c, reduction_mem_representatives d 3 sel' hu, ?_,
    fun g => (residueMap_toResidue (by norm_num) _).trans (hv1 g).symm, fun j hj =>
      ⟨fun g => toResidue D T j ⟨u'.1 g, hu g⟩, reduction_mem_representatives d j sel' hu,
        fun g => residueMap_toResidue hj _⟩⟩
  have hlabel : ∀ p : largePrimes D X a,
      inertiaLabel d 3 c p.1 = toResidue D T 1 ⟨-w' p, neg_mem (hw'L p)⟩ := by
    intro p
    apply inertiaLabel_three
    have hτ := (selTau_spec a (hpS p.1 p.2) (hodd2 p.1 p.2.1.1) p.2.1.2).1
    show toResidue D T 3 ⟨u'.1 (selTau D.L p.1), hu _⟩ = _
    congr 1
    apply Subtype.ext
    rw [AddSubgroup.coe_nsmul]
    show u'.1 (selTau D.L p.1) = 2 • -w' p
    rw [hloc' p _ (Ideal.inertia_le_stabilizer _ hτ),
      twist_selTau a (hpS p.1 p.2) (hodd2 p.1 p.2.1.1) p.2.1.2, two_nsmul]
    abel
  unfold IsFull
  let G := AddSubgroup.closure {m : Residue D d.lattice 1 × ZMod 2 | ∃ p ∈ largePrimes D X a,
    ∃ g : Gal(D.L/D.F),
      m = (residueAction D d.lattice 1 g (inertiaLabel d 3 c p) + d.column g, 1)}
  show G = ⊤
  have hm : ∀ p : largePrimes D X a, ∀ g, ((residueAction D T 1 g
      (toResidue D T 1 ⟨-w' p, neg_mem (hw'L p)⟩) + v g, (1 : ZMod 2)) :
        Residue D T 1 × ZMod 2) ∈ G := fun p g => AddSubgroup.subset_closure
    ⟨p.1, p.2, g, (congrArg (fun x => (residueAction D T 1 g x + v g, (1 : ZMod 2)))
      (hlabel p)).symm⟩
  have hu1 := cocycle_one u'
  have hw0 : w' ⟨p₀, hp₀⟩ = 0 := by rw [hw', sub_self, map_zero]
  have h01 : ((0, 1) : Residue D T 1 × ZMod 2) ∈ G := by
    have h := hm ⟨p₀, hp₀⟩ 1
    have e1 : residueAction D T 1 1 (toResidue D T 1 ⟨-w' ⟨p₀, hp₀⟩, neg_mem (hw'L _)⟩) +
        v 1 = 0 := by
      rw [hv1 1, residueAction_toResidue hT, ← toResidue_add, toResidue_eq_zero_iff]
      show D.ρ 1 (-w' ⟨p₀, hp₀⟩) + u'.1 1 ∈ scaled D T 1
      rw [hw0, hu1, neg_zero, map_zero, add_zero]
      exact zero_mem _
    rw [e1] at h
    exact h
  have hgens : ∀ g p q (h : B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g (w' p) -
      u'.1 g - w' q ∈ Lat D T),
      ((toResidue D T 1 ⟨_, h⟩, 0) : Residue D T 1 × ZMod 2) ∈ G := by
    intro g p q h
    convert sub_mem (hm p g) (hm q 1) using 1
    rw [Prod.mk_sub_mk, sub_self, hv1 g, hv1 1, residueAction_toResidue hT,
      residueAction_toResidue hT,
      ← toResidue_add, ← toResidue_add, ← toResidue_sub]
    congr 1
    rw [toResidue_eq_iff]
    show (D.ρ g (-w' p) + u'.1 g - (D.ρ 1 (-w' q) + u'.1 1)) -
      (B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g (w' p) - u'.1 g - w' q) ∈
        scaled D T 1
    rw [hu1, map_one, one_apply_eq_self, map_neg]
    have h2 := twist_add_mem_scaled hT a g (hw'L p)
    have e2 : -D.ρ g (w' p) + u'.1 g - (-w' q + 0) -
        (B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g (w' p) - u'.1 g - w' q) =
        (2 : ℚ_[2]) • (u'.1 g + w' q) -
          (B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g (w' p) + D.ρ g (w' p)) := by
      rw [two_smul]
      abel
    rw [e2]
    exact sub_mem (two_smul_mem_scaled (add_mem (hu g) (hw'L q))) h2
  have hlat := lattice_residue_mem hT u' w' hspan G hgens
  rw [eq_top_iff]
  rintro ⟨x, t⟩ -
  obtain ⟨y, rfl⟩ := exists_toResidue 1 x
  convert add_mem (hlat y.1 y.2) (nsmul_mem h01 t.val) using 1
  rw [Prod.smul_mk, smul_zero, Prod.mk_add_mk, zero_add, add_zero, nsmul_eq_mul, mul_one,
    ZMod.natCast_zmod_val]

theorem exists_liftableGenerating (hS : D.S ⊆ enlargedSet D) {X : ℕ} {a : SquareClass D.F}
    (ha : a ∈ LowGood D X) (hgen : IsGenerating D.L D.ρ D.S D.C a)
    (hP : (largePrimes D X a).Nonempty) : ∃ d : LowDatum D, liftableGenerating d X a := by
  obtain ⟨d, h⟩ := exists_liftableColumn hS ha.2.1.1 hgen hP
  exact ⟨d, ha, hgen, h⟩

end B0198.Moment
