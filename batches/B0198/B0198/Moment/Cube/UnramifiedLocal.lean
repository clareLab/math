module

public import B0198.Moment.Cube.PrefixExistence
public import B0198.RamifiedCharacters.Arithmetic.AbsoluteFrobenius
public import B0198.RamifiedCharacters.Arithmetic.DecompositionByFrobenius

@[expose] public section

noncomputable section

namespace B0198.Moment.Cube

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField
open scoped Pointwise

theorem selPhi_spec {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L] (p : PrimeIdeal F) :
    IsFrobenius L p (primeAbove L p) (selPhi L p) ∧ selPhi L p ∈ decomposition L (.inl p) := by
  obtain ⟨hP, hl⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := L) p
  obtain ⟨φ, hφ⟩ := B0198.RamifiedCharacters.absolute_frobenius F L p (primeAbove L p) hP hl
  have hd : φ ∈ decomposition L (.inl p) := by
    show φ ∈ MulAction.stabilizer Gal(L/F) (primeAbove L p)
    rw [MulAction.mem_stabilizer_iff]
    exact (B0198.RamifiedCharacters.decomposition_by_frobenius F L p _ hP hl φ hφ φ).mpr
      ⟨1, Subgroup.one_mem _, φ, Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers φ),
        (one_mul φ).symm⟩
  exact Classical.epsilon_spec (p := fun φ : Gal(L/F) =>
    IsFrobenius L p (primeAbove L p) φ ∧ φ ∈ decomposition L (.inl p)) ⟨φ, hφ, hd⟩

variable {D : Datum} {T : Set (Space D.n)}

theorem twistedAction_mk (hT : ∀ g, ∀ x ∈ T, D.ρ g x ∈ T) (m : ℕ) (a : SquareClass D.F)
    (g : Gal(D.L/D.F)) (y : Lat D T) :
    twistedAction D T m a g (toResidue D T m y) =
      toResidue D T m (((quadraticCharacter D.L a g : ℤˣ) : ℤ) • latMap hT g y) := by
  unfold twistedAction
  rw [residueAction_mk hT]
  unfold toResidue
  rw [QuotientAddGroup.mk_zsmul]

theorem mem_lat_of_mem_scaled {m : ℕ} {z : Space D.n} (hz : z ∈ scaled D T m) :
    z ∈ Lat D T := by
  obtain ⟨w, hw, rfl⟩ := AddSubgroup.mem_map.mp hz
  exact AddSubgroup.nsmul_mem _ hw _

theorem unramified_mem_localAllowed (d : LowDatum D) (m : ℕ) (a : SquareClass D.F)
    (q : PrimeIdeal D.F) (hqS : q ∉ D.S)
    (hχ : ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), quadraticCharacter D.L a g = 1)
    (x : decomposition D.L (.inl q) → Residue D d.lattice m) (hx : IsLocallyConstant x)
    (hcross : ∀ g h, x (g * h) = x g + twistedAction D d.lattice m a g.1 (x h))
    (hin : ∀ g, g.1 ∈ (primeAbove D.L q).inertia Gal(D.L/D.F) → x g = 0) :
    x ∈ localAllowed d m a (.inl q) := by
  have hT := lowLattice_stable d
  obtain ⟨hP, hl⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) q
  obtain ⟨hφF, hφd⟩ := selPhi_spec (L := D.L) q
  let χ : Gal(D.L/D.F) → ℚ_[2] := fun g => (((quadraticCharacter D.L a g : ℤˣ) : ℤ) : ℚ_[2])
  have hχ1 : ∀ g, χ g = 1 ∨ χ g = -1 := by
    intro g
    rcases Int.units_eq_one_or (quadraticCharacter D.L a g) with h | h <;> simp [χ, h]
  let M : Space D.n →ₗ[ℚ_[2]] Space D.n := χ (selPhi D.L q) • D.ρ (selPhi D.L q) - LinearMap.id
  have hMinj : Function.Injective M := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have hw' : χ (selPhi D.L q) • D.ρ (selPhi D.L q) w = w := by
      have h := hw
      simp only [M, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        sub_eq_zero] at h
      exact h
    refine D.noFrob q hqS _ hP hl _ hφF w ?_
    rcases hχ1 (selPhi D.L q) with h | h
    · left
      rwa [h, one_smul] at hw'
    · right
      rw [h, neg_smul, one_smul] at hw'
      exact neg_eq_iff_eq_neg.mp hw'
  have hMsurj : Function.Surjective M := LinearMap.injective_iff_surjective.mp hMinj
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (x ⟨selPhi D.L q, hφd⟩)
  obtain ⟨v, hv⟩ := hMsurj (y : Space D.n)
  let W : decomposition D.L (.inl q) → Space D.n := fun g => χ g.1 • D.ρ g.1 v - v
  have hstab : ∀ g z, z ∈ Lat D d.lattice → χ g • D.ρ g z ∈ Lat D d.lattice := by
    intro g z hz
    rcases hχ1 g with h | h
    · rw [h, one_smul]
      exact lat_stable hT g z hz
    · rw [h, neg_smul, one_smul]
      exact neg_mem (lat_stable hT g z hz)
  have hres : ∀ g z (hz : z ∈ Lat D d.lattice),
      twistedAction D d.lattice m a g (toResidue D d.lattice m ⟨z, hz⟩) =
        toResidue D d.lattice m ⟨χ g • D.ρ g z, hstab g z hz⟩ := by
    intro g z hz
    rw [twistedAction_mk hT]
    congr 1
  have hW_mul : ∀ g h, W (g * h) = W g + χ g.1 • D.ρ g.1 (W h) := by
    intro g h
    have e1 : χ (g * h).1 = χ g.1 * χ h.1 := by simp [χ, map_mul]
    have e2 : D.ρ (g * h).1 v = D.ρ g.1 (D.ρ h.1 v) := by
      rw [Subgroup.coe_mul, map_mul, mul_apply_eq_comp]
    simp only [W]
    rw [e1, e2, map_sub, map_smul, smul_sub, smul_smul]
    abel
  let Good : decomposition D.L (.inl q) → Prop := fun g =>
    ∃ h : W g ∈ Lat D d.lattice, toResidue D d.lattice m ⟨W g, h⟩ = x g
  have good_mul : ∀ g h, Good g → Good h → Good (g * h) := by
    rintro g h ⟨hg, eg⟩ ⟨hh, eh⟩
    refine ⟨by rw [hW_mul]; exact add_mem hg (hstab _ _ hh), ?_⟩
    rw [hcross, ← eg, ← eh, hres g.1 _ hh]
    unfold toResidue
    rw [← QuotientAddGroup.mk_add]
    congr 1
    exact Subtype.ext (hW_mul g h)
  have htw1 : ∀ z, twistedAction D d.lattice m a 1 z = z := by
    intro z
    unfold twistedAction
    rw [map_one, Units.val_one, one_smul, residueAction_one hT]
  have hx1 : x 1 = 0 := by
    have h := hcross 1 1
    rw [mul_one] at h
    have h2 : twistedAction D d.lattice m a (1 : decomposition D.L (.inl q)).1 (x 1) = 0 :=
      add_eq_left.mp h.symm
    rwa [OneMemClass.coe_one, htw1] at h2
  have hW1 : W 1 = 0 := by
    simp only [W, OneMemClass.coe_one, map_one, Units.val_one, one_apply_eq_self, χ,
      Int.cast_one, one_smul, sub_self]
  have good_one : Good 1 := ⟨by rw [hW1]; exact zero_mem _, by
    rw [hx1]
    unfold toResidue
    rw [← QuotientAddGroup.mk_zero]
    congr 1
    exact Subtype.ext hW1⟩
  have good_inv : ∀ g, Good g → Good g⁻¹ := by
    rintro g ⟨hg, eg⟩
    have hsum : W g⁻¹ + χ g⁻¹.1 • D.ρ g⁻¹.1 (W g) = 0 := by
      rw [← hW_mul, inv_mul_cancel, hW1]
    have hWi : W g⁻¹ = -(χ g⁻¹.1 • D.ρ g⁻¹.1 (W g)) := eq_neg_of_add_eq_zero_left hsum
    have hmem : W g⁻¹ ∈ Lat D d.lattice := by
      rw [hWi]
      exact neg_mem (hstab _ _ hg)
    refine ⟨hmem, ?_⟩
    have hxs := hcross g⁻¹ g
    rw [inv_mul_cancel, hx1, ← eg, hres _ _ hg] at hxs
    have e : toResidue D d.lattice m ⟨W g⁻¹, hmem⟩ =
        -toResidue D d.lattice m ⟨χ g⁻¹.1 • D.ρ g⁻¹.1 (W g), hstab _ _ hg⟩ := by
      unfold toResidue
      rw [← QuotientAddGroup.mk_neg]
      congr 1
      exact Subtype.ext hWi
    rw [e]
    exact (eq_neg_of_add_eq_zero_left hxs.symm).symm
  let φ' : decomposition D.L (.inl q) := ⟨selPhi D.L q, hφd⟩
  have good_φ : Good φ' := by
    have hWφ : W φ' = y := hv
    refine ⟨by rw [hWφ]; exact y.2, ?_⟩
    rw [← hy]
    congr 1
    exact Subtype.ext hWφ
  have good_zpow : ∀ n : ℤ, Good (φ' ^ n) := by
    intro n
    induction n using Int.induction_on with
    | zero => rw [zpow_zero]; exact good_one
    | succ i ih => rw [zpow_add_one]; exact good_mul _ _ ih good_φ
    | pred i ih => rw [zpow_sub_one]; exact good_mul _ _ ih (good_inv _ good_φ)
  have good_inertia : ∀ s : decomposition D.L (.inl q),
      s.1 ∈ (primeAbove D.L q).inertia Gal(D.L/D.F) → Good s := by
    intro s hs
    have hWs : W s = 0 := by
      simp only [W, χ, hχ s.1 hs, Units.val_one, Int.cast_one, one_smul,
        D.unram q hqS _ hP hl s.1 hs, one_apply_eq_self, sub_self]
    refine ⟨by rw [hWs]; exact zero_mem _, ?_⟩
    rw [hin s hs]
    unfold toResidue
    rw [← QuotientAddGroup.mk_zero]
    congr 1
    exact Subtype.ext hWs
  have hwc : Continuous fun g : Gal(D.L/D.F) => χ g • D.ρ g v - v := by
    have hχc : Continuous χ :=
      ((isLocallyConstant_quadraticCharacter (L := D.L) a).comp
        fun u : ℤˣ => ((u : ℤ) : ℚ_[2])).continuous
    exact (hχc.smul (D.cont.comp (continuous_id.prodMk continuous_const))).sub
      continuous_const
  have good_closure : ∀ t : decomposition D.L (.inl q),
      t.1 ∈ B0198.RamifiedCharacters.procyclicSubgroup (selPhi D.L q) →
        Good t := by
    intro t ht
    obtain ⟨V, hV, hVe⟩ := isOpen_induced_iff.mp (hx.isOpen_fiber (x t))
    let O : Set Gal(D.L/D.F) := {g | χ g • D.ρ g v - v - W t ∈ scaled D d.lattice m}
    have hO : IsOpen O :=
      (isOpen_scaled_pow (lowLattice_isStable d) m).preimage (hwc.sub continuous_const)
    have htV : t.1 ∈ V := by
      have : t ∈ Subtype.val ⁻¹' V := by
        rw [hVe]
        rfl
      exact this
    have htO : t.1 ∈ O := by
      show W t - W t ∈ scaled D d.lattice m
      rw [sub_self]
      exact zero_mem _
    have hcl : t.1 ∈ closure (Subgroup.zpowers (selPhi D.L q) : Set Gal(D.L/D.F)) := by
      rw [← Subgroup.topologicalClosure_coe]
      exact ht
    obtain ⟨g, ⟨hgV, hgO⟩, hgz⟩ := mem_closure_iff.mp hcl (V ∩ O) (hV.inter hO) ⟨htV, htO⟩
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hgz
    obtain ⟨hn, en⟩ := good_zpow n
    have hcoe : ((φ' ^ n : decomposition D.L (.inl q)) : Gal(D.L/D.F)) = selPhi D.L q ^ n :=
      Subgroup.coe_zpow _ _ n
    have hxn : x (φ' ^ n) = x t := by
      have : φ' ^ n ∈ Subtype.val ⁻¹' V := by
        show ((φ' ^ n : decomposition D.L (.inl q)) : Gal(D.L/D.F)) ∈ V
        rw [hcoe]
        exact hgV
      rw [hVe] at this
      exact this
    have hdiff : W (φ' ^ n) - W t ∈ scaled D d.lattice m := by
      show χ (φ' ^ n).1 • D.ρ (φ' ^ n).1 v - v - W t ∈ scaled D d.lattice m
      rw [hcoe]
      exact hgO
    have hmem : W t ∈ Lat D d.lattice := by
      have e : W t = W (φ' ^ n) - (W (φ' ^ n) - W t) := by abel
      rw [e]
      exact sub_mem hn (mem_lat_of_mem_scaled hdiff)
    refine ⟨hmem, ?_⟩
    rw [← hxn, ← en]
    unfold toResidue
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
    have e : ((-⟨W t, hmem⟩ + ⟨W (φ' ^ n), hn⟩ : Lat D d.lattice) : Space D.n) =
        W (φ' ^ n) - W t := by
      simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg]
      abel
    rw [e]
    exact hdiff
  have good_all : ∀ g, Good g := by
    intro g
    have hgP : g.1 • primeAbove D.L q = primeAbove D.L q :=
      MulAction.mem_stabilizer_iff.mp g.2
    obtain ⟨s, hs, t, ht, hst⟩ :=
      (B0198.RamifiedCharacters.decomposition_by_frobenius D.F D.L q _ hP hl _ hφF g.1).mp hgP
    have hsd : s ∈ decomposition D.L (.inl q) := Ideal.inertia_le_stabilizer _ hs
    have htd : t ∈ decomposition D.L (.inl q) := by
      have e : t = s⁻¹ * g.1 := by rw [hst, inv_mul_cancel_left]
      rw [e]
      exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hsd) g.2
    have hg : g = ⟨s, hsd⟩ * ⟨t, htd⟩ := Subtype.ext hst
    rw [hg]
    exact good_mul _ _ (good_inertia _ hs) (good_closure _ ht)
  let u : B0198.Twists.cocycles (localTwist D.L D.ρ (.inl q)
      ((quadraticCharacter D.L a).comp (decomposition D.L (.inl q)).subtype)) :=
    ⟨W, hwc.comp continuous_subtype_val, fun g h => hW_mul g h⟩
  refine ⟨u, fun h => absurd h hqS, fun _ => ?_, fun g => (good_all g).1,
    fun g => (good_all g).2.symm⟩
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨v, fun g => rfl⟩

end B0198.Moment.Cube
