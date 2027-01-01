module

public import B0199.Moment.Cube.EndpointAgreement
public import B0199.Moment.Cube.ResidueModule
public import B0199.Moment.Cube.TwistedResidue
public import B0198.RamifiedCharacters.Arithmetic.DecompositionByFrobenius

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment
open scoped Pointwise

variable {D : Datum} {T : Set (SpaceP D.p D.n)}

theorem twistP_sub_one_injective (χ : PChar D.p D.F D.L) {q : PrimeIdeal D.F} (hqS : q ∉ D.S)
    (hφF : IsFrobenius D.L q (primeAbove D.L q) (selPhi D q)) :
    Function.Injective
      (twistP D.p D.ρ D.Z χ.1 (selPhi D q) - (1 : Module.End ℚ_[D.p] (SpaceP D.p D.n))) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  set a := (Multiplicative.toAdd (χ.1 (selPhi D q))).val with ha
  have hap : a ≤ D.p := (ZMod.val_lt _).le
  have hw' : (D.Z ^ a) (D.ρ (selPhi D q) w) = w := by
    have h := hw
    simp only [twistP, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero,
      mul_apply_eq_comp] at h
    exact h
  obtain ⟨hP, hl⟩ := primeAbove_spec (L := D.L) q
  refine D.noRoot q hqS _ hP hl _ hφF (D.p - a) w ?_
  have e := congrArg (D.Z ^ (D.p - a)) hw'
  rw [← mul_apply_eq_comp, ← pow_add, Nat.sub_add_cancel hap, Z_pow_p,
    one_apply_eq_self] at e
  exact e

theorem unramified_mem_localAllowed (hT : IsStableLatticeP D.p D.ρ D.Z T) (k : ℕ)
    (χ : PChar D.p D.F D.L) {q : PrimeIdeal D.F} (hqS : q ∉ D.S)
    (hφd : selPhi D q ∈ decomposition D.L (.inl q))
    (hφF : IsFrobenius D.L q (primeAbove D.L q) (selPhi D q))
    (hχ : ∀ g ∈ inertiaAt D q, χ.1 g = 1)
    (x : decomposition D.L (.inl q) → Residue D T k) (hx : IsLocallyConstant x)
    (hcross : ∀ g h, x (g * h) = x g + twistedAct D T k χ g.1 (x h))
    (hin : ∀ g : decomposition D.L (.inl q), g.1 ∈ inertiaAt D q → x g = 0) :
    x ∈ localAllowed D T k χ (.inl q) := by
  obtain ⟨hP, hl⟩ := primeAbove_spec (L := D.L) q
  have hMsurj := LinearMap.injective_iff_surjective.mp (twistP_sub_one_injective χ hqS hφF)
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (x ⟨selPhi D q, hφd⟩)
  obtain ⟨v, hv⟩ := hMsurj (y : SpaceP D.p D.n)
  let W : Gal(D.L/D.F) → SpaceP D.p D.n := fun g => twistP D.p D.ρ D.Z χ.1 g v - v
  have hW_mul : ∀ g h, W (g * h) = W g + twistP D.p D.ρ D.Z χ.1 g (W h) := by
    intro g h
    simp only [W, twist_mul, map_sub]
    abel
  have hlat : ∀ g z, z ∈ Lat D T → twistP D.p D.ρ D.Z χ.1 g z ∈ Lat D T :=
    fun g z hz => lat_twist D T χ.1 g z hz
  let Good : decomposition D.L (.inl q) → Prop := fun g =>
    ∃ h : W g.1 ∈ Lat D T, Submodule.Quotient.mk (p := lamLat D T k) ⟨W g.1, h⟩ = x g
  have good_mul : ∀ g h, Good g → Good h → Good (g * h) := by
    rintro g h ⟨hg, eg⟩ ⟨hh, eh⟩
    have hm : W (g * h).1 ∈ Lat D T := by
      rw [Subgroup.coe_mul, hW_mul]
      exact add_mem hg (hlat _ _ hh)
    refine ⟨hm, ?_⟩
    rw [hcross, ← eg, ← eh, twistedAct_mk, ← Submodule.Quotient.mk_add]
    congr 1
    apply Subtype.ext
    change W (g.1 * h.1) = W g.1 + twistP D.p D.ρ D.Z χ.1 g.1 (W h.1)
    exact hW_mul g.1 h.1
  have hW1 : W 1 = 0 := by
    simp only [W, twist_one, sub_self]
  have hx1 : x 1 = 0 := by
    have h := hcross 1 1
    rw [mul_one, OneMemClass.coe_one, twistedAct_one'] at h
    exact left_eq_add.mp h
  have hW1' : W (1 : decomposition D.L (.inl q)).1 = 0 := hW1
  have good_one : Good 1 := by
    have hm : W (1 : decomposition D.L (.inl q)).1 ∈ Lat D T := by
      rw [hW1']
      exact zero_mem _
    refine ⟨hm, ?_⟩
    rw [hx1, show (⟨W (1 : decomposition D.L (.inl q)).1, hm⟩ : Lat D T) = 0 from
      Subtype.ext hW1', Submodule.Quotient.mk_zero]
  have good_inv : ∀ g, Good g → Good g⁻¹ := by
    rintro g ⟨hg, eg⟩
    have hsum : W g⁻¹.1 + twistP D.p D.ρ D.Z χ.1 g⁻¹.1 (W g.1) = 0 := by
      rw [← hW_mul, ← Subgroup.coe_mul, inv_mul_cancel, OneMemClass.coe_one, hW1]
    have hWi : W g⁻¹.1 = -(twistP D.p D.ρ D.Z χ.1 g⁻¹.1 (W g.1)) :=
      eq_neg_of_add_eq_zero_left hsum
    have hmem : W g⁻¹.1 ∈ Lat D T := by
      rw [hWi]
      exact neg_mem (hlat _ _ hg)
    refine ⟨hmem, ?_⟩
    have hxs := hcross g⁻¹ g
    rw [inv_mul_cancel, hx1, ← eg, twistedAct_mk] at hxs
    have e : (⟨W g⁻¹.1, hmem⟩ : Lat D T) =
        -latEnd D T (twistP D.p D.ρ D.Z χ.1 g⁻¹.1) (lat_twist D T χ.1 g⁻¹.1) ⟨W g.1, hg⟩ :=
      Subtype.ext hWi
    rw [e, Submodule.Quotient.mk_neg]
    exact (eq_neg_of_add_eq_zero_left hxs.symm).symm
  let φ' : decomposition D.L (.inl q) := ⟨selPhi D q, hφd⟩
  have good_φ : Good φ' := by
    have hWφ : W φ'.1 = y := hv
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
  have good_inertia : ∀ s : decomposition D.L (.inl q), s.1 ∈ inertiaAt D q → Good s := by
    intro s hs
    have hWs : W s.1 = 0 := by
      simp only [W, twistP, hχ s.1 hs, rho_inertia hqS hs, toAdd_one, ZMod.val_zero,
        pow_zero, mul_one, one_apply_eq_self, sub_self]
    have hm : W s.1 ∈ Lat D T := by
      rw [hWs]
      exact zero_mem _
    refine ⟨hm, ?_⟩
    rw [hin s hs, show (⟨W s.1, hm⟩ : Lat D T) = 0 from Subtype.ext hWs,
      Submodule.Quotient.mk_zero]
  have hwc : Continuous W := (continuous_twist_apply D χ v).sub continuous_const
  have good_closure : ∀ t : decomposition D.L (.inl q),
      t.1 ∈ B0198.RamifiedCharacters.procyclicSubgroup (selPhi D q) → Good t := by
    intro t ht
    obtain ⟨V, hV, hVe⟩ := isOpen_induced_iff.mp (hx.isOpen_fiber (x t))
    let O : Set Gal(D.L/D.F) := {g | W g - W t.1 ∈ lamSub D T k}
    have hO : IsOpen O := (isOpen_lamSub hT k).preimage (hwc.sub continuous_const)
    have htV : t.1 ∈ V := by
      have : t ∈ Subtype.val ⁻¹' V := by
        rw [hVe]
        rfl
      exact this
    have htO : t.1 ∈ O := by
      show W t.1 - W t.1 ∈ lamSub D T k
      rw [sub_self]
      exact zero_mem _
    have hcl : t.1 ∈ closure (Subgroup.zpowers (selPhi D q) : Set Gal(D.L/D.F)) := by
      rw [← Subgroup.topologicalClosure_coe]
      exact ht
    obtain ⟨g, ⟨hgV, hgO⟩, hgz⟩ := mem_closure_iff.mp hcl (V ∩ O) (hV.inter hO) ⟨htV, htO⟩
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hgz
    obtain ⟨hn, en⟩ := good_zpow n
    have hcoe : ((φ' ^ n : decomposition D.L (.inl q)) : Gal(D.L/D.F)) = selPhi D q ^ n :=
      Subgroup.coe_zpow _ _ n
    have hxn : x (φ' ^ n) = x t := by
      have : φ' ^ n ∈ Subtype.val ⁻¹' V := by
        show ((φ' ^ n : decomposition D.L (.inl q)) : Gal(D.L/D.F)) ∈ V
        rw [hcoe]
        exact hgV
      rw [hVe] at this
      exact this
    have hdiff : W (φ' ^ n).1 - W t.1 ∈ lamSub D T k := by
      rw [hcoe]
      exact hgO
    obtain ⟨w, hw, ew⟩ := hdiff
    have hmem : W t.1 ∈ Lat D T := by
      have e : W t.1 = W (φ' ^ n).1 - (W (φ' ^ n).1 - W t.1) := by abel
      rw [e, ← ew]
      exact sub_mem hn w.2
    refine ⟨hmem, ?_⟩
    rw [← hxn, ← en, Submodule.Quotient.eq]
    have e : (⟨W t.1, hmem⟩ - ⟨W (φ' ^ n).1, hn⟩ : Lat D T) = -w := by
      apply Subtype.ext
      rw [Submodule.coe_sub, Submodule.coe_neg]
      change W t.1 - W (φ' ^ n).1 = -(w : SpaceP D.p D.n)
      rw [show (w : SpaceP D.p D.n) = (Lat D T).subtype w from rfl, ew]
      abel
    rw [e]
    exact neg_mem hw
  have good_all : ∀ g, Good g := by
    intro g
    obtain ⟨s, hs, t, ht, hst⟩ :=
      (B0198.RamifiedCharacters.decomposition_by_frobenius D.F D.L q _ hP hl _ hφF g.1).mp
        (MulAction.mem_stabilizer_iff.mp g.2)
    have hsd : s ∈ decomposition D.L (.inl q) := inertia_le_decomposition q hs
    have htd : t ∈ decomposition D.L (.inl q) := by
      have e : t = s⁻¹ * g.1 := by rw [hst, inv_mul_cancel_left]
      rw [e]
      exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hsd) g.2
    have hg : g = ⟨s, hsd⟩ * ⟨t, htd⟩ := Subtype.ext hst
    rw [hg]
    exact good_mul _ _ (good_inertia _ hs) (good_closure _ ht)
  let u : cocyclesP D.p (localTwistP D.p D.L D.ρ D.Z (.inl q)
      (χ.1.comp (decomposition D.L (.inl q)).subtype)) :=
    ⟨fun g => W g.1, hwc.comp continuous_subtype_val, fun g h => hW_mul g.1 h.1⟩
  refine ⟨u, fun h => absurd (show q ∈ D.S from h) hqS, fun _ => ?_,
    fun g => (good_all g).1, fun g => (good_all g).2.symm⟩
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨v, fun g => rfl⟩

end B0199.Moment.Cube
