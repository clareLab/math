module

public import B0199.Moment.Cube.TameFixed
public import B0199.Moment.Local.InertiaCocycles

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Finset
open scoped Pointwise

variable {D : Datum} {T : Set (SpaceP D.p D.n)}

theorem isLocallyConstant_toResidue (hTs : IsStableLatticeP D.p D.ρ D.Z T) (k : ℕ) :
    IsLocallyConstant (toResidue D T k) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  by_cases hx : x ∈ Lat D T
  · have hU : IsOpen ((fun y => y - x) ⁻¹' (lamSub D T k : Set (SpaceP D.p D.n))) :=
      (isOpen_lamSub hTs k).preimage (continuous_id.sub continuous_const)
    have hx0 : x ∈ (fun y => y - x) ⁻¹' (lamSub D T k : Set (SpaceP D.p D.n)) := by
      simp only [Set.mem_preimage, sub_self, SetLike.mem_coe]
      exact zero_mem _
    filter_upwards [hU.mem_nhds hx0] with y hy
    simp only [Set.mem_preimage, SetLike.mem_coe] at hy
    obtain ⟨z, hz, e⟩ := hy
    obtain ⟨v, hv⟩ := (mem_lamLat_iff D T k z).mp hz
    have e' : (z : SpaceP D.p D.n) = y - x := e
    have hy' : y ∈ Lat D T := by
      have h : y = (y - x) + x := by abel
      rw [h, ← e']
      exact add_mem z.2 hx
    rw [toResidue_eq_iff hy' hx]
    exact ⟨v, v.2, by rw [← e', hv]⟩
  · filter_upwards [(isCompact_lat hTs).isClosed.isOpen_compl.mem_nhds hx] with y hy
    have hy' : y ∉ Lat D T := hy
    simp [toResidue, hx, hy']

def scalarAct (k : ℕ) (a : Multiplicative (ZMod D.p)) : Module.End ℤ_[D.p] (Residue D T k) :=
  residueEnd D T k (latEnd D T (twistP D.p D.ρ D.Z (fun _ => a) 1) (lat_twist D T _ 1))
    (latEnd_commute D T _ _ (twist_commute_lam D _ 1))

theorem scalarAct_mk (k : ℕ) (a : Multiplicative (ZMod D.p)) (y : Lat D T) :
    scalarAct (T := T) k a (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk
        (latEnd D T (twistP D.p D.ρ D.Z (fun _ => a) 1) (lat_twist D T _ 1) y) :=
  rfl

variable (T) in
abbrev scalarAction (k : ℕ) : DistribMulAction (Multiplicative (ZMod D.p)) (Residue D T k) where
  smul a x := scalarAct k a x
  one_smul x := by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change scalarAct k 1 _ = _
    rw [scalarAct_mk]
    congr 1
    apply Subtype.ext
    change twistP D.p D.ρ D.Z (fun _ => (1 : Multiplicative (ZMod D.p))) 1 (y : SpaceP D.p D.n) = y
    rw [twistP_eq_extRep, Prod.mk_one_one, map_one]
    rfl
  mul_smul a b x := by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change scalarAct k (a * b) _ = scalarAct k a (scalarAct k b _)
    rw [scalarAct_mk, scalarAct_mk, scalarAct_mk]
    congr 1
    apply Subtype.ext
    change extRep D (1, a * b) (y : SpaceP D.p D.n) = extRep D (1, a) (extRep D (1, b) y)
    rw [← mul_apply_eq_comp, ← map_mul, Prod.mk_mul_mk, one_mul]
  smul_zero a := map_zero (scalarAct k a)
  smul_add a := map_add (scalarAct k a)

theorem twistedAct_eq_scalarAct {k : ℕ} (χ : PChar D.p D.F D.L) {s : Gal(D.L/D.F)}
    (hs : D.ρ s = 1) (x : Residue D T k) : twistedAct D T k χ s x = scalarAct k (χ.1 s) x := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [twistedAct_mk, scalarAct_mk]
  congr 1
  apply Subtype.ext
  change twistP D.p D.ρ D.Z χ.1 s (y : SpaceP D.p D.n) = twistP D.p D.ρ D.Z (fun _ => χ.1 s) 1 y
  simp only [twistP, hs, map_one]

theorem twistedAct_toResidue {k : ℕ} (χ : PChar D.p D.F D.L) (g : Gal(D.L/D.F))
    {y : SpaceP D.p D.n} (hy : y ∈ Lat D T) :
    twistedAct D T k χ g (toResidue D T k y) =
      toResidue D T k (twistP D.p D.ρ D.Z χ.1 g y) := by
  rw [toResidue_of_mem hy, toResidue_of_mem (lat_twist D T χ.1 g y hy), twistedAct_mk]
  rfl

theorem toResidue_twist_sub {k : ℕ} (χ : PChar D.p D.F D.L) {g : Gal(D.L/D.F)}
    (hres : ∀ y ∈ Lat D T, InLamPow D T (k + 1) (D.ρ g y - y)) {w : SpaceP D.p D.n}
    (hw : lam D w ∈ Lat D T) :
    twistP D.p D.ρ D.Z χ.1 g w - w ∈ Lat D T ∧
      toResidue D T k (twistP D.p D.ρ D.Z χ.1 g w - w) =
        toResidue D T k ((D.Z ^ (Multiplicative.toAdd (χ.1 g)).val - 1) w) := by
  set a := (Multiplicative.toAdd (χ.1 g)).val
  have h1 : (D.Z ^ a - 1) w ∈ Lat D T := by
    rw [Z_pow_sub_one_eq, mul_apply_eq_comp]
    exact sum_Z_pow_mem D T a _ hw
  obtain ⟨y, hy, e⟩ := hres (lam D w) hw
  have h2 : D.ρ g w - w = (lam D ^ k) y := by
    apply lam_injective D
    have e1 : lam D (D.ρ g w) = D.ρ g (lam D w) := by
      rw [← mul_apply_eq_comp, ← (rho_commute_lam D g).eq, mul_apply_eq_comp]
    rw [map_sub, e1, e, ← mul_apply_eq_comp, ← pow_succ']
  have hc : Commute (D.Z ^ a) (lam D ^ k) :=
    (((Commute.refl D.Z).sub_right (Commute.one_right D.Z)).pow_left a).pow_right k
  have h3 : InLamPow D T k ((D.Z ^ a) (D.ρ g w - w)) :=
    ⟨(D.Z ^ a) y, lat_Z_pow D T a y hy, by rw [h2, ← mul_apply_eq_comp, hc.eq]; rfl⟩
  have e2 : twistP D.p D.ρ D.Z χ.1 g w - w = (D.Z ^ a - 1) w + (D.Z ^ a) (D.ρ g w - w) := by
    simp only [twistP, mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self, map_sub]
    abel
  have hmem : twistP D.p D.ρ D.Z χ.1 g w - w ∈ Lat D T := by
    rw [e2]
    exact add_mem h1 h3.mem
  refine ⟨hmem, (toResidue_eq_iff hmem h1).mpr ?_⟩
  rw [e2, add_sub_cancel_left]
  exact h3

theorem exists_coboundary_of_mem_localAllowed {k : ℕ} {χ : PChar D.p D.F D.L}
    {q : PrimeIdeal D.F} (hqS : q ∉ D.S) (hτ : selTau D q ∈ inertiaAt D q)
    (hγ : Multiplicative.toAdd (χ.1 (selTau D q)) ≠ 0) {θ : Gal(D.L/D.F) → Residue D T k}
    (hθ : (fun g : decomposition D.L (.inl q) => θ g.1) ∈ localAllowed D T k χ (.inl q)) :
    ∃ w : SpaceP D.p D.n, lam D w ∈ Lat D T ∧ ∀ g ∈ decomposition D.L (.inl q),
      twistP D.p D.ρ D.Z χ.1 g w - w ∈ Lat D T ∧
        θ g = toResidue D T k (twistP D.p D.ρ D.Z χ.1 g w - w) := by
  obtain ⟨u, -, hu0, hu, hθu⟩ := hθ
  have h1 := hu0 hqS
  rw [Submodule.Quotient.mk_eq_zero] at h1
  obtain ⟨v, hv⟩ := h1
  have hτd : selTau D q ∈ decomposition D.L (.inl q) := inertia_le_decomposition q hτ
  have e1 : ∀ g : decomposition D.L (.inl q), u.1 g = twistP D.p D.ρ D.Z χ.1 g v - v :=
    fun g => hv g
  obtain ⟨W, hW, hWc, hWe⟩ := exists_lam_eq_mul (T := T) hγ
  have c1 : Commute W (D.Z ^ (Multiplicative.toAdd (χ.1 (selTau D q))).val - 1) :=
    (hWc.pow_right _).sub_right (Commute.one_right _)
  have hZv : (D.Z ^ (Multiplicative.toAdd (χ.1 (selTau D q))).val - 1) v ∈ Lat D T := by
    have e := e1 ⟨_, hτd⟩
    have e3 : twistP D.p D.ρ D.Z χ.1 (selTau D q) v - v =
        (D.Z ^ (Multiplicative.toAdd (χ.1 (selTau D q))).val - 1) v := by
      simp only [twistP, rho_inertia hqS hτ, mul_one, LinearMap.sub_apply, one_apply_eq_self]
    rw [← e3, ← e]
    exact hu _
  refine ⟨v, ?_, fun g hg => ⟨?_, ?_⟩⟩
  · rw [hWe, mul_apply_eq_comp]
    have e : (D.Z ^ (Multiplicative.toAdd (χ.1 (selTau D q))).val - 1) (W v) =
        W ((D.Z ^ (Multiplicative.toAdd (χ.1 (selTau D q))).val - 1) v) := by
      rw [← mul_apply_eq_comp, ← c1.eq, mul_apply_eq_comp]
    rw [e]
    exact hW _ hZv
  · rw [← e1 ⟨g, hg⟩]
    exact hu _
  · have e := hθu ⟨g, hg⟩
    simp only at e
    rw [e, ← e1 ⟨g, hg⟩, toResidue_of_mem (hu _)]

theorem coboundary_mem_localAllowed (hT : Local.TameGeneratorP) (hζ : Main.ZetaSpec)
    (hTs : IsStableLatticeP D.p D.ρ D.Z T) {k : ℕ} (χ : PChar D.p D.F D.L) {q : PrimeIdeal D.F}
    (hqS : q ∉ D.S) (hpq : (D.p : 𝓞 D.F) ∉ q.asIdeal)
    (hres : ∀ g ∈ decomposition D.L (.inl q), ∀ y ∈ Lat D T, InLamPow D T (k + 1) (D.ρ g y - y))
    (θ : Gal(D.L/D.F) → Residue D T k) (hθ : IsLocallyConstant θ)
    (hc : ∀ g ∈ decomposition D.L (.inl q), ∀ h ∈ decomposition D.L (.inl q),
      θ (g * h) = θ g + twistedAct D T k χ g (θ h))
    {w : SpaceP D.p D.n} (hw : lam D w ∈ Lat D T)
    (hτ : θ (selTau D q) = toResidue D T k (twistP D.p D.ρ D.Z χ.1 (selTau D q) w - w))
    (hφ : θ (selPhi D q) = toResidue D T k (twistP D.p D.ρ D.Z χ.1 (selPhi D q) w - w)) :
    (fun g : decomposition D.L (.inl q) => θ g.1) ∈ localAllowed D T k χ (.inl q) := by
  have hp : D.p.Prime := Fact.out
  obtain ⟨hnorm, hφd, hφF, -⟩ := hT D q hpq
  obtain ⟨hP, hl⟩ := primeAbove_spec (L := D.L) q
  obtain ⟨U, hU⟩ : ∃ U : Gal(D.L/D.F) → SpaceP D.p D.n,
      ∀ g, U g = twistP D.p D.ρ D.Z χ.1 g w - w := ⟨_, fun _ => rfl⟩
  have hUf : U = fun g => twistP D.p D.ρ D.Z χ.1 g w - w := funext hU
  have hUc : Continuous U := by
    rw [hUf]
    exact (continuous_twist_apply D χ w).sub continuous_const
  have hUmem : ∀ g ∈ decomposition D.L (.inl q), U g ∈ Lat D T := fun g hg => by
    rw [hU]
    exact (toResidue_twist_sub χ (hres g hg) hw).1
  have hU_mul : ∀ g h, U (g * h) = U g + twistP D.p D.ρ D.Z χ.1 g (U h) := by
    intro g h
    simp only [hU, twist_mul, map_sub]
    abel
  obtain ⟨δ, hδ⟩ : ∃ δ : Gal(D.L/D.F) → Residue D T k,
      ∀ g, δ g = θ g - toResidue D T k (U g) := ⟨_, fun _ => rfl⟩
  have hδf : δ = fun g => θ g - toResidue D T k (U g) := funext hδ
  have hδl : IsLocallyConstant δ := by
    rw [hδf]
    exact IsLocallyConstant.comp₂ hθ ((isLocallyConstant_toResidue hTs k).comp_continuous hUc)
      fun a b => a - b
  have hδc : ∀ g ∈ decomposition D.L (.inl q), ∀ h ∈ decomposition D.L (.inl q),
      δ (g * h) = δ g + twistedAct D T k χ g (δ h) := by
    intro g hg h hh
    have e1 : toResidue D T k (U (g * h)) = toResidue D T k (U g) +
        twistedAct D T k χ g (toResidue D T k (U h)) := by
      rw [twistedAct_toResidue χ g (hUmem h hh), hU_mul,
        toResidue_add (hUmem g hg) (lat_twist D T χ.1 g _ (hUmem h hh))]
    rw [hδ, hδ, hδ, hc g hg h hh, e1, map_sub]
    abel
  have hδ1 : δ 1 = 0 := by
    have e := hδc 1 (one_mem _) 1 (one_mem _)
    rw [mul_one, twistedAct_one'] at e
    exact left_eq_add.mp e
  have hτI : selTau D q ∈ inertiaAt D q := hnorm.1
  have hδτ : δ (selTau D q) = 0 := by rw [hδ, hτ, hU, sub_self]
  have hI : ∀ s ∈ inertiaAt D q, δ s = 0 := by
    let _ := scalarAction T k
    let _ : TopologicalSpace (Residue D T k) := ⊥
    have _ : DiscreteTopology (Residue D T k) := ⟨rfl⟩
    let _ : TopologicalSpace (Multiplicative (ZMod D.p)) := ⊥
    have _ : DiscreteTopology (Multiplicative (ZMod D.p)) := ⟨rfl⟩
    have : Finite (Residue D T k) := residue_finite hTs k
    have hpM : IsAddPGroup D.p (Residue D T k) := fun x =>
      ⟨k, residue_pow_nsmul_eq_zero k x⟩
    have hQ : IsPGroup D.p (Multiplicative (ZMod D.p)) := fun x => ⟨1, by
      rw [pow_one, ← ofAdd_toAdd x, ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
        ofAdd_zero]⟩
    let ρI : (primeAbove D.L q).inertia Gal(D.L/D.F) →* Multiplicative (ZMod D.p) :=
      χ.1.comp (Subgroup.subtype _)
    have hρc : Continuous ρI := (χ.2.comp_continuous continuous_subtype_val).continuous
    obtain ⟨π, y, hπ, hy⟩ := exists_uniformiser_root (L := D.L) q hp.pos
    have hτy : selTau D q y = (zetaL D : D.L) * y := hnorm.2 π y hπ hy
    have key := Local.inertia_cocycles_eq q (primeAbove D.L q) hpq hP hl (zetaL D : D.L)
      (IsPrimitiveRoot.coe_units_iff.mpr (hζ D)) π y hy ⟨_, hτI⟩ hτy
      (Multiplicative (ZMod D.p)) (Residue D T k) ρI hρc hQ hpM
      (fun s => δ s.1) (fun _ => 0)
      ((hδl.comp_continuous continuous_subtype_val).continuous) continuous_const
      (fun s t => by
        change δ (s.1 * t.1) = δ s.1 + scalarAct k (χ.1 s.1) (δ t.1)
        rw [hδc s.1 (inertia_le_decomposition q s.2) t.1 (inertia_le_decomposition q t.2),
          twistedAct_eq_scalarAct χ (rho_inertia hqS s.2)])
      (fun s t => by simp)
      hδτ
    intro s hs
    exact congrFun key ⟨s, hs⟩
  have hδinv : ∀ g ∈ decomposition D.L (.inl q), δ g = 0 → δ g⁻¹ = 0 := by
    intro g hg h0
    have e := hδc g hg g⁻¹ (inv_mem hg)
    rw [mul_inv_cancel, hδ1, h0, zero_add] at e
    have e' := congrArg (twistedAct D T k χ g⁻¹) e
    rw [← twistedAct_mul, inv_mul_cancel, twistedAct_one', map_zero] at e'
    exact e'.symm
  let K : Subgroup Gal(D.L/D.F) :=
    { carrier := {g | g ∈ decomposition D.L (.inl q) ∧ δ g = 0}
      mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by
        rw [hδc a ha.1 b hb.1, ha.2, hb.2, map_zero, add_zero]⟩
      one_mem' := ⟨one_mem _, hδ1⟩
      inv_mem' := fun {a} ha => ⟨inv_mem ha.1, hδinv a ha.1 ha.2⟩ }
  have hK : IsClosed (K : Set Gal(D.L/D.F)) :=
    (B0198.RamifiedCharacters.decomposition_closed (F := D.F) (primeAbove D.L q)).inter
      (hδl.isClosed_fiber 0)
  have hφK : selPhi D q ∈ K := ⟨hφd, by rw [hδ, hφ, hU, sub_self]⟩
  have hcl : B0198.RamifiedCharacters.procyclicSubgroup (selPhi D q) ≤ K :=
    Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.mpr hφK) hK
  have hall : ∀ g ∈ decomposition D.L (.inl q), δ g = 0 := by
    intro g hg
    obtain ⟨s, hs, t, ht, rfl⟩ :=
      (B0198.RamifiedCharacters.decomposition_by_frobenius D.F D.L q (primeAbove D.L q) hP
        hl (selPhi D q) hφF g).mp (MulAction.mem_stabilizer_iff.mp hg)
    rw [hδc s (inertia_le_decomposition q hs) t (hcl ht).1, hI s hs, (hcl ht).2, map_zero,
      add_zero]
  let u : cocyclesP D.p (localTwistP D.p D.L D.ρ D.Z (.inl q)
      (χ.1.comp (decomposition D.L (.inl q)).subtype)) :=
    ⟨fun g => U g.1, hUc.comp continuous_subtype_val, fun g h => hU_mul g.1 h.1⟩
  refine ⟨u, fun h => absurd (show q ∈ D.S from h) hqS,
    fun _ => (Submodule.Quotient.mk_eq_zero _).mpr ⟨w, fun g => hU g.1⟩,
    fun g => hUmem g.1 g.2, fun g => ?_⟩
  have e := hall g.1 g.2
  rw [hδ, sub_eq_zero, toResidue_of_mem (hUmem g.1 g.2)] at e
  exact e

end B0199.Moment.Cube
