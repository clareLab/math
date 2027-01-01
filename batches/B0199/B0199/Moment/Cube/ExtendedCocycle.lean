module

public import B0199.Moment.Cube.LevelOneTransfer

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Finset

variable {D : Datum} {T : Set (SpaceP D.p D.n)}

theorem liftLevel_toResidue {z : SpaceP D.p D.n} (hz : z ∈ Lat D T) :
    liftLevel D T 1 (toResidue D T 1 z) = toResidue D T 2 (lam D z) := by
  rw [toResidue_of_mem hz, toResidue_of_mem (lat_lam D T z hz), liftLevel_mk]
  congr 1

theorem residueMap_toResidue {l k : ℕ} (h : l ≤ k) {y : SpaceP D.p D.n} (hy : y ∈ Lat D T) :
    residueMap D T h (toResidue D T k y) = toResidue D T l y := by
  rw [toResidue_of_mem hy, toResidue_of_mem hy]
  rfl

theorem residueAct_toResidue (k : ℕ) (g : Gal(D.L/D.F)) {y : SpaceP D.p D.n}
    (hy : y ∈ Lat D T) :
    residueAct D T k g (toResidue D T k y) = toResidue D T k (D.ρ g y) := by
  rw [toResidue_of_mem hy, toResidue_of_mem (lat_rho D T g y hy)]
  rfl

theorem toResidue_nsmul (k n : ℕ) {y : SpaceP D.p D.n} (hy : y ∈ Lat D T) :
    toResidue D T k (n • y) = n • toResidue D T k y := by
  rw [toResidue_of_mem (nsmul_mem hy n), toResidue_of_mem hy]
  exact (map_nsmul (Submodule.mkQ (lamLat D T k)) n ⟨y, hy⟩).symm

theorem inLamPow_Z_pow_sub (a : ℕ) {w : SpaceP D.p D.n} (hw : w ∈ Lat D T) :
    InLamPow D T 2 ((D.Z ^ a) w - w - a • lam D w) := by
  induction a with
  | zero =>
    simp only [pow_zero, one_apply_eq_self, sub_self, zero_smul]
    exact inLamPow_zero 2
  | succ a ih =>
    obtain ⟨y, hy, ey⟩ := Z_pow_sub_one_mem a hw
    have e1 : (D.Z ^ (a + 1)) w = D.Z ((D.Z ^ a) w) := by rw [pow_succ', mul_apply_eq_comp]
    have e2 : lam D ((D.Z ^ a - 1) w) = D.Z ((D.Z ^ a) w) - D.Z w - (D.Z ^ a) w + w := by
      simp only [lam, LinearMap.sub_apply, one_apply_eq_self, map_sub]
      abel
    have e3 : lam D w = D.Z w - w := by simp only [lam, LinearMap.sub_apply, one_apply_eq_self]
    have e : (D.Z ^ (a + 1)) w - w - (a + 1) • lam D w =
        ((D.Z ^ a) w - w - a • lam D w) + lam D ((D.Z ^ a - 1) w) := by
      rw [e1, e2, e3, succ_nsmul]
      abel
    rw [e]
    exact ih.add ⟨y, hy, by rw [ey, pow_one, ← mul_apply_eq_comp, ← sq]⟩

theorem twistedAct_two (χ : PChar D.p D.F D.L) (g : Gal(D.L/D.F)) (x : Residue D T 2) :
    twistedAct D T 2 χ g x = residueAct D T 2 g x +
      liftLevel D T 1 ((Multiplicative.toAdd (χ.1 g)).val •
        residueAct D T 1 g (residueMap D T (by norm_num : 1 ≤ 2) x)) := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hy : (y : SpaceP D.p D.n) ∈ Lat D T := y.2
  have hρ := lat_rho D T g _ hy
  set a := (Multiplicative.toAdd (χ.1 g)).val with ha
  have e0 : (Submodule.Quotient.mk y : Residue D T 2) = toResidue D T 2 (y : SpaceP D.p D.n) :=
    (toResidue_of_mem hy).symm
  rw [e0, twistedAct_toResidue χ g hy, residueAct_toResidue 2 g hy, residueMap_toResidue _ hy,
    residueAct_toResidue 1 g hy, ← toResidue_nsmul 1 a hρ, liftLevel_toResidue (nsmul_mem hρ a),
    ← toResidue_add hρ (lat_lam D T _ (nsmul_mem hρ a))]
  have hmem : twistP D.p D.ρ D.Z χ.1 g y ∈ Lat D T := lat_twist D T χ.1 g y hy
  refine (toResidue_eq_iff hmem (add_mem hρ (lat_lam D T _ (nsmul_mem hρ a)))).mpr ?_
  have e : twistP D.p D.ρ D.Z χ.1 g y - (D.ρ g y + lam D (a • D.ρ g y)) =
      (D.Z ^ a) (D.ρ g y) - D.ρ g y - a • lam D (D.ρ g y) := by
    rw [map_nsmul]
    simp only [twistP, mul_apply_eq_comp, ← ha]
    abel
  rw [e]
  exact inLamPow_Z_pow_sub a hρ

theorem val_sub_nsmul {M : Type} [AddCommGroup M] {p : ℕ} [NeZero p] {v : M} (hv : p • v = 0)
    (a b : ZMod p) : (a - b).val • v = a.val • v - b.val • v := by
  rw [eq_sub_iff_add_eq, ← val_add_nsmul hv, sub_add_cancel]

theorem IsGaloisAction.tau_fixed {U : Type} [AddCommGroup U] [Finite U]
    {act : Gal(D.L/D.F) → U → U} (h : IsGaloisAction act) (hpU : ∀ u : U, D.p • u = 0)
    (hT : Local.TameGeneratorP) (hζ : Main.ZetaSpec) {q : PrimeIdeal D.F}
    (hpq : (D.p : 𝓞 D.F) ∉ q.asIdeal) (hN : Ideal.absNorm q.asIdeal ≡ 1 [MOD D.p])
    (htriv : ∀ s ∈ inertiaAt D q, ∀ u, act s u = u) (χ : PChar D.p D.F D.L)
    (hγ : Multiplicative.toAdd (χ.1 (selTau D q)) ≠ 0) (θ : Gal(D.L/D.F) → U)
    (hθ : IsLocallyConstant θ) (hc : ∀ g h, θ (g * h) = θ g + act g (θ h)) :
    act (selPhi D q) (θ (selTau D q)) = θ (selTau D q) := by
  have hp : D.p.Prime := Fact.out
  have : Fact (1 < D.p) := ⟨hp.one_lt⟩
  obtain ⟨hnorm, hφd, -, -⟩ := hT D q hpq
  obtain ⟨hP, hl⟩ := primeAbove_spec (L := D.L) q
  set τ := selTau D q
  set φ := selPhi D q
  set N := Ideal.absNorm q.asIdeal
  have hτI : τ ∈ inertiaAt D q := hnorm.1
  have h1 : θ 1 = 0 := by
    have e := hc 1 1
    rw [mul_one, h.one] at e
    exact left_eq_add.mp e
  have hI : ∀ s ∈ inertiaAt D q, ∀ t, θ (s * t) = θ s + θ t := fun s hs t => by
    rw [hc, htriv s hs]
  have hNp : (N : ZMod D.p) = 1 := by
    have e := (ZMod.natCast_eq_natCast_iff N 1 D.p).mpr hN
    rwa [Nat.cast_one] at e
  have hNs : ∀ x : U, N • x = x := fun x => by
    have e : N % D.p = 1 := by
      have h' := hN
      unfold Nat.ModEq at h'
      rw [h', Nat.mod_eq_of_lt hp.one_lt]
    rw [← nsmul_mod_eq (hpU x), e, one_nsmul]
  have hpow : ∀ k : ℕ, θ (τ ^ k) = k • θ τ := by
    intro k
    induction k with
    | zero => rw [pow_zero, h1, zero_smul]
    | succ k ih => rw [pow_succ, hI _ (pow_mem hτI k), ih, succ_nsmul]
  have hconjI : φ * τ * φ⁻¹ ∈ inertiaAt D q := conj_mem_inertia _ φ τ hφd hτI
  have hconj : θ (φ * τ * φ⁻¹) = act φ (θ τ) := by
    have e1 := hc (φ * τ) φ⁻¹
    have e2 := hc φ τ
    have e3 := hc φ φ⁻¹
    rw [mul_inv_cancel, h1] at e3
    rw [e1, e2, h.mul, htriv τ hτI]
    have e4 : θ φ + act φ (θ φ⁻¹) = 0 := e3.symm
    calc θ φ + act φ (θ τ) + act φ (θ φ⁻¹)
        = act φ (θ τ) + (θ φ + act φ (θ φ⁻¹)) := by abel
      _ = act φ (θ τ) := by rw [e4, add_zero]
  set g₀ := φ * τ * φ⁻¹ * (τ ^ N)⁻¹ with hg₀def
  have hg₀ : g₀ ∈ inertiaAt D q := mul_mem hconjI (inv_mem (pow_mem hτI N))
  have hinvN : θ ((τ ^ N)⁻¹) = -θ τ := by
    have e := hI (τ ^ N) (pow_mem hτI N) (τ ^ N)⁻¹
    rw [mul_inv_cancel, h1, hpow, hNs] at e
    exact (neg_eq_of_add_eq_zero_right e.symm).symm
  have hθg₀ : θ g₀ = act φ (θ τ) - θ τ := by
    rw [hg₀def, hI _ hconjI, hconj, hinvN, sub_eq_add_neg]
  have hχg₀ : Multiplicative.toAdd (χ.1 g₀) = 0 := by
    rw [hg₀def]
    simp only [map_mul, map_inv, map_pow, toAdd_mul, toAdd_inv, toAdd_pow, nsmul_eq_mul,
      hNp, one_mul]
    abel
  let ψ : (primeAbove D.L q).inertia Gal(D.L/D.F) →* Multiplicative (U × ZMod D.p) :=
    { toFun := fun s => Multiplicative.ofAdd (θ s.1, Multiplicative.toAdd (χ.1 s.1))
      map_one' := by
        show Multiplicative.ofAdd (θ 1, Multiplicative.toAdd (χ.1 1)) = 1
        rw [h1, map_one, toAdd_one]
        rfl
      map_mul' := fun a b => by
        show Multiplicative.ofAdd (θ (a.1 * b.1), Multiplicative.toAdd (χ.1 (a.1 * b.1))) = _
        rw [hI a.1 a.2, map_mul, toAdd_mul]
        rfl }
  let _ : TopologicalSpace (Multiplicative (U × ZMod D.p)) := ⊥
  have _ : DiscreteTopology (Multiplicative (U × ZMod D.p)) := ⟨rfl⟩
  have hcont : Continuous ψ :=
    ((IsLocallyConstant.comp₂ hθ (χ.2.comp Multiplicative.toAdd) fun a b =>
      Multiplicative.ofAdd (a, b)).comp_continuous continuous_subtype_val).continuous
  have hpg : IsPGroup D.p (Multiplicative (U × ZMod D.p)) := fun x =>
    ⟨1, by
      rw [pow_one, ← ofAdd_toAdd x, ← ofAdd_nsmul]
      have e : D.p • Multiplicative.toAdd x = 0 :=
        Prod.ext (by rw [Prod.smul_fst, Prod.fst_zero]; exact hpU _)
          (by rw [Prod.smul_snd, Prod.snd_zero, nsmul_eq_mul, ZMod.natCast_self, zero_mul])
      rw [e, ofAdd_zero]⟩
  obtain ⟨π, y, hπ, hy⟩ := exists_uniformiser_root (L := D.L) q hp.pos
  have hτy : τ y = (zetaL D : D.L) * y := hnorm.2 π y hπ hy
  have hmem := Local.inertia_image_cyclic q (primeAbove D.L q) hpq hP hl (zetaL D : D.L)
    (IsPrimitiveRoot.coe_units_iff.mpr (hζ D)) π y hy ⟨τ, hτI⟩ hτy _ ψ hcont hpg ⟨g₀, hg₀⟩
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have e := congrArg Multiplicative.toAdd hk
  rw [toAdd_zpow] at e
  have e1 : k • θ τ = θ g₀ := congrArg Prod.fst e
  have e2 : k • Multiplicative.toAdd (χ.1 τ) = Multiplicative.toAdd (χ.1 g₀) :=
    congrArg Prod.snd e
  rw [hχg₀, zsmul_eq_mul] at e2
  have hk0 : (k : ZMod D.p) = 0 := (mul_eq_zero.mp e2).resolve_right hγ
  obtain ⟨j, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd k D.p).mp hk0
  rw [← smul_smul, natCast_zsmul, hpU, hθg₀] at e1
  exact (sub_eq_zero.mp e1.symm)

variable {d : LowDatum D}

theorem extendedAction_inertia (hS : Arith.EnlargedSetSpec) (hζ : Main.ZetaSpec)
    (hcols : Main.LowColumnsSpec) (hstab : IsStableLatticeP D.p D.ρ D.Z d.lattice)
    {q : PrimeIdeal D.F} (hq : q ∉ enlargedSet D) :
    ∀ s ∈ inertiaAt D q, ∀ u, extendedAction d s u = u := by
  intro s hs u
  have hqS : q ∉ D.S := fun h => hq ((hS D).1 h)
  have hv : d.column s = 0 :=
    column_vanish hcols d s (inertia_le_residualField hS hζ hstab q hq hs)
  simp only [extendedAction, hv, smul_zero, sub_zero,
    residueAct_eq_self d.lattice (rho_inertia hqS hs)]

theorem extended_tame_vanish (hT : Local.TameGeneratorP) (hS : Arith.EnlargedSetSpec)
    (hζ : Main.ZetaSpec) (hcols : Main.LowColumnsSpec)
    (hstab : IsStableLatticeP D.p D.ρ D.Z d.lattice) {q : PrimeIdeal D.F}
    (hq : q ∉ enlargedSet D) (z : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p)
    (hz : IsLocallyConstant z) (hc : ∀ g h, z (g * h) = z g + extendedAction d g (z h))
    (h0 : z (selTau D q) = 0) : ∀ g ∈ inertiaAt D q, z g = 0 := by
  have hpq : (D.p : 𝓞 D.F) ∉ q.asIdeal := fun h => hq ((hS D).2.1 q h)
  have hA := extended_isGaloisAction (d := d) hstab
  have := residue_one_finite hstab
  let _ : DistribMulAction Gal(D.L/D.F) (Residue D d.lattice 1 × ZMod D.p) :=
    { smul := extendedAction d
      one_smul := hA.one
      mul_smul := hA.mul
      smul_zero := hA.zero
      smul_add := hA.add }
  have hM : IsAddPGroup D.p (Residue D d.lattice 1 × ZMod D.p) := fun x => ⟨1, Prod.ext
    (by rw [pow_one, Prod.smul_fst, Prod.fst_zero]; exact residue_one_nsmul_eq_zero D d.lattice _)
    (by rw [pow_one, Prod.smul_snd, Prod.snd_zero, nsmul_eq_mul, ZMod.natCast_self, zero_mul])⟩
  exact ((hT D q hpq).2.2.2 (Residue D d.lattice 1 × ZMod D.p) hM
    (fun x => (hA.cont x).isOpen_fiber x)
    (fun g hg => ⟨0, fun x => by
      rw [pow_zero, pow_one]
      exact extendedAction_inertia hS hζ hcols hstab hq g hg x⟩) z hz hc h0).1

variable (T) in
def lamInvTwo (x : Residue D T 2) : Residue D T 1 :=
  Classical.epsilon fun y => liftLevel D T 1 y = x

theorem liftLevel_lamInvTwo {x : Residue D T 2}
    (hx : residueMap D T (by norm_num : 1 ≤ 2) x = 0) : liftLevel D T 1 (lamInvTwo T x) = x :=
  Classical.epsilon_spec (exists_liftLevel D T 1 x hx)

theorem residueMap_liftLevel (y : Residue D T 1) :
    residueMap D T (by norm_num : 1 ≤ 2) (liftLevel D T 1 y) = 0 := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [liftLevel_mk]
  change (Submodule.Quotient.mk ((latLam D T ^ 1) z) : Residue D T 1) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  exact ⟨z, rfl⟩

theorem lamInvTwo_liftLevel (y : Residue D T 1) : lamInvTwo T (liftLevel D T 1 y) = y :=
  liftLevel_injective D T 1 (liftLevel_lamInvTwo (residueMap_liftLevel y))

theorem refCocycle_spec (d : LowDatum D) :
    refCocycle d ∈ representatives D d.lattice 2 (refChar d) ∧
      ∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (refCocycle d g) = d.column g :=
  Classical.choose_spec (Classical.choose_spec d.2)

variable (d) in
def extCocycle (χ : PChar D.p D.F D.L) (θ : Gal(D.L/D.F) → Residue D d.lattice 2)
    (g : Gal(D.L/D.F)) : Residue D d.lattice 1 × ZMod D.p :=
  (lamInvTwo d.lattice (θ g - refCocycle d g) -
      (Multiplicative.toAdd (χ.1 g) - Multiplicative.toAdd ((refChar d).1 g)).val • d.column g,
    Multiplicative.toAdd (χ.1 g) - Multiplicative.toAdd ((refChar d).1 g))

theorem extCocycle_cocycle {χ : PChar D.p D.F D.L} {θ : Gal(D.L/D.F) → Residue D d.lattice 2}
    (hθc : ∀ g h, θ (g * h) = θ g + twistedAct D d.lattice 2 χ g (θ h))
    (hθr : ∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (θ g) = d.column g) :
    ∀ g h, extCocycle d χ θ (g * h) =
      extCocycle d χ θ g + extendedAction d g (extCocycle d χ θ h) := by
  obtain ⟨hτ, hτr⟩ := refCocycle_spec d
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Gal(D.L/D.F) → ZMod D.p, ∀ g,
      ψ g = Multiplicative.toAdd (χ.1 g) - Multiplicative.toAdd ((refChar d).1 g) :=
    ⟨_, fun _ => rfl⟩
  have hψm : ∀ g h, ψ (g * h) = ψ g + ψ h := by
    intro g h
    simp only [hψ, map_mul, toAdd_mul]
    ring
  have hpv : ∀ y : Residue D d.lattice 1, D.p • y = 0 := residue_one_nsmul_eq_zero D d.lattice
  obtain ⟨a, ha⟩ : ∃ a : Gal(D.L/D.F) → Residue D d.lattice 1, ∀ g,
      a g = lamInvTwo d.lattice (θ g - refCocycle d g) := ⟨_, fun _ => rfl⟩
  have hla : ∀ g, liftLevel D d.lattice 1 (a g) = θ g - refCocycle d g := fun g => by
    rw [ha]
    exact liftLevel_lamInvTwo (by rw [map_sub, hθr, hτr, sub_self])
  have hres2 : ∀ g y, residueAct D d.lattice 2 g (liftLevel D d.lattice 1 y) =
      liftLevel D d.lattice 1 (residueAct D d.lattice 1 g y) := fun g y => by
    rw [residueAct_eq_twistedAct, twistedAct_liftLevel]
  have key : ∀ g h, a (g * h) = a g + residueAct D d.lattice 1 g (a h) +
      (ψ g).val • residueAct D d.lattice 1 g (d.column h) := by
    intro g h
    apply liftLevel_injective D d.lattice 1
    rw [map_add, map_add, hla, hla, ← hres2, hla, hψ, val_sub_nsmul (hpv _), map_sub, hθc,
      hτ.2.1, twistedAct_two χ, twistedAct_two (refChar d), hθr, hτr, map_sub]
    abel
  intro g h
  have e1 : extCocycle d χ θ (g * h) = (a (g * h) - (ψ (g * h)).val • d.column (g * h),
      ψ (g * h)) := by rw [ha, hψ]; rfl
  have e2 : extCocycle d χ θ g = (a g - (ψ g).val • d.column g, ψ g) := by rw [ha, hψ]; rfl
  have e3 : extCocycle d χ θ h = (a h - (ψ h).val • d.column h, ψ h) := by rw [ha, hψ]; rfl
  rw [e1, e2, e3]
  refine Prod.ext ?_ ?_
  · simp only [extendedAction, Prod.fst_add]
    rw [key, hψm, column_cocycle, val_add_nsmul (hpv _), map_sub, map_nsmul]
    simp only [nsmul_add]
    abel
  · simp only [extendedAction, Prod.snd_add]
    exact hψm g h

theorem extCocycle_locallyConstant {χ : PChar D.p D.F D.L}
    {θ : Gal(D.L/D.F) → Residue D d.lattice 2} (hθ : IsLocallyConstant θ) :
    IsLocallyConstant (extCocycle d χ θ) := by
  have hτ := (refCocycle_spec d).1.1
  have hψ : IsLocallyConstant fun g => Multiplicative.toAdd (χ.1 g) -
      Multiplicative.toAdd ((refChar d).1 g) :=
    IsLocallyConstant.comp₂ (χ.2.comp _) ((refChar d).2.comp _) fun a b => a - b
  have hA : IsLocallyConstant fun g => lamInvTwo d.lattice (θ g - refCocycle d g) :=
    IsLocallyConstant.comp₂ hθ hτ fun a b => lamInvTwo d.lattice (a - b)
  have h1 := IsLocallyConstant.comp₂ (IsLocallyConstant.comp₂ hA hψ fun a b => (a, b))
    (column_locallyConstant d) fun ab c => ab.1 - ab.2.val • c
  exact IsLocallyConstant.comp₂ h1 hψ fun a b => (a, b)

theorem extCocycle_inertia (hS : Arith.EnlargedSetSpec) (hζ : Main.ZetaSpec)
    (hcols : Main.LowColumnsSpec) (hstab : IsStableLatticeP D.p D.ρ D.Z d.lattice)
    {χ : PChar D.p D.F D.L} {θ : Gal(D.L/D.F) → Residue D d.lattice 2} {q : PrimeIdeal D.F}
    (hq : q ∉ enlargedSet D) {g : Gal(D.L/D.F)} (hg : g ∈ inertiaAt D q) (hθ : θ g = 0)
    (hχ : χ.1 g = 1) : extCocycle d χ θ g = 0 := by
  have hqS : q ∉ D.S := fun h => hq ((hS D).1 h)
  have hr : (refChar d).1 g = 1 := by
    by_contra hne
    exact hq ((hS D).2.2.1 d q ⟨g, hg, hne⟩)
  have hτ0 : refCocycle d g = 0 :=
    localAllowed_inertia hqS (fun s hs => by
      by_contra hne
      exact hq ((hS D).2.2.1 d q ⟨s, hs, hne⟩)) ((refCocycle_spec d).1.2.2 (.inl q))
      ⟨g, inertia_le_decomposition q hg⟩ hg
  have hv : d.column g = 0 :=
    column_vanish hcols d g (inertia_le_residualField hS hζ hstab q hq hg)
  have h0 : lamInvTwo d.lattice (0 : Residue D d.lattice 2) = 0 := by
    have e := lamInvTwo_liftLevel (T := d.lattice) 0
    rwa [map_zero] at e
  simp only [extCocycle, hθ, hτ0, hχ, hr, hv, sub_zero, toAdd_one, smul_zero, h0]
  rfl

theorem extCocycle_tau (hS : Arith.EnlargedSetSpec) (hζ : Main.ZetaSpec)
    (hcols : Main.LowColumnsSpec) (hstab : IsStableLatticeP D.p D.ρ D.Z d.lattice)
    (χ : PChar D.p D.F D.L) (θ : Gal(D.L/D.F) → Residue D d.lattice 2) {q : PrimeIdeal D.F}
    (hq : q ∉ enlargedSet D) {g : Gal(D.L/D.F)} (hg : g ∈ inertiaAt D q) :
    extCocycle d χ θ g = (lamInvTwo d.lattice (θ g), Multiplicative.toAdd (χ.1 g)) := by
  have hqS : q ∉ D.S := fun h => hq ((hS D).1 h)
  have hr : (refChar d).1 g = 1 := by
    by_contra hne
    exact hq ((hS D).2.2.1 d q ⟨g, hg, hne⟩)
  have hτ0 : refCocycle d g = 0 :=
    localAllowed_inertia hqS (fun s hs => by
      by_contra hne
      exact hq ((hS D).2.2.1 d q ⟨s, hs, hne⟩)) ((refCocycle_spec d).1.2.2 (.inl q))
      ⟨g, inertia_le_decomposition q hg⟩ hg
  have hv : d.column g = 0 :=
    column_vanish hcols d g (inertia_le_residualField hS hζ hstab q hq hg)
  simp only [extCocycle, hτ0, hr, hv, sub_zero, toAdd_one, smul_zero]

theorem extCocycle_flat {χ : PChar D.p D.F D.L} {θ : Gal(D.L/D.F) → Residue D d.lattice 2}
    (hθr : ∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (θ g) = d.column g)
    (g : Gal(D.L/D.F)) :
    θ g = refCocycle d g + liftLevel D d.lattice 1 ((extCocycle d χ θ g).1 +
      (extCocycle d χ θ g).2.val • d.column g) := by
  have hτr := (refCocycle_spec d).2
  simp only [extCocycle, sub_add_cancel]
  rw [liftLevel_lamInvTwo (by rw [map_sub, hθr, hτr, sub_self])]
  abel

end B0199.Moment.Cube
