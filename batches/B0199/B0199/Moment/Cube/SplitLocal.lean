module

public import B0199.Moment.Cube.UnramifiedLocal
public import B0199.Moment.Local.InertiaGenerator
public import B0199.Moment.Cube.SectionActions

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment Finset
open scoped Pointwise

variable {D : Datum} {T : Set (SpaceP D.p D.n)}

theorem exists_uniformiser_root {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L]
    [IsAlgClosure K L] (q : PrimeIdeal K) {p : ℕ} (hp : 0 < p) :
    ∃ (π : Kˣ) (y : L), ord q π = 1 ∧ y ^ p = algebraMap K L π.val := by
  obtain ⟨u, hu⟩ := q.valuation_exists_uniformizer K
  have nu : u ≠ 0 := by
    intro h
    rw [h, map_zero] at hu
    exact WithZero.exp_ne_zero hu.symm
  let π := Units.mk0 u nu
  have hπ : ord q π = 1 := by
    have e := ord_valuation q π
    change q.valuation K u = _ at e
    rwa [hu, WithZero.exp_inj, neg_inj, eq_comm] at e
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed K
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K L π.val) hp
  exact ⟨π, y, hπ, hy⟩

theorem inLamPow_zero (k : ℕ) : InLamPow D T k 0 := ⟨0, zero_mem _, by rw [map_zero]⟩

theorem inLamPow_sum {k : ℕ} {ι : Type} (s : Finset ι) {f : ι → SpaceP D.p D.n}
    (h : ∀ i ∈ s, InLamPow D T k (f i)) : InLamPow D T k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact inLamPow_zero k
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (mem_insert_self i s)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem val_mul_nsmul {M : Type} [AddCommGroup M] {p : ℕ} [NeZero p] {v : M} (hv : p • v = 0)
    (a b : ZMod p) : (a * b).val • v = a.val • b.val • v := by
  rw [smul_smul, ZMod.val_mul, nsmul_mod_eq hv]

theorem scalar_mem_localAllowed (χ : PChar D.p D.F D.L) {q : PrimeIdeal D.F} (hqS : q ∉ D.S)
    (hres : ∀ g ∈ decomposition D.L (.inl q), ∀ y ∈ Lat D T, InLamPow D T 2 (D.ρ g y - y))
    (r : Residue D T 1) :
    (fun g : decomposition D.L (.inl q) => (Multiplicative.toAdd (χ.1 g.1)).val • r) ∈
      localAllowed D T 1 χ (.inl q) := by
  obtain ⟨w₀, rfl⟩ := Submodule.Quotient.mk_surjective _ r
  obtain ⟨w, hw⟩ :=
    (LinearMap.injective_iff_surjective.mp (lam_injective D)) (w₀ : SpaceP D.p D.n)
  let U : Gal(D.L/D.F) → SpaceP D.p D.n := fun g => twistP D.p D.ρ D.Z χ.1 g w - w
  have hU_mul : ∀ g h, U (g * h) = U g + twistP D.p D.ρ D.Z χ.1 g (U h) := by
    intro g h
    simp only [U, twist_mul, map_sub]
    abel
  have key : ∀ g ∈ decomposition D.L (.inl q),
      InLamPow D T 1 (U g - (Multiplicative.toAdd (χ.1 g)).val • (w₀ : SpaceP D.p D.n)) := by
    intro g hg
    set a := (Multiplicative.toAdd (χ.1 g)).val with ha
    obtain ⟨y, hy, ey⟩ := hres g hg w₀ w₀.2
    have hρw : D.ρ g w = w + lam D y := by
      apply lam_injective D
      have e1 : lam D (D.ρ g w) = D.ρ g (lam D w) := by
        rw [← mul_apply_eq_comp, ← (rho_commute_lam D g).eq, mul_apply_eq_comp]
      rw [e1, hw, map_add, hw, ← mul_apply_eq_comp, ← pow_two, ← ey]
      abel
    have h1 : (D.Z ^ a - 1) w = (∑ i ∈ range a, D.Z ^ i) (w₀ : SpaceP D.p D.n) := by
      rw [← hw, ← mul_apply_eq_comp, lam, geom_sum_mul]
    have h2 : (D.Z ^ a) (lam D y) = lam D ((D.Z ^ a) y) := by
      have c : Commute (D.Z ^ a) (lam D) :=
        ((Commute.refl D.Z).sub_right (Commute.one_right D.Z)).pow_left a
      rw [← mul_apply_eq_comp, c.eq, mul_apply_eq_comp]
    have hU : U g = (∑ i ∈ range a, D.Z ^ i) (w₀ : SpaceP D.p D.n) + lam D ((D.Z ^ a) y) := by
      simp only [U, twistP, mul_apply_eq_comp, hρw, map_add]
      rw [← ha, h2, ← h1, LinearMap.sub_apply, one_apply_eq_self]
      abel
    have e : U g - a • (w₀ : SpaceP D.p D.n) =
        ∑ i ∈ range a, (D.Z ^ i - 1) (w₀ : SpaceP D.p D.n) + lam D ((D.Z ^ a) y) := by
      rw [hU]
      simp only [LinearMap.sub_apply, one_apply_eq_self, Finset.sum_sub_distrib,
        LinearMap.sum_apply, Finset.sum_const, Finset.card_range]
      abel
    rw [e]
    exact (inLamPow_sum _ fun i _ => Z_pow_sub_one_mem i w₀.2).add
      ⟨(D.Z ^ a) y, lat_Z_pow D T a y hy, by rw [pow_one]⟩
  have hmem : ∀ g : decomposition D.L (.inl q), U g.1 ∈ Lat D T := fun g => by
    have e : U g.1 = (U g.1 - (Multiplicative.toAdd (χ.1 g.1)).val • (w₀ : SpaceP D.p D.n)) +
        (Multiplicative.toAdd (χ.1 g.1)).val • (w₀ : SpaceP D.p D.n) := by abel
    rw [e]
    exact add_mem (key g.1 g.2).mem (nsmul_mem w₀.2 _)
  have hval : ∀ g : decomposition D.L (.inl q),
      (Multiplicative.toAdd (χ.1 g.1)).val • (Submodule.Quotient.mk w₀ : Residue D T 1) =
        Submodule.Quotient.mk ⟨U g.1, hmem g⟩ := by
    intro g
    have hm2 : (Multiplicative.toAdd (χ.1 g.1)).val • (w₀ : SpaceP D.p D.n) ∈ Lat D T :=
      nsmul_mem w₀.2 _
    rw [← toResidue_of_mem (hmem g), (toResidue_eq_iff (hmem g) hm2).mpr (key g.1 g.2),
      toResidue_of_mem hm2]
    have e : (⟨(Multiplicative.toAdd (χ.1 g.1)).val • (w₀ : SpaceP D.p D.n), hm2⟩ : Lat D T) =
        (Multiplicative.toAdd (χ.1 g.1)).val • w₀ := Subtype.ext (by simp)
    rw [e]
    exact (map_nsmul (Submodule.mkQ (lamLat D T 1)) _ w₀).symm
  let u : cocyclesP D.p (localTwistP D.p D.L D.ρ D.Z (.inl q)
      (χ.1.comp (decomposition D.L (.inl q)).subtype)) :=
    ⟨fun g => U g.1,
      ((continuous_twist_apply D χ w).sub continuous_const).comp continuous_subtype_val,
      fun g h => hU_mul g.1 h.1⟩
  exact ⟨u, fun h => absurd (show q ∈ D.S from h) hqS,
    fun _ => (Submodule.Quotient.mk_eq_zero _).mpr ⟨w, fun g => rfl⟩, hmem, hval⟩

theorem hom_eq_on_decomposition {M : Type} [AddCommGroup M] [Finite M]
    (hpM : ∀ x : M, D.p • x = 0) (hT : Local.TameGeneratorP) (hζ : Main.ZetaSpec)
    {q : PrimeIdeal D.F} (hpq : (D.p : NumberField.RingOfIntegers D.F) ∉ q.asIdeal)
    (z : Gal(D.L/D.F) → M) (hz : IsLocallyConstant z)
    (hadd : ∀ g ∈ decomposition D.L (.inl q), ∀ h ∈ decomposition D.L (.inl q),
      z (g * h) = z g + z h)
    (hτ : z (selTau D q) = 0) (hφ : z (selPhi D q) = 0) :
    ∀ g ∈ decomposition D.L (.inl q), z g = 0 := by
  obtain ⟨hnorm, hφd, hφF, -⟩ := hT D q hpq
  obtain ⟨hP, hl⟩ := primeAbove_spec (L := D.L) q
  have hp : D.p.Prime := Fact.out
  have h1 : z 1 = 0 := by
    have e := hadd 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at e
    exact left_eq_add.mp e
  let ρ : (primeAbove D.L q).inertia Gal(D.L/D.F) →* Multiplicative M :=
    { toFun := fun s => Multiplicative.ofAdd (z s.1)
      map_one' := by
        show Multiplicative.ofAdd (z 1) = 1
        rw [h1]
        rfl
      map_mul' := fun a b => by
        show Multiplicative.ofAdd (z (a.1 * b.1)) = _
        rw [hadd a.1 (inertia_le_decomposition q a.2) b.1 (inertia_le_decomposition q b.2)]
        rfl }
  let _ : TopologicalSpace (Multiplicative M) := ⊥
  have _ : DiscreteTopology (Multiplicative M) := ⟨rfl⟩
  have hcont : Continuous ρ :=
    ((hz.comp_continuous continuous_subtype_val).comp Multiplicative.ofAdd).continuous
  have hpg : IsPGroup D.p (Multiplicative M) := fun x =>
    ⟨1, by rw [pow_one, ← ofAdd_toAdd x, ← ofAdd_nsmul, hpM, ofAdd_zero]⟩
  obtain ⟨π, y, hπ, hy⟩ := exists_uniformiser_root (L := D.L) q hp.pos
  have hτy : selTau D q y = (zetaL D : D.L) * y := hnorm.2 π y hπ hy
  have hinert : ∀ s ∈ inertiaAt D q, z s = 0 := by
    intro s hs
    have h := Local.inertia_image_cyclic q (primeAbove D.L q) hpq hP hl (zetaL D : D.L)
      (IsPrimitiveRoot.coe_units_iff.mpr (hζ D)) π y hy ⟨selTau D q, hnorm.1⟩ hτy
      (Multiplicative M) ρ hcont hpg ⟨s, hs⟩
    have hρτ : ρ ⟨selTau D q, hnorm.1⟩ = 1 := by
      show Multiplicative.ofAdd (z (selTau D q)) = 1
      rw [hτ]
      rfl
    rw [hρτ, Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] at h
    exact h
  have hzp : ∀ n : ℤ, z (selPhi D q ^ n) = 0 := by
    intro n
    induction n using Int.induction_on with
    | zero => rw [zpow_zero, h1]
    | succ i ih =>
      rw [zpow_add_one, hadd _ (Subgroup.zpow_mem _ hφd _) _ hφd, ih, hφ, add_zero]
    | pred i ih =>
      have e := hadd (selPhi D q ^ (-(i : ℤ) - 1)) (Subgroup.zpow_mem _ hφd _) _ hφd
      rw [← zpow_add_one, sub_add_cancel, ih, hφ, add_zero] at e
      exact e.symm
  have hcl : ∀ t ∈ B0198.RamifiedCharacters.procyclicSubgroup (selPhi D q), z t = 0 := by
    intro t ht
    have hsub : (Subgroup.zpowers (selPhi D q) : Set Gal(D.L/D.F)) ⊆ {g | z g = 0} := by
      rintro _ ⟨n, rfl⟩
      exact hzp n
    have htc : t ∈ closure (Subgroup.zpowers (selPhi D q) : Set Gal(D.L/D.F)) := by
      rw [← Subgroup.topologicalClosure_coe]
      exact ht
    exact closure_minimal hsub (hz.isClosed_fiber 0) htc
  intro g hg
  obtain ⟨s, hs, t, ht, rfl⟩ :=
    (B0198.RamifiedCharacters.decomposition_by_frobenius D.F D.L q _ hP hl _ hφF g).mp
      (MulAction.mem_stabilizer_iff.mp hg)
  have hsd : s ∈ decomposition D.L (.inl q) := inertia_le_decomposition q hs
  have htd : t ∈ decomposition D.L (.inl q) := by
    have e : t = s⁻¹ * (s * t) := by rw [inv_mul_cancel_left]
    rw [e]
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hsd) hg
  rw [hadd s hsd t htd, hinert s hs, hcl t ht, add_zero]

theorem split_mem_localAllowed (hT : Local.TameGeneratorP) (hζ : Main.ZetaSpec)
    (hTs : IsStableLatticeP D.p D.ρ D.Z T) (χ : PChar D.p D.F D.L) {q : PrimeIdeal D.F}
    (hqS : q ∉ D.S) (hpq : (D.p : NumberField.RingOfIntegers D.F) ∉ q.asIdeal)
    (hres : ∀ g ∈ decomposition D.L (.inl q), ∀ y ∈ Lat D T, InLamPow D T 2 (D.ρ g y - y))
    (θ : Gal(D.L/D.F) → Residue D T 1) (hθ : IsLocallyConstant θ)
    (hadd : ∀ g ∈ decomposition D.L (.inl q), ∀ h ∈ decomposition D.L (.inl q),
      θ (g * h) = θ g + θ h)
    (r : Residue D T 1)
    (hτ : θ (selTau D q) = (Multiplicative.toAdd (χ.1 (selTau D q))).val • r)
    (hφ : θ (selPhi D q) = (Multiplicative.toAdd (χ.1 (selPhi D q))).val • r) :
    (fun g : decomposition D.L (.inl q) => θ g.1) ∈ localAllowed D T 1 χ (.inl q) := by
  have : NeZero D.p := ⟨(Fact.out : D.p.Prime).ne_zero⟩
  have : Finite (Residue D T 1) := residue_finite hTs 1
  have hpM : ∀ x : Residue D T 1, D.p • x = 0 := fun x => by
    simpa using residue_pow_nsmul_eq_zero (D := D) (T := T) 1 x
  have hz := hom_eq_on_decomposition hpM hT hζ hpq
    (fun g => θ g - (Multiplicative.toAdd (χ.1 g)).val • r)
    (IsLocallyConstant.comp₂ hθ ((χ.2.comp Multiplicative.toAdd).comp fun a => a.val • r)
      fun a b => a - b)
    (fun g hg h hh => by
      rw [hadd g hg h hh, map_mul, toAdd_mul, val_add_nsmul (hpM r)]
      abel)
    (by rw [hτ, sub_self]) (by rw [hφ, sub_self])
  have e : (fun g : decomposition D.L (.inl q) => θ g.1) =
      fun g => (Multiplicative.toAdd (χ.1 g.1)).val • r :=
    funext fun g => sub_eq_zero.mp (hz g.1 g.2)
  rw [e]
  exact scalar_mem_localAllowed χ hqS hres r

theorem eq_scalar_of_mem_localAllowed {χ : PChar D.p D.F D.L} {q : PrimeIdeal D.F}
    (hqS : q ∉ D.S) (hτi : selTau D q ∈ inertiaAt D q)
    (hγ : Multiplicative.toAdd (χ.1 (selTau D q)) ≠ 0)
    (hres : ∀ g ∈ decomposition D.L (.inl q), ∀ y ∈ Lat D T, InLamPow D T 2 (D.ρ g y - y))
    {θ : Gal(D.L/D.F) → Residue D T 1}
    (hθ : (fun g : decomposition D.L (.inl q) => θ g.1) ∈ localAllowed D T 1 χ (.inl q)) :
    ∀ g ∈ decomposition D.L (.inl q), θ g = (Multiplicative.toAdd (χ.1 g)).val •
      ((Multiplicative.toAdd (χ.1 (selTau D q)))⁻¹.val • θ (selTau D q)) := by
  have : NeZero D.p := ⟨(Fact.out : D.p.Prime).ne_zero⟩
  have : Fact (1 < D.p) := ⟨(Fact.out : D.p.Prime).one_lt⟩
  have hpM : ∀ x : Residue D T 1, D.p • x = 0 := fun x => by
    simpa using residue_pow_nsmul_eq_zero (D := D) (T := T) 1 x
  set γ := Multiplicative.toAdd (χ.1 (selTau D q))
  set r := γ⁻¹.val • θ (selTau D q)
  refine eq_on_decomposition_of_coboundary
    (θ' := fun g => (Multiplicative.toAdd (χ.1 g)).val • r)
    le_rfl hqS
    (fun g hg y hy => InLamPow.mono (by norm_num) (hres g hg y hy)) hτi hγ
    (fun _ _ => rfl) hθ (scalar_mem_localAllowed χ hqS hres r) ?_
  show θ (selTau D q) = γ.val • r
  rw [← val_mul_nsmul (hpM _), mul_inv_cancel₀ hγ, ZMod.val_one, one_nsmul]

end B0199.Moment.Cube
