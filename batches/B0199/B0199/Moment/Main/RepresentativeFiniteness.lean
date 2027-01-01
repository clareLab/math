module

public import B0199.Moment.Main.ResidualFields
public import B0199.Moment.Main.RankCounts
public import B0199.Moment.Main.LevelSign
public import B0199.Moment.Main.Twists
public import B0199.Moment.Arith.Conditions
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

noncomputable section

namespace B0199.Moment

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField Topology Filter Polynomial

variable {D : Datum}

set_option linter.deprecated false in
theorem p_smul_mem_latPow_succ (T : Set (SpaceP D.p D.n)) (k : ℕ) {y : SpaceP D.p D.n}
    (hy : y ∈ latPow D T k) : D.p • y ∈ latPow D T (k + 1) := by
  obtain ⟨z, hz, rfl⟩ := hy
  obtain ⟨F, hF⟩ := p_eq_intOp_X_mul D
  refine ⟨intOp D F z, lat_intOp D T F z hz, ?_⟩
  change (lam D ^ (k + 1)) (intOp D F z) = D.p • (lam D ^ k) z
  have e1 : D.p • (lam D ^ k) z = intOp D (C (D.p : ℤ_[D.p])) ((lam D ^ k) z) := by
    rw [intOp_C, natCast_coe, LinearMap.smul_apply, Module.End.one_apply, Nat.cast_smul_eq_nsmul]
  have e2 : lam D ^ k = intOp D (X ^ k) := by rw [map_pow, intOp_X]
  have e3 : lam D ^ (k + 1) = intOp D (X ^ (k + 1)) := by rw [map_pow, intOp_X]
  rw [e1, hF, e2, e3, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul]
  congr 2
  ring

set_option linter.deprecated false in
theorem Z_pow_sub_mem (T : Set (SpaceP D.p D.n)) (a : ℕ) {w : SpaceP D.p D.n}
    (hw : w ∈ Lat D T) : (D.Z ^ a) w - w ∈ latPow D T 1 := by
  refine ⟨(∑ i ∈ Finset.range a, D.Z ^ i) w, ?_, ?_⟩
  · rw [LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun i _ => lat_Z_pow D T i w hw
  · change (lam D ^ 1) ((∑ i ∈ Finset.range a, D.Z ^ i) w) = (D.Z ^ a) w - w
    rw [pow_one, ← mul_apply_eq_comp, lam, mul_geom_sum, LinearMap.sub_apply,
      Module.End.one_apply]

theorem twist_sub_mem_of_residualKernel (T : Set (SpaceP D.p D.n)) (χ : PChar D.p D.F D.L)
    {g : Gal(D.L/D.F)} (hg : g ∈ residualKernel T) {z : SpaceP D.p D.n} (hz : z ∈ Lat D T) :
    twistP D.p D.ρ D.Z χ.1 g z - z ∈ latPow D T 1 := by
  have h1 : D.ρ g z - z ∈ latPow D T 1 := by
    have := hg.1 (toResidue T 1 ⟨z, hz⟩)
    rw [residueAct_toResidue, toResidue_eq_iff] at this
    exact this
  have h2 := Z_pow_sub_mem T (Multiplicative.toAdd (χ.1 g)).val (lat_rho D T g z hz)
  have e : twistP D.p D.ρ D.Z χ.1 g z - z =
      ((D.Z ^ (Multiplicative.toAdd (χ.1 g)).val) (D.ρ g z) - D.ρ g z) + (D.ρ g z - z) := by
    rw [twistP, mul_apply_eq_comp]
    abel
  rw [e]
  exact add_mem h2 h1

theorem residue_zero_subsingleton (T : Set (SpaceP D.p D.n)) : Subsingleton (Residue D T 0) := by
  constructor
  intro x y
  obtain ⟨u, rfl⟩ := exists_toResidue T 0 x
  obtain ⟨v, rfl⟩ := exists_toResidue T 0 y
  rw [toResidue_eq_iff]
  exact ⟨(u : SpaceP D.p D.n) - v, sub_mem u.2 v.2, by simp⟩

section Kernel

variable (T : Set (SpaceP D.p D.n)) (k : ℕ)

abbrev residueKernel : Submodule ℤ_[D.p] (Residue D T (k + 1)) :=
  LinearMap.ker (residueMap D T (Nat.le_succ k))

theorem mem_residueKernel_iff (y : Lat D T) :
    toResidue T (k + 1) y ∈ residueKernel T k ↔ (y : SpaceP D.p D.n) ∈ latPow D T k := by
  rw [LinearMap.mem_ker, residueMap_toResidue, toResidue_eq_zero_iff]

theorem residueKernel_p_smul (x : residueKernel T k) : D.p • x = 0 := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, rfl⟩ := exists_toResidue T (k + 1) x
  have hy := (mem_residueKernel_iff T k y).1 hx
  apply Subtype.ext
  show D.p • toResidue T (k + 1) y = 0
  have e : D.p • toResidue T (k + 1) y = toResidue T (k + 1) (D.p • y) :=
    (map_nsmul ((lamLat D T (k + 1)).mkQ) D.p y).symm
  rw [e, toResidue_eq_zero_iff, Submodule.coe_smul_of_tower]
  exact p_smul_mem_latPow_succ T k hy

theorem twistedAct_mem_residueKernel (χ : PChar D.p D.F D.L) (g : Gal(D.L/D.F))
    {x : Residue D T (k + 1)} (hx : x ∈ residueKernel T k) :
    twistedAct D T (k + 1) χ g x ∈ residueKernel T k := by
  rw [LinearMap.mem_ker] at hx ⊢
  rw [residueMap_twistedAct, hx, map_zero]

theorem twistedAct_residueKernel_fixed (χ : PChar D.p D.F D.L) {g : Gal(D.L/D.F)}
    (hg : g ∈ residualKernel T) {x : Residue D T (k + 1)} (hx : x ∈ residueKernel T k) :
    twistedAct D T (k + 1) χ g x = x := by
  obtain ⟨y, rfl⟩ := exists_toResidue T (k + 1) x
  obtain ⟨z, hz, e⟩ := (mem_residueKernel_iff T k y).1 hx
  rw [twistedAct_toResidue, toResidue_eq_iff]
  obtain ⟨w, hw, ew⟩ := twist_sub_mem_of_residualKernel T χ hg hz
  refine ⟨w, hw, ?_⟩
  change (lam D ^ (k + 1)) w = twistP D.p D.ρ D.Z χ.1 g y - y
  change (lam D ^ 1) w = twistP D.p D.ρ D.Z χ.1 g z - z at ew
  change (lam D ^ k) z = (y : SpaceP D.p D.n) at e
  rw [← e, ← lamPow_twist, ← map_sub, ← ew, ← mul_apply_eq_comp, ← pow_add]

end Kernel

set_option linter.deprecated false in
theorem representatives_succ_finite (hcount : Arith.CocycleCountP)
    (hfib : Arith.CharacterFibres) {T : Set (SpaceP D.p D.n)}
    (hT : IsStableLatticeP D.p D.ρ D.Z T) (χ : PChar D.p D.F D.L) (k : ℕ)
    (hk : (representatives D T k χ).Finite) : (representatives D T (k + 1) χ).Finite := by
  classical
  have hfinK : Finite (residueKernel T k) := by
    have := residue_finite hT (k + 1)
    infer_instance
  let : Module (ZMod D.p) (residueKernel T k) :=
    AddCommGroup.zmodModule (residueKernel_p_smul T k)
  let act : DistribMulAction Gal(D.L/D.F) (residueKernel T k) :=
    { smul := fun g x =>
        ⟨twistedAct D T (k + 1) χ g x, twistedAct_mem_residueKernel T k χ g x.2⟩
      one_smul := fun x => Subtype.ext (by
        obtain ⟨y, hy⟩ := exists_toResidue T (k + 1) x.1
        show twistedAct D T (k + 1) χ 1 x.1 = x.1
        rw [← hy, twistedAct_toResidue]
        exact congrArg (toResidue T (k + 1)) (Subtype.ext (twist_one D χ y)))
      mul_smul := fun g h x => Subtype.ext (by
        obtain ⟨y, hy⟩ := exists_toResidue T (k + 1) x.1
        show twistedAct D T (k + 1) χ (g * h) x.1 =
          twistedAct D T (k + 1) χ g (twistedAct D T (k + 1) χ h x.1)
        rw [← hy, twistedAct_toResidue, twistedAct_toResidue, twistedAct_toResidue]
        exact congrArg (toResidue T (k + 1)) (Subtype.ext (twist_mul D χ g h y)))
      smul_zero := fun g => Subtype.ext (map_zero (twistedAct D T (k + 1) χ g))
      smul_add := fun g x y => Subtype.ext (map_add (twistedAct D T (k + 1) χ g) x.1 y.1) }
  have hsupp : (supportSet D.p D.L D.S χ).Finite :=
    ((hfib D.p D.F D.L D.S D.above).choose_spec.choose_spec.2.2.1 χ).1
  obtain ⟨hfix, hfd, hgal⟩ := residualField_spec hT
  obtain ⟨C, hC⟩ := hcount D.p D.F D.L D.S (residualField D T) hfd hgal
    (fun x hx => roots_mem_residualField T hx) (fun q hq => inertia_le_residualField hT hq)
    (residueKernel T k) (fun g hg x => Subtype.ext (by
      rw [hfix] at hg
      exact twistedAct_residueKernel_fixed T k χ hg x.2))
  set t := hsupp.toFinset
  set Zs := {z : Gal(D.L/D.F) → residueKernel T k | IsLocallyConstant z ∧
    (∀ g h, z (g * h) = z g + g • z h) ∧
    ∀ q : PrimeIdeal D.F, q ∉ D.S → q ∉ t →
      ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), z g = 0}
  have hZfin : Zs.Finite := Set.finite_of_encard_le_coe (hC t)
  have hvan : ∀ θ ∈ representatives D T (k + 1) χ, ∀ q : PrimeIdeal D.F, q ∉ D.S → q ∉ t →
      ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), θ g = 0 := by
    intro θ hθ q hq hqt g hg
    have hun : ¬ ramifiedAt D.p D.L χ q := fun hr => hqt (hsupp.mem_toFinset.2 ⟨hq, hr⟩)
    have hmem := ((allowed_unramified T hT (k + 1) χ q hq hun _).1 (hθ.2.2 (.inl q))).2.2
    exact hmem ⟨g, Ideal.inertia_le_stabilizer _ hg⟩ hg
  have hcover : representatives D T (k + 1) χ ⊆ ⋃ b ∈ representatives D T k χ,
      {θ | θ ∈ representatives D T (k + 1) χ ∧
        (fun g => residueMap D T (Nat.le_succ k) (θ g)) = b} := fun θ hθ =>
    Set.mem_biUnion (representatives_reduce T k χ hθ) ⟨hθ, rfl⟩
  refine (hk.biUnion fun b _ => ?_).subset hcover
  rcases Set.eq_empty_or_nonempty {θ | θ ∈ representatives D T (k + 1) χ ∧
      (fun g => residueMap D T (Nat.le_succ k) (θ g)) = b} with he | ⟨θ₀, hθ₀, hb₀⟩
  · rw [he]
    exact Set.finite_empty
  have hker : ∀ θ ∈ {θ | θ ∈ representatives D T (k + 1) χ ∧
      (fun g => residueMap D T (Nat.le_succ k) (θ g)) = b}, ∀ g,
      θ g - θ₀ g ∈ residueKernel T k := by
    rintro θ ⟨-, hb⟩ g
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact (congrFun hb g).trans (congrFun hb₀ g).symm
  let Ψ : (Gal(D.L/D.F) → Residue D T (k + 1)) → Gal(D.L/D.F) → residueKernel T k :=
    fun θ g => if h : θ g - θ₀ g ∈ residueKernel T k then ⟨θ g - θ₀ g, h⟩ else 0
  have hΨ : ∀ θ ∈ {θ | θ ∈ representatives D T (k + 1) χ ∧
      (fun g => residueMap D T (Nat.le_succ k) (θ g)) = b}, ∀ g,
      ((Ψ θ g : residueKernel T k) : Residue D T (k + 1)) = θ g - θ₀ g := by
    intro θ hθ g
    have h := hker θ hθ g
    rw [show Ψ θ g = ⟨θ g - θ₀ g, h⟩ from dif_pos h]
  refine Set.Finite.of_finite_image (f := Ψ) (hZfin.subset ?_) ?_
  · rintro _ ⟨θ, hθ, rfl⟩
    refine ⟨?_, fun g h => Subtype.ext ?_, fun q hq hqt g hg => Subtype.ext ?_⟩
    · refine IsLocallyConstant.desc _ Subtype.val ?_ Subtype.val_injective
      have hl : IsLocallyConstant fun g => θ g - θ₀ g := hθ.1.1.comp₂ hθ₀.1 fun x y => x - y
      convert hl using 1
      funext g
      exact hΨ θ hθ g
    · show ((Ψ θ (g * h) : residueKernel T k) : Residue D T (k + 1)) =
        (Ψ θ g : Residue D T (k + 1)) + twistedAct D T (k + 1) χ g (Ψ θ h)
      rw [hΨ θ hθ, hΨ θ hθ, hΨ θ hθ, hθ.1.2.1, hθ₀.2.1, map_sub]
      abel
    · show ((Ψ θ g : residueKernel T k) : Residue D T (k + 1)) = 0
      rw [hΨ θ hθ, hvan θ hθ.1 q hq hqt g hg, hvan θ₀ hθ₀ q hq hqt g hg, sub_self]
  · intro θ hθ θ' hθ' e
    funext g
    have h1 := hΨ θ hθ g
    have h2 := hΨ θ' hθ' g
    rw [congrFun e g] at h1
    exact sub_left_injective (h1.symm.trans h2)

theorem representatives_finite (hcount : Arith.CocycleCountP) (hfib : Arith.CharacterFibres)
    {T : Set (SpaceP D.p D.n)} (hT : IsStableLatticeP D.p D.ρ D.Z T) (χ : PChar D.p D.F D.L) :
    ∀ k, (representatives D T k χ).Finite
  | 0 => by
    have := residue_zero_subsingleton (D := D) T
    exact Set.toFinite _
  | k + 1 => representatives_succ_finite hcount hfib hT χ k
      (representatives_finite hcount hfib hT χ k)

end B0199.Moment
