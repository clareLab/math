module

public import B0199.Moment.Local.LevelLaws
public import B0199.Moment.Local.KummerBoundary
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.Topology.MetricSpace.Ultra.Basic

public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic NumberField B0199.Moment
open Topology Filter

variable {D : Datum}

section Roots

variable (D)

@[expose] noncomputable def rootHom : Algebra.QpModZp D.p →+ Additive D.Lˣ :=
  AddMonoidHom.mk' (rootOfUnityValue D) (rootOfUnityValue_add D)

theorem rootHom_apply (a : Algebra.QpModZp D.p) : rootHom D a = rootOfUnityValue D a := rfl

theorem rootValue_congr {N : ℕ} {z z' : ℤ_[D.p]}
    (h : PadicInt.toZModPow N z = PadicInt.toZModPow N z') :
    rootValue D N z = rootValue D N z' := by
  unfold rootValue
  rw [h]

theorem rootValue_zero (N : ℕ) : rootValue D N 0 = 0 := by
  unfold rootValue
  rw [map_zero, ZMod.val_zero, pow_zero]
  rfl

theorem rootValue_neg (N : ℕ) (z : ℤ_[D.p]) : rootValue D N (-z) = -rootValue D N z := by
  rw [eq_neg_iff_add_eq_zero, ← rootValue_add, neg_add_cancel, rootValue_zero]

theorem rootValue_sub (N : ℕ) (z w : ℤ_[D.p]) :
    rootValue D N (z - w) = rootValue D N z - rootValue D N w := by
  rw [sub_eq_add_neg, rootValue_add, rootValue_neg, ← sub_eq_add_neg]

end Roots

section Twist

variable (d : LowDatum D) (χ : PChar D.p D.F D.L)

theorem beta_twist (g : Gal(D.L/D.F)) (j : ℕ) (x y : SpaceP D.p D.n) :
    D.β (formScale D d.lattice ((lamInvP D ^ j) (twistP D.p D.ρ D.Z χ.1 g x)))
        (twistP D.p D.ρ D.Z χ.1 g y) =
      (cyclotomicP D.p D.L g : ℚ_[D.p]) * D.β (formScale D d.lattice ((lamInvP D ^ j) x)) y := by
  have h := levelPairing_twist d χ g j x y
  have hT := B0199.Moment.lattice_stable d
  set a := (Multiplicative.toAdd (χ.1 g)).val
  have hA : Commute (formScale D d.lattice * lamInvP D ^ j) (D.Z ^ a * D.ρ g) := by
    refine Commute.mul_left ?_ ?_
    · exact ((formScale_commute_Z hT).pow_right a).mul_right (formScale_commute_rho hT g)
    · exact (((lamInvP_commute_Z D).pow_right a).mul_right (lamInvP_commute_rho D g)).pow_left j
  change D.β (formScale D d.lattice ((lamInvP D ^ j) ((D.Z ^ a * D.ρ g) x)))
    ((D.Z ^ a * D.ρ g) y) = _
  have key := congrArg (fun f : EndP D => f x) hA.eq
  simp only [mul_apply_eq_comp] at key ⊢
  rw [key, beta_Z_pow, D.cyc]

end Twist

section Integrality

variable (D)

theorem lat_toAddSubgroup_stable (T : Set (SpaceP D.p D.n)) (hT : IsStableLatticeP D.p D.ρ D.Z T) :
    Algebra.IsZStableLattice D.Z (Lat D T).toAddSubgroup := by
  obtain ⟨⟨M, hM⟩, -, -⟩ := id hT
  refine ⟨⟨M, ?_⟩, fun x hx => lat_Z D T x hx⟩
  ext x
  simp only [Submodule.mem_toAddSubgroup, AddSubgroup.mem_map, LinearMap.toAddMonoidHom_coe,
    LinearEquiv.coe_coe]
  constructor
  · intro hx
    have hxT : x ∈ T := B0199.Moment.lat_subset hT hx
    rw [hM] at hxT
    obtain ⟨y, hy, rfl⟩ := hxT
    exact ⟨y, fun i _ => hy i, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    apply B0199.Moment.mem_lat_of_mem D T
    rw [hM]
    exact ⟨y, fun i => hy i (Set.mem_univ i), rfl⟩

theorem scaledInv_lat (hOC : Algebra.OperatorCoefficients) (T : Set (SpaceP D.p D.n))
    (hT : IsStableLatticeP D.p D.ρ D.Z T) :
    ∀ x ∈ Lat D T, ((D.p : ℚ_[D.p]) • lamInvP D) x ∈ Lat D T := by
  have hp : D.p.Prime := Fact.out
  obtain ⟨-, -, ⟨u, huT, -, -, hu⟩, -, -⟩ :=
    hOC D.p D.n D.Z (Lat D T).toAddSubgroup D.cyclotomic (lat_toAddSubgroup_stable D T hT)
  intro x hx
  have hx' : x ∈ (Lat D T).toAddSubgroup.map u.toAddMonoidHom := by rw [huT]; exact hx
  obtain ⟨y, hy, rfl⟩ := hx'
  have e : ((D.p : ℚ_[D.p]) • lamInvP D) (u y) = (lam D ^ (D.p - 2)) y := by
    have h1 : (D.p : ℚ_[D.p]) • u = lam D ^ (D.p - 1) := hu.symm
    rw [LinearMap.smul_apply, ← map_smul, ← LinearMap.smul_apply, h1, ← mul_apply_eq_comp]
    congr 1
    rw [show D.p - 1 = (D.p - 2) + 1 by have := hp.two_le; omega, pow_succ', ← mul_assoc,
      lamInvP_mul, one_mul]
  change ((D.p : ℚ_[D.p]) • lamInvP D) (u y) ∈ Lat D T
  rw [e]
  exact lat_lam_pow D T _ y hy

end Integrality

section Cup

variable {X Z : DiscreteModule} (P : Pairing X) (r : Localization X Z)

theorem localCup_add_left (u u' w : Z.G → P.D) :
    P.localCup r (u + u') w = P.localCup r u w + P.localCup r u' w := by
  funext g k
  simp only [Pairing.localCup, Pi.add_apply, map_add, AddMonoidHom.add_apply]

theorem localCup_neg_left (u w : Z.G → P.D) : P.localCup r (-u) w = -P.localCup r u w := by
  funext g k
  simp only [Pairing.localCup, Pi.neg_apply, map_neg, AddMonoidHom.neg_apply]

theorem localCup_zero_left (w : Z.G → P.D) : P.localCup r 0 w = 0 := by
  funext g k
  simp only [Pairing.localCup, Pi.zero_apply, map_zero, AddMonoidHom.zero_apply]

theorem localCup_add_right (u w w' : Z.G → P.D) :
    P.localCup r u (w + w') = P.localCup r u w + P.localCup r u w' := by
  funext g k
  simp only [Pairing.localCup, Pi.add_apply, smul_add, map_add]

theorem localCup_neg_right (u w : Z.G → P.D) : P.localCup r u (-w) = -P.localCup r u w := by
  funext g k
  simp only [Pairing.localCup, Pi.neg_apply, smul_neg, map_neg]

theorem localCup_zero_right (u : Z.G → P.D) : P.localCup r u 0 = 0 := by
  funext g k
  simp only [Pairing.localCup, Pi.zero_apply, smul_zero, map_zero]

end Cup

section Conditions

variable (d : LowDatum D) (χ : PChar D.p D.F D.L) (m : ℕ) (h : PairingLawsP d χ m)

theorem reduction_locallyConstant {G : Type} [TopologicalSpace G] (k : ℕ)
    (U : G → SpaceP D.p D.n) (hU : Continuous U) (hL : ∀ g, U g ∈ Lat D d.lattice) :
    IsLocallyConstant
      (fun g => (Submodule.Quotient.mk ⟨U g, hL g⟩ : Residue D d.lattice k)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g0
  have ho := B0199.Moment.isOpen_latPow D d.lattice (B0199.Moment.lattice_stable d) k
  have hc : Continuous fun g => U g - U g0 := hU.sub continuous_const
  have h0 : (fun g => U g - U g0) g0 ∈ latPow D d.lattice k := by
    simp only [sub_self]
    exact zero_mem _
  filter_upwards [hc.continuousAt.preimage_mem_nhds (ho.mem_nhds h0)] with g hg
  rw [B0199.Moment.mk_eq_mk_iff]
  exact hg

theorem localCocycle_iff (v : B0198.Arithmetic.Place D.F)
    (u : decomposition D.L v → Residue D d.lattice (m + 1)) :
    (pairingLP d χ m h).localCocycle (localL D.F D.L v) u ↔ IsLocallyConstant u ∧
      ∀ g k : decomposition D.L v,
        u (g * k) = u g + twistedAct D d.lattice (m + 1) χ g (u k) :=
  Iff.rfl

theorem allowed_localCocycle (v : B0198.Arithmetic.Place D.F)
    (x : decomposition D.L v → Residue D d.lattice (m + 1))
    (hx : x ∈ localAllowed D d.lattice (m + 1) χ v) :
    IsLocallyConstant x ∧ ∀ g k : decomposition D.L v,
      x (g * k) = x g + twistedAct D d.lattice (m + 1) χ g (x k) := by
  obtain ⟨U, -, -, hU, hxU⟩ := hx
  have hxe : x = fun g => Submodule.Quotient.mk ⟨U.1 g, hU g⟩ := funext hxU
  subst hxe
  refine ⟨reduction_locallyConstant d (m + 1) U.1 U.2.1 hU, fun g k => ?_⟩
  have e1 : (⟨U.1 (g * k), hU (g * k)⟩ : Lat D d.lattice) = ⟨U.1 g, hU g⟩ +
      ⟨twistP D.p D.ρ D.Z χ.1 g (U.1 k), lat_twist D d.lattice χ.1 g _ (hU k)⟩ :=
    Subtype.ext (U.2.2 g k)
  exact (congrArg Submodule.Quotient.mk e1).trans (Submodule.Quotient.mk_add _)

theorem allowedGroup_localCocycle (v : B0198.Arithmetic.Place D.F)
    (u : decomposition D.L v → Residue D d.lattice (m + 1)) (hu : u ∈ allowedGroup d (m + 1) χ v) :
    (pairingLP d χ m h).localCocycle (localL D.F D.L v) u := by
  rw [localCocycle_iff]
  induction hu using AddSubgroup.closure_induction with
  | mem x hx => exact allowed_localCocycle d χ m v x hx
  | zero => exact ⟨IsLocallyConstant.zero, fun g k => by
      rw [Pi.zero_apply, Pi.zero_apply, Pi.zero_apply, map_zero, add_zero]⟩
  | add x y _ _ hx hy =>
    refine ⟨hx.1.add hy.1, fun g k => ?_⟩
    rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, hx.2, hy.2, map_add]
    abel
  | neg x _ hx =>
    refine ⟨hx.1.neg, fun g k => ?_⟩
    rw [Pi.neg_apply, Pi.neg_apply, Pi.neg_apply, hx.2, map_neg, neg_add]

end Conditions

end B0199.Moment.Local
