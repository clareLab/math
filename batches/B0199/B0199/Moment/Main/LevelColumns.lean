module

public import B0199.Moment.Main.Twists

@[expose] public section

noncomputable section

namespace B0199.Moment

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField Topology Filter

variable {D : Datum}

def toResidue (T : Set (SpaceP D.p D.n)) (k : ℕ) (y : Lat D T) : Residue D T k :=
  Submodule.Quotient.mk y

theorem toResidue_eq_iff (T : Set (SpaceP D.p D.n)) (k : ℕ) (y y' : Lat D T) :
    toResidue T k y = toResidue T k y' ↔ (y : SpaceP D.p D.n) - y' ∈ latPow D T k :=
  mk_eq_mk_iff D T k y y'

theorem toResidue_eq_zero_iff (T : Set (SpaceP D.p D.n)) (k : ℕ) (y : Lat D T) :
    toResidue T k y = 0 ↔ (y : SpaceP D.p D.n) ∈ latPow D T k :=
  mk_eq_zero_iff D T k y

theorem exists_toResidue (T : Set (SpaceP D.p D.n)) (k : ℕ) (x : Residue D T k) :
    ∃ y, toResidue T k y = x :=
  Submodule.Quotient.mk_surjective _ x

theorem toResidue_add (T : Set (SpaceP D.p D.n)) (k : ℕ) (y z : Lat D T) :
    toResidue T k (y + z) = toResidue T k y + toResidue T k z := rfl

theorem twistedAct_toResidue (T : Set (SpaceP D.p D.n)) (k : ℕ) (χ : PChar D.p D.F D.L)
    (g : Gal(D.L/D.F)) (y : Lat D T) :
    twistedAct D T k χ g (toResidue T k y) =
      toResidue T k ⟨twistP D.p D.ρ D.Z χ.1 g y, lat_twist D T χ.1 g y y.2⟩ := rfl

theorem residueMap_toResidue (T : Set (SpaceP D.p D.n)) {l k : ℕ} (h : l ≤ k) (y : Lat D T) :
    residueMap D T h (toResidue T k y) = toResidue T l y := rfl

theorem scaleResidue_toResidue (T : Set (SpaceP D.p D.n)) (a k : ℕ) (y : Lat D T) :
    scaleResidue D T a k (toResidue T k y) =
      toResidue T (k + a) ⟨(lam D ^ a) y, lat_lam_pow D T a y y.2⟩ :=
  congrArg (Submodule.Quotient.mk (p := lamLat D T (k + a)))
    (Subtype.ext (latLam_pow_coe D T a y))

theorem twist_latPow (T : Set (SpaceP D.p D.n)) (k : ℕ) (χ : PChar D.p D.F D.L)
    (g : Gal(D.L/D.F)) {y : SpaceP D.p D.n} (hy : y ∈ latPow D T k) :
    twistP D.p D.ρ D.Z χ.1 g y ∈ latPow D T k :=
  latPow_map D T (lat_twist D T χ.1 g) (twist_commute_lam D χ.1 g) k y hy

theorem lamPow_twist (χ : Gal(D.L/D.F) → Multiplicative (ZMod D.p)) (a : ℕ)
    (g : Gal(D.L/D.F)) (z : SpaceP D.p D.n) :
    (lam D ^ a) (twistP D.p D.ρ D.Z χ g z) = twistP D.p D.ρ D.Z χ g ((lam D ^ a) z) := by
  have h := ((twist_commute_lam D χ g).pow_right a).eq
  exact (congrArg (fun f : Module.End ℚ_[D.p] (SpaceP D.p D.n) => f z) h).symm

theorem lamPow_rho (a : ℕ) (g : Gal(D.L/D.F)) (z : SpaceP D.p D.n) :
    (lam D ^ a) (D.ρ g z) = D.ρ g ((lam D ^ a) z) := by
  have h := ((rho_commute_lam D g).pow_right a).eq
  exact (congrArg (fun f : Module.End ℚ_[D.p] (SpaceP D.p D.n) => f z) h).symm

theorem lamPow_Z (a : ℕ) (z : SpaceP D.p D.n) : (lam D ^ a) (D.Z z) = D.Z ((lam D ^ a) z) := by
  have h := ((lam_commute_Z D).pow_left a).eq
  exact congrArg (fun f : Module.End ℚ_[D.p] (SpaceP D.p D.n) => f z) h

def coboundaryCocycle (χ : PChar D.p D.F D.L) (v : Place D.F) (y : SpaceP D.p D.n) :
    cocyclesP D.p (localTwistP D.p D.L D.ρ D.Z v (χ.1.comp (decomposition D.L v).subtype)) :=
  ⟨fun g => twistP D.p D.ρ D.Z χ.1 g.1 y - y,
    ((continuous_twist_apply D χ y).comp continuous_subtype_val).sub continuous_const,
    fun g h => by
      change twistP D.p D.ρ D.Z χ.1 (g.1 * h.1) y - y =
        (twistP D.p D.ρ D.Z χ.1 g.1 y - y) +
          twistP D.p D.ρ D.Z χ.1 g.1 (twistP D.p D.ρ D.Z χ.1 h.1 y - y)
      rw [twist_mul, map_sub]
      abel⟩

theorem h1_mk_eq_zero_iff {v : Place D.F} {ψ : decomposition D.L v →* Multiplicative (ZMod D.p)}
    (u : cocyclesP D.p (localTwistP D.p D.L D.ρ D.Z v ψ)) :
    (Submodule.Quotient.mk u : H1P D.p _) = 0 ↔
      ∃ y, ∀ g, u.1 g = localTwistP D.p D.L D.ρ D.Z v ψ g y - y := by
  rw [Submodule.Quotient.mk_eq_zero]
  exact Iff.rfl

theorem mem_localAllowed_of_coboundary (T : Set (SpaceP D.p D.n)) (k : ℕ)
    (χ : PChar D.p D.F D.L) (v : Place D.F) (hv : ¬ IsOld D.S v)
    (x : decomposition D.L v → Residue D T k) (y : SpaceP D.p D.n)
    (hL : ∀ g : decomposition D.L v, twistP D.p D.ρ D.Z χ.1 g.1 y - y ∈ Lat D T)
    (hx : ∀ g, x g = toResidue T k ⟨_, hL g⟩) : x ∈ localAllowed D T k χ v :=
  ⟨coboundaryCocycle χ v y, fun h => absurd h hv,
    fun _ => (h1_mk_eq_zero_iff _).2 ⟨y, fun _ => rfl⟩, hL, hx⟩

theorem coboundary_of_mem_localAllowed {T : Set (SpaceP D.p D.n)} {k : ℕ}
    {χ : PChar D.p D.F D.L} {v : Place D.F} (hv : ¬ IsOld D.S v)
    {x : decomposition D.L v → Residue D T k} (hx : x ∈ localAllowed D T k χ v) :
    ∃ y : SpaceP D.p D.n, ∃ hL : ∀ g : decomposition D.L v,
      twistP D.p D.ρ D.Z χ.1 g.1 y - y ∈ Lat D T, ∀ g, x g = toResidue T k ⟨_, hL g⟩ := by
  obtain ⟨u, -, hnew, hu, hxu⟩ := hx
  obtain ⟨y, hy⟩ := (h1_mk_eq_zero_iff u).1 (hnew hv)
  have hy' : ∀ g : decomposition D.L v, u.1 g = twistP D.p D.ρ D.Z χ.1 g.1 y - y := hy
  refine ⟨y, fun g => by rw [← hy' g]; exact hu g, fun g => ?_⟩
  rw [hxu g]
  exact congrArg (Submodule.Quotient.mk (p := lamLat D T k)) (Subtype.ext (hy' g))

theorem allowed_reduction (T : Set (SpaceP D.p D.n)) (k : ℕ) (χ : PChar D.p D.F D.L)
    (v : Place D.F) :
    (∀ x ∈ localAllowed D T (k + 1) χ v,
      (fun g => residueMap D T (Nat.le_succ k) (x g)) ∈ localAllowed D T k χ v) ∧
    ∀ x ∈ localAllowed D T k χ v, ∃ y ∈ localAllowed D T (k + 1) χ v,
      ∀ g, residueMap D T (Nat.le_succ k) (y g) = x g := by
  constructor
  · rintro x ⟨u, hold, hnew, hu, hx⟩
    refine ⟨u, hold, hnew, hu, fun g => ?_⟩
    change residueMap D T (Nat.le_succ k) (x g) = _
    rw [hx g]
    rfl
  · rintro x ⟨u, hold, hnew, hu, hx⟩
    refine ⟨fun g => toResidue T (k + 1) ⟨u.1 g, hu g⟩, ⟨u, hold, hnew, hu, fun g => rfl⟩,
      fun g => ?_⟩
    rw [residueMap_toResidue, hx g]
    rfl

def lamPowCocycle (a : ℕ) {v : Place D.F} {ψ : decomposition D.L v →* Multiplicative (ZMod D.p)}
    (u : cocyclesP D.p (localTwistP D.p D.L D.ρ D.Z v ψ)) :
    cocyclesP D.p (localTwistP D.p D.L D.ρ D.Z v ψ) :=
  ⟨fun g => (lam D ^ a) (u.1 g), (LinearMap.continuous_of_finiteDimensional _).comp u.2.1,
    fun g h => by
      change (lam D ^ a) (u.1 (g * h)) = (lam D ^ a) (u.1 g) +
        twistP D.p (fun d : decomposition D.L v => D.ρ d) D.Z ψ g ((lam D ^ a) (u.1 h))
      rw [u.2.2 g h, map_add]
      congr 1
      change (lam D ^ a) ((D.Z ^ _ * D.ρ g.1) (u.1 h)) = (D.Z ^ _ * D.ρ g.1) _
      rw [mul_apply_eq_comp, mul_apply_eq_comp, lamPow_Z_pow, lamPow_rho]⟩
where
  lamPow_Z_pow (a i : ℕ) (z : SpaceP D.p D.n) :
      (lam D ^ a) ((D.Z ^ i) z) = (D.Z ^ i) ((lam D ^ a) z) := by
    have h := ((lam_commute_Z D).pow_pow a i).eq
    exact congrArg (fun f : Module.End ℚ_[D.p] (SpaceP D.p D.n) => f z) h

theorem lamEquiv_symm_rho (a : ℕ) (g : Gal(D.L/D.F)) (x : SpaceP D.p D.n) :
    (lamEquiv D a).symm (D.ρ g x) = D.ρ g ((lamEquiv D a).symm x) := by
  apply (lamEquiv D a).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, lamEquiv_apply, lamPow_rho, ← lamEquiv_apply,
    ContinuousLinearEquiv.apply_symm_apply]

theorem lamEquiv_symm_Z (a : ℕ) (x : SpaceP D.p D.n) :
    (lamEquiv D a).symm (D.Z x) = D.Z ((lamEquiv D a).symm x) := by
  apply (lamEquiv D a).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, lamEquiv_apply, lamPow_Z, ← lamEquiv_apply,
    ContinuousLinearEquiv.apply_symm_apply]

theorem allowed_scale (T : Set (SpaceP D.p D.n)) (k : ℕ) (χ : PChar D.p D.F D.L)
    (v : Place D.F) (a : ℕ) (x : decomposition D.L v → Residue D T k) :
    x ∈ localAllowed D T k χ v ↔
      (fun g => scaleResidue D T a k (x g)) ∈ localAllowed D T (k + a) χ v := by
  constructor
  · rintro ⟨u, hold, hnew, hu, hx⟩
    refine ⟨lamPowCocycle a u, fun h => ?_, fun h => ?_,
      fun g => lat_lam_pow D T a _ (hu g), fun g => ?_⟩
    · exact D.stable (lamEquiv D a).toLinearEquiv
        (fun g x => by simp only [ContinuousLinearEquiv.coe_toLinearEquiv, lamEquiv_apply,
          lamPow_rho])
        (fun x => by simp only [ContinuousLinearEquiv.coe_toLinearEquiv, lamEquiv_apply,
          lamPow_Z])
        v _ u (lamPowCocycle a u) (fun d => (lamEquiv_apply D a _).symm) (hold h)
    · obtain ⟨y, hy⟩ := (h1_mk_eq_zero_iff u).1 (hnew h)
      refine (h1_mk_eq_zero_iff _).2 ⟨(lam D ^ a) y, fun g => ?_⟩
      change (lam D ^ a) (u.1 g) = twistP D.p D.ρ D.Z χ.1 g.1 ((lam D ^ a) y) - (lam D ^ a) y
      rw [hy g, map_sub]
      exact congrArg (· - (lam D ^ a) y) (lamPow_twist χ.1 a g.1 y)
    · change scaleResidue D T a k (x g) = _
      rw [hx g]
      exact scaleResidue_toResidue T a k _
  · rintro ⟨u, hold, hnew, hu, hx⟩
    have key : ∀ g, ∃ z : Lat D T, x g = toResidue T k z ∧
        u.1 g = (lam D ^ a) (z : SpaceP D.p D.n) := by
      intro g
      obtain ⟨y, hy⟩ := exists_toResidue T k (x g)
      have e := hx g
      change scaleResidue D T a k (x g) = _ at e
      rw [← hy, scaleResidue_toResidue] at e
      have e' := (toResidue_eq_iff T (k + a) _ _).1 e
      obtain ⟨t, ht, et⟩ := e'
      refine ⟨y - ⟨(lam D ^ k) t, lat_lam_pow D T k t ht⟩, ?_, ?_⟩
      · rw [← hy, toResidue_eq_iff]
        refine ⟨t, ht, ?_⟩
        change (lam D ^ k) t = (y : SpaceP D.p D.n) - ((y : SpaceP D.p D.n) - (lam D ^ k) t)
        rw [sub_sub_cancel]
      · change u.1 g = (lam D ^ a) ((y : SpaceP D.p D.n) - (lam D ^ k) t)
        have et' : (lam D ^ (k + a)) t = (lam D ^ a) (y : SpaceP D.p D.n) - u.1 g := et
        rw [map_sub, ← mul_apply_eq_comp, ← pow_add, add_comm a k, et']
        abel
    choose z hz using key
    have zcont : Continuous fun g => (z g : SpaceP D.p D.n) := by
      have h : (fun g => (z g : SpaceP D.p D.n)) = fun g => (lamEquiv D a).symm (u.1 g) := by
        funext g
        apply (lamEquiv D a).injective
        rw [ContinuousLinearEquiv.apply_symm_apply, lamEquiv_apply, (hz g).2]
      rw [h]
      exact (lamEquiv D a).symm.continuous.comp u.2.1
    let u' : cocyclesP D.p
        (localTwistP D.p D.L D.ρ D.Z v (χ.1.comp (decomposition D.L v).subtype)) :=
      ⟨fun g => (z g : SpaceP D.p D.n), zcont, fun g h => by
        apply lam_pow_injective D a
        change (lam D ^ a) (z (g * h) : SpaceP D.p D.n) = (lam D ^ a) ((z g : SpaceP D.p D.n) +
          twistP D.p D.ρ D.Z χ.1 g.1 (z h))
        rw [← (hz _).2, map_add, ← (hz _).2, lamPow_twist, ← (hz _).2]
        exact u.2.2 g h⟩
    refine ⟨u', fun h => ?_, fun h => ?_, fun g => (z g).2, fun g => (hz g).1.trans rfl⟩
    · exact D.stable (lamEquiv D a).symm.toLinearEquiv
        (fun g x => lamEquiv_symm_rho a g x) (fun x => lamEquiv_symm_Z a x)
        v _ u u' (fun g => by
          change (z g : SpaceP D.p D.n) = (lamEquiv D a).symm (u.1 g)
          apply (lamEquiv D a).injective
          rw [ContinuousLinearEquiv.apply_symm_apply, lamEquiv_apply, (hz g).2]) (hold h)
    · obtain ⟨y, hy⟩ := (h1_mk_eq_zero_iff u).1 (hnew h)
      refine (h1_mk_eq_zero_iff _).2 ⟨(lamEquiv D a).symm y, fun g => ?_⟩
      apply lam_pow_injective D a
      change (lam D ^ a) (z g : SpaceP D.p D.n) =
        (lam D ^ a) (twistP D.p D.ρ D.Z χ.1 g.1 ((lamEquiv D a).symm y) - (lamEquiv D a).symm y)
      rw [← (hz g).2, map_sub, lamPow_twist, ← lamEquiv_apply,
        ContinuousLinearEquiv.apply_symm_apply]
      exact hy g

theorem twist_inertia (χ : PChar D.p D.F D.L) (q : PrimeIdeal D.F) (hq : q ∉ D.S)
    (hun : ¬ ramifiedAt D.p D.L χ q) :
    ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), ∀ y,
      twistP D.p D.ρ D.Z χ.1 g y = y := by
  intro g hg y
  have over := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) q
  have hχ : χ.1 g = 1 := by
    by_contra h
    exact hun ⟨g, hg, h⟩
  rw [twistP, mul_apply_eq_comp, hχ, D.unram q hq _ over.1 over.2 g hg]
  simp

theorem twist_frobenius_fixed (χ : PChar D.p D.F D.L) (q : PrimeIdeal D.F) (hq : q ∉ D.S)
    (φ : Gal(D.L/D.F)) (hφ : IsFrobenius D.L q (primeAbove D.L q) φ) (y : SpaceP D.p D.n)
    (hy : twistP D.p D.ρ D.Z χ.1 φ y = y) : y = 0 := by
  have over := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) q
  set a := (Multiplicative.toAdd (χ.1 φ)).val
  have ha : a < D.p := ZMod.val_lt _
  apply D.noRoot q hq _ over.1 over.2 φ hφ (D.p - a) y
  have e := congrArg (D.Z ^ (D.p - a)) hy
  rw [twistP, mul_apply_eq_comp, ← mul_apply_eq_comp (D.Z ^ (D.p - a)), ← pow_add,
    Nat.sub_add_cancel ha.le, Z_pow_p, one_apply_eq_self] at e
  exact e

theorem allowed_unramified (T : Set (SpaceP D.p D.n)) (hT : IsStableLatticeP D.p D.ρ D.Z T)
    (k : ℕ) (χ : PChar D.p D.F D.L) (q : PrimeIdeal D.F) (hq : q ∉ D.S)
    (hun : ¬ ramifiedAt D.p D.L χ q) (x : decomposition D.L (.inl q) → Residue D T k) :
    x ∈ localAllowed D T k χ (.inl q) ↔ IsLocallyConstant x ∧
      (∀ g h, x (g * h) = x g + twistedAct D T k χ g.1 (x h)) ∧
      ∀ g : decomposition D.L (.inl q), g.1 ∈ (primeAbove D.L q).inertia Gal(D.L/D.F) →
        x g = 0 := by
  have hv : ¬ IsOld D.S (.inl q) := fun h => hq h
  constructor
  · intro hx
    obtain ⟨y, hL, hxy⟩ := coboundary_of_mem_localAllowed hv hx
    refine ⟨?_, fun g h => ?_, fun g hg => ?_⟩
    · rw [IsLocallyConstant.iff_eventually_eq]
      intro g
      have hc : Continuous fun g : decomposition D.L (.inl q) =>
          twistP D.p D.ρ D.Z χ.1 g.1 y - y :=
        ((continuous_twist_apply D χ y).comp continuous_subtype_val).sub continuous_const
      have lim : Tendsto (fun h : decomposition D.L (.inl q) =>
          (twistP D.p D.ρ D.Z χ.1 h.1 y - y) - (twistP D.p D.ρ D.Z χ.1 g.1 y - y))
          (𝓝 g) (𝓝 0) := by
        simpa using (hc.tendsto g).sub_const (twistP D.p D.ρ D.Z χ.1 g.1 y - y)
      filter_upwards [lim.eventually_mem ((isOpen_latPow D T hT k).mem_nhds
        (latPow D T k).zero_mem)] with h hh
      rw [hxy h, hxy g, toResidue_eq_iff]
      exact hh
    · rw [hxy, hxy, hxy, twistedAct_toResidue, ← toResidue_add]
      congr 1
      apply Subtype.ext
      change twistP D.p D.ρ D.Z χ.1 (g.1 * h.1) y - y = (twistP D.p D.ρ D.Z χ.1 g.1 y - y) +
          twistP D.p D.ρ D.Z χ.1 g.1 (twistP D.p D.ρ D.Z χ.1 h.1 y - y)
      rw [twist_mul, map_sub]
      abel
    · rw [hxy g, toResidue_eq_zero_iff]
      change twistP D.p D.ρ D.Z χ.1 g.1 y - y ∈ latPow D T k
      rw [twist_inertia χ q hq hun g.1 hg y, sub_self]
      exact zero_mem _
  · rintro ⟨hloc, hcross, hin⟩
    choose w hw using fun g => exists_toResidue T k (x g)
    have over := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) q
    have hφ := (selPhi_spec D q).1
    have crossed : ∀ g h : decomposition D.L (.inl q),
        (w (g * h) : SpaceP D.p D.n) - w g - twistP D.p D.ρ D.Z χ.1 g.1 (w h) ∈
          (latPow D T k).toAddSubgroup := by
      intro g h
      have e := hcross g h
      rw [← hw, ← hw, ← hw, twistedAct_toResidue, ← toResidue_add, toResidue_eq_iff] at e
      have e2 : (w (g * h) : SpaceP D.p D.n) - (w g + twistP D.p D.ρ D.Z χ.1 g.1 (w h)) ∈
        latPow D T k := e
      rw [sub_sub]
      exact e2
    have loc : ∀ g : decomposition D.L (.inl q), ∀ᶠ h in 𝓝 g,
        (w h : SpaceP D.p D.n) - w g ∈ (latPow D T k).toAddSubgroup := by
      intro g
      filter_upwards [(IsLocallyConstant.iff_eventually_eq x).mp hloc g] with h hh
      rw [← hw, ← hw, toResidue_eq_iff] at hh
      exact hh
    have inert : ∀ g : decomposition D.L (.inl q),
        g.1 ∈ (primeAbove D.L q).inertia Gal(D.L/D.F) →
          (w g : SpaceP D.p D.n) ∈ (latPow D T k).toAddSubgroup :=
      fun g hg => (toResidue_eq_zero_iff T k (w g)).1 (by rw [hw]; exact hin g hg)
    obtain ⟨y, hyT, hyN⟩ := B0198.RamifiedCharacters.unramified_lifting D.F D.L q
      (primeAbove D.L q) over.1 over.2 (selPhi D q) hφ
      (twistP D.p D.ρ D.Z χ.1) (twist_one D χ) (twist_mul D χ)
      (continuous_twist_apply D χ) (twist_inertia χ q hq hun)
      (twist_frobenius_fixed χ q hq _ hφ)
      (Lat D T).toAddSubgroup (latPow D T k).toAddSubgroup
      (fun z hz => latPow_le_lat D T k hz) (isOpen_latPow D T hT k)
      (fun g z hz => lat_twist D T χ.1 g.1 z hz) (fun g z hz => twist_latPow T k χ g.1 hz)
      (fun g => (w g : SpaceP D.p D.n)) (fun g => (w g).2) crossed loc inert
    refine mem_localAllowed_of_coboundary T k χ (.inl q) hv x y hyT fun g => ?_
    rw [← hw g, toResidue_eq_iff]
    exact hyN g

theorem allowed_frobenius (T : Set (SpaceP D.p D.n)) (hT : IsStableLatticeP D.p D.ρ D.Z T)
    (k : ℕ) (χ : PChar D.p D.F D.L) (q : PrimeIdeal D.F) (hq : q ∉ D.S)
    (hun : ¬ ramifiedAt D.p D.L χ q)
    (hτ : selTau D q ∈ (primeAbove D.L q).inertia Gal(D.L/D.F))
    (x : decomposition D.L (.inl q) → Residue D T k) (hx : x ∈ localAllowed D T k χ (.inl q))
    (y : decomposition D.L (.inl q) → Residue D T k) (hy : y ∈ localAllowed D T k χ (.inl q))
    (φ : Gal(D.L/D.F)) (hφ : φ ∈ frobLifts D q) (hφD : φ ∈ decomposition D.L (.inl q))
    (hxy : x ⟨φ, hφD⟩ = y ⟨φ, hφD⟩) : x = y := by
  have hv : ¬ IsOld D.S (.inl q) := fun h => hq h
  have over := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) q
  have hfrob := selPhi_spec D q
  obtain ⟨y₁, hL₁, hx₁⟩ := coboundary_of_mem_localAllowed hv hx
  obtain ⟨y₂, hL₂, hy₂⟩ := coboundary_of_mem_localAllowed hv hy
  obtain ⟨z, hz⟩ : ∃ z, z = y₁ - y₂ := ⟨_, rfl⟩
  set σ := twistP D.p D.ρ D.Z χ.1
  have hδ : ∀ g : decomposition D.L (.inl q), x g = y g ↔ σ g.1 z - z ∈ latPow D T k := by
    intro g
    rw [hx₁, hy₂, toResidue_eq_iff]
    have e : (σ g.1 y₁ - y₁) - (σ g.1 y₂ - y₂) = σ g.1 z - z := by
      rw [hz, map_sub]
      abel
    exact Iff.of_eq (congrArg (· ∈ latPow D T k) e)
  let H : Subgroup (decomposition D.L (.inl q)) :=
    { carrier := {g | σ g.1 z - z ∈ latPow D T k}
      one_mem' := by
        change σ 1 z - z ∈ latPow D T k
        rw [show σ 1 z = z from twist_one D χ z, sub_self]
        exact zero_mem _
      mul_mem' := by
        intro g h hg hh
        change σ (g.1 * h.1) z - z ∈ latPow D T k
        have e : σ (g.1 * h.1) z - z = (σ g.1 z - z) + σ g.1 (σ h.1 z - z) := by
          rw [show σ (g.1 * h.1) z = σ g.1 (σ h.1 z) from twist_mul D χ g.1 h.1 z,
            map_sub (σ g.1)]
          abel
        rw [e]
        exact add_mem hg (twist_latPow T k χ g.1 hh)
      inv_mem' := by
        intro g hg
        change σ g.1⁻¹ z - z ∈ latPow D T k
        have e : σ g.1⁻¹ z - z = -σ g.1⁻¹ (σ g.1 z - z) := by
          rw [map_sub (σ g.1⁻¹), show σ g.1⁻¹ (σ g.1 z) = z by
            rw [← twist_mul D χ, inv_mul_cancel, twist_one D χ]]
          abel
        rw [e]
        exact neg_mem (twist_latPow T k χ _ hg) }
  have hcont : Continuous fun g : decomposition D.L (.inl q) => σ g.1 z - z :=
    ((continuous_twist_apply D χ z).comp continuous_subtype_val).sub continuous_const
  have hHo : IsOpen (H : Set (decomposition D.L (.inl q))) :=
    (isOpen_latPow D T hT k).preimage hcont
  have hH : IsClosed (H : Set (decomposition D.L (.inl q))) := Subgroup.isClosed_of_isOpen _ hHo
  have hI : ∀ g : decomposition D.L (.inl q), g.1 ∈ (primeAbove D.L q).inertia Gal(D.L/D.F) →
      g ∈ H := by
    intro g hg
    change σ g.1 z - z ∈ latPow D T k
    rw [twist_inertia χ q hq hun g.1 hg z, sub_self]
    exact zero_mem _
  have hsel : (⟨selPhi D q, hfrob.2⟩ : decomposition D.L (.inl q)) ∈ H := by
    obtain ⟨a, rfl⟩ := hφ
    have hτD : selTau D q ∈ decomposition D.L (.inl q) := Ideal.inertia_le_stabilizer _ hτ
    have hpow : (⟨selTau D q ^ a, pow_mem hτD a⟩ : decomposition D.L (.inl q)) ∈ H :=
      hI _ (pow_mem hτ a)
    have hprod : (⟨selPhi D q * selTau D q ^ a, hφD⟩ : decomposition D.L (.inl q)) ∈ H :=
      (hδ _).1 hxy
    have e : (⟨selPhi D q, hfrob.2⟩ : decomposition D.L (.inl q)) =
        ⟨selPhi D q * selTau D q ^ a, hφD⟩ * (⟨selTau D q ^ a, pow_mem hτD a⟩)⁻¹ :=
      Subtype.ext (by simp)
    rw [e]
    exact mul_mem hprod (inv_mem hpow)
  funext g
  exact (hδ g).2 (B0198.RamifiedCharacters.decomposition_mem_of_closed q (primeAbove D.L q)
    over.1 over.2 (selPhi D q) hfrob.1 H hH hsel hI g)

theorem allowed_ramified (T : Set (SpaceP D.p D.n)) (k : ℕ) (χ : PChar D.p D.F D.L)
    (q : PrimeIdeal D.F) (hq : q ∉ D.S) (hram : ramifiedAt D.p D.L χ q)
    (x : decomposition D.L (.inl q) → Residue D T k) :
    x ∈ localAllowed D T k χ (.inl q) ↔
      ∃ w : SpaceP D.p D.n, lam D w ∈ Lat D T ∧
        ∃ hw : ∀ g : decomposition D.L (.inl q), twistP D.p D.ρ D.Z χ.1 g w - w ∈ Lat D T,
          ∀ g, x g = Submodule.Quotient.mk (p := lamLat D T k) ⟨_, hw g⟩ := by
  have hv : ¬ IsOld D.S (.inl q) := fun h => hq h
  constructor
  · intro hx
    obtain ⟨y, hL, hxy⟩ := coboundary_of_mem_localAllowed hv hx
    refine ⟨y, ?_, hL, hxy⟩
    obtain ⟨τ, hτ, hχτ⟩ := hram
    have over := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) q
    have hτL := hL ⟨τ, Ideal.inertia_le_stabilizer _ hτ⟩
    set c := Multiplicative.toAdd (χ.1 τ)
    have hc : c ≠ 0 := fun h => hχτ (by simpa [c] using congrArg Multiplicative.ofAdd h)
    have hval : (c.val * c⁻¹.val) % D.p = 1 := by
      rw [← ZMod.val_mul, mul_inv_cancel₀ hc, ZMod.val_one]
    have hZ : (D.Z ^ c.val) ^ c⁻¹.val = D.Z := by
      rw [← pow_mul, ← Z_pow_mod, hval, pow_one]
    have hτσ : twistP D.p D.ρ D.Z χ.1 τ y - y = (D.Z ^ c.val - 1) y := by
      rw [twistP, mul_apply_eq_comp, D.unram q hq _ over.1 over.2 τ hτ]
      simp [c]
    have hgeom := geom_sum_mul (D.Z ^ c.val) c⁻¹.val
    rw [hZ] at hgeom
    have e : lam D y = (∑ i ∈ Finset.range c⁻¹.val, (D.Z ^ c.val) ^ i)
        ((D.Z ^ c.val - 1) y) := by
      rw [← mul_apply_eq_comp, hgeom]
      rfl
    rw [e, ← hτσ]
    rw [LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun i _ => by
      rw [← pow_mul]
      exact lat_Z_pow D T _ _ hτL
  · rintro ⟨w, -, hw, hx⟩
    exact mem_localAllowed_of_coboundary T k χ (.inl q) hv x w hw hx

theorem levelColumnsP_of_tame
    (hτ : ∀ (D : Datum) (q : PrimeIdeal D.F), q ∉ D.S →
      selTau D q ∈ (primeAbove D.L q).inertia Gal(D.L/D.F)) :
    Main.LevelColumnsP := by
  intro D d k _ χ
  have hT := lattice_stable d
  exact ⟨fun q hq hun x => allowed_unramified d.lattice hT k χ q hq hun x,
    fun v => allowed_reduction d.lattice k χ v,
    fun v a x => allowed_scale d.lattice k χ v a x,
    fun q hq hun x hx y hy φ hφ hφD hxy =>
      allowed_frobenius d.lattice hT k χ q hq hun (hτ D q hq) x hx y hy φ hφ hφD hxy,
    fun q hq hram x => allowed_ramified d.lattice k χ q hq hram x⟩

end B0199.Moment
