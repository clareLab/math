module

public import B0199.Moment.Local.TameReciprocity
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic NumberField B0199.Moment
open Topology Filter
open scoped Pointwise

section Logarithm

variable {p : ℕ}

theorem d₂_log_eq_zero (X : DiscreteModule) (f : X.A ≃+ ZMod p) (χ : X.G → ZMod p)
    (hf : ∀ g a, f (g • a) = χ g * f a) (e : X.G → X.G → ZMod p)
    (he : ∀ g h k, χ g * e h k - e (g * h) k + e g (h * k) - e g h = 0) :
    X.d₂ (fun g h => f.symm (e g h)) = 0 := by
  funext g h k
  apply f.injective
  simp only [DiscreteModule.d₂, map_sub, map_add, hf, AddEquiv.apply_symm_apply, Pi.zero_apply,
    map_zero]
  exact he g h k

theorem d₁_log_eq (X : DiscreteModule) (H : Subgroup X.G) (f : X.A ≃+ ZMod p)
    (χ : X.G → ZMod p) (hf : ∀ g a, f (g • a) = χ g * f a) (b : H → ZMod p) :
    (X.restrict H).d₁ (fun g => f.symm (b g)) =
      fun g h => f.symm (b g + χ g.1 * b h - b (g * h)) := by
  funext g h
  apply f.injective
  have hg : f (g.1 • f.symm (b h)) = χ g.1 * b h := by
    rw [hf, AddEquiv.apply_symm_apply]
  change f (f.symm (b g) + g.1 • f.symm (b h) - f.symm (b (g * h))) = _
  rw [map_sub, map_add, hg, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply,
    AddEquiv.apply_symm_apply]
  rfl

end Logarithm

theorem zeta_apply (D : Datum) (g : Gal(D.L/D.F)) :
    g (zetaL D : D.L) = (zetaL D : D.L) ^ (cyclotomicModP D g).val := by
  have hp : D.p.Prime := Fact.out
  have : Fact (1 < D.p) := ⟨hp.one_lt⟩
  have : CharZero D.L := charZero_of_injective_algebraMap (algebraMap D.F D.L).injective
  have : NeZero (D.p : D.L) := ⟨Nat.cast_ne_zero.mpr hp.ne_zero⟩
  have : IsAlgClosed D.L := IsAlgClosure.isAlgClosed D.F
  have hζ : IsPrimitiveRoot (zetaL D : D.L) D.p :=
    IsPrimitiveRoot.coe_units_iff.mpr (zetaL_spec D)
  have hs := cyclotomicCharacter.spec (L := D.L) D.p (n := 1) g.toRingEquiv (zetaL D : D.L)
    (by rw [pow_one]; exact hζ.pow_eq_one)
  set c := (cyclotomicCharacter D.L D.p g.toRingEquiv).val.toZModPow 1 with hc
  change g (zetaL D : D.L) = _ at hs
  rw [hs]
  set x : ℤ_[D.p] := (cyclotomicCharacter D.L D.p g.toRingEquiv : ℤ_[D.p]) with hx
  have h1 : x - (c.val : ℤ_[D.p]) ∈
      RingHom.ker (PadicInt.toZModPow 1 : ℤ_[D.p] →+* ZMod (D.p ^ 1)) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val]
    exact sub_self _
  rw [PadicInt.ker_toZModPow, pow_one, ← PadicInt.maximalIdeal_eq_span_p,
    ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_natCast, sub_eq_zero] at h1
  have hlt : c.val < D.p := by
    have := ZMod.val_lt c
    simpa using this
  have hv : (cyclotomicModP D g).val = c.val := by
    change (PadicInt.toZMod x).val = c.val
    rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  rw [hv]

theorem rootLog_smul (D : Datum) (g : Gal(D.L/D.F)) (a : Additive (rootsOfUnity D.p D.L)) :
    rootLog (zetaL_spec D) (g • a) = cyclotomicModP D g * rootLog (zetaL_spec D) a := by
  have hp : D.p.Prime := Fact.out
  have : NeZero D.p := ⟨hp.ne_zero⟩
  have hζ : IsPrimitiveRoot (zetaL D : D.L) D.p :=
    IsPrimitiveRoot.coe_units_iff.mpr (zetaL_spec D)
  rw [rootLog_eq_iff]
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  change g ((Additive.toMul a : rootsOfUnity D.p D.L) : D.Lˣ) = _
  rw [← rootLog_spec (zetaL_spec D) a, Units.val_pow_eq_pow_val, map_pow, zeta_apply, ← pow_mul,
    ← pow_mod_prime_root hζ, ← pow_mod_prime_root hζ ((cyclotomicModP D g *
      rootLog (zetaL_spec D) a).val), ZMod.val_mul, Nat.mod_mod]

theorem frobLifts_spec (D : Datum) (q : PrimeIdeal D.F) (hq : (D.p : 𝓞 D.F) ∉ q.asIdeal)
    {φ : Gal(D.L/D.F)} (hφ : φ ∈ frobLifts D q) :
    φ ∈ decomposition D.L (.inl q) ∧ IsFrobenius D.L q (primeAbove D.L q) φ := by
  obtain ⟨a, rfl⟩ := hφ
  have hτ := selTau_spec D q hq
  have hsφ := selPhi_spec D q
  have hτa : selTau D q ^ a ∈ (primeAbove D.L q).inertia Gal(D.L/D.F) := pow_mem hτ.1 a
  refine ⟨mul_mem hsφ.2 (Ideal.inertia_le_stabilizer _ hτa), fun x => ?_⟩
  have e : (selPhi D q * selTau D q ^ a) • x - x ^ Nat.card (𝓞 D.F ⧸ q.asIdeal) =
      selPhi D q • ((selTau D q ^ a) • x - x) +
        (selPhi D q • x - x ^ Nat.card (𝓞 D.F ⧸ q.asIdeal)) := by
    rw [mul_smul, smul_sub]
    abel
  rw [e]
  refine Ideal.add_mem _ ?_ (hsφ.1 x)
  have hm := Ideal.smul_mem_pointwise_smul (selPhi D q) _ _ ((Ideal.mem_inertia.mp hτa) x)
  rwa [MulAction.mem_stabilizer_iff.mp hsφ.2] at hm

theorem cupReciprocityConditional : CupReciprocityConditional := by
  intro hR D U _ _ _ _ stab u w hu hw cu cw Zs hZs e hloc φ hφ
  classical
  have hp : D.p.Prime := Fact.out
  have : NeZero D.p := ⟨hp.ne_zero⟩
  set lg := rootLog (zetaL_spec D)
  have hlgs : ∀ (g : (muModule D.p D.F D.L).G) (a : (muModule D.p D.F D.L).A),
      lg (g • a) = cyclotomicModP D g * lg a := fun g a => rootLog_smul D g a
  have hact : ∀ x : U, IsLocallyConstant (fun g : Gal(D.L/D.F) => g • x) := by
    intro x
    let _ : TopologicalSpace U := ⊥
    have : DiscreteTopology U := ⟨rfl⟩
    exact (IsLocallyConstant.iff_continuous _).mpr
      (continuous_smul_of_isOpen_stabilizer x (stab x))
  have he_lc : IsLocallyConstant (Function.uncurry e) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    rintro ⟨g0, h0⟩
    have h1 : ∀ᶠ z in 𝓝 (g0, h0), u z.2 = u h0 :=
      (continuous_snd.tendsto (g0, h0)).eventually
        ((IsLocallyConstant.iff_eventually_eq _).mp hu h0)
    have h2 : ∀ᶠ z in 𝓝 (g0, h0), w z.1 = w g0 :=
      (continuous_fst.tendsto (g0, h0)).eventually
        ((IsLocallyConstant.iff_eventually_eq _).mp hw g0)
    have h3 : ∀ᶠ z in 𝓝 (g0, h0), z.1 • u h0 = g0 • u h0 :=
      (continuous_fst.tendsto (g0, h0)).eventually
        ((IsLocallyConstant.iff_eventually_eq _).mp (hact (u h0)) g0)
    filter_upwards [h1, h2, h3] with z hz1 hz2 hz3
    change w z.1 (z.1 • u z.2) = w g0 (g0 • u h0)
    rw [hz1, hz2, hz3]
  let ω : (muModule D.p D.F D.L).Two := fun g h => lg.symm (e g h)
  have hcont : (muModule D.p D.F D.L).Continuous₂ ω := he_lc.comp lg.symm
  have he : ∀ g h k, cyclotomicModP D g * e h k - e (g * h) k + e g (h * k) - e g h = 0 := by
    intro g h k
    simp only [e]
    rw [cw g h, cu h k, smul_add, map_add, mul_smul, inv_smul_smul]
    ring
  have hcoc : (muModule D.p D.F D.L).d₂ ω = 0 :=
    d₂_log_eq_zero (muModule D.p D.F D.L) lg (cyclotomicModP D) hlgs e he
  have hZ : ∀ q ∈ Zs, (D.p : 𝓞 D.F) ∉ q.asIdeal ∧ Ideal.absNorm q.asIdeal ≡ 1 [MOD D.p] ∧
      IsNormalisedTame D.p D.F D.L (zetaL D) q (selTau D q) ∧
      φ q ∈ decomposition D.L (.inl q) ∧ IsFrobenius D.L q (primeAbove D.L q) (φ q) ∧
      IsTameInflated D.p D.F D.L q
        (fun g h : decomposition D.L (.inl q) => ω g.1 h.1) := by
    intro q hq'
    obtain ⟨hpq, hN, htrivq⟩ := hZs q hq'
    obtain ⟨hφD, hφF⟩ := frobLifts_spec D q hpq (hφ q hq')
    refine ⟨hpq, hN, selTau_spec D q hpq, hφD, hφF, ?_⟩
    have over := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) q
    have hfixχ : ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), cyclotomicModP D g = 1 :=
      fun g hg => cyclotomicModP_eq_one D g (inertia_fixes_root_of_unity q _ hp hpq over.1
        over.2 _ (IsPrimitiveRoot.coe_units_iff.mpr (zetaL_spec D)).pow_eq_one g hg)
    have hky : ∀ k ∈ tameKernel D.p D.F D.L q, ∀ (π : D.Fˣ) (y : D.L), ord q π = 1 →
        y ^ D.p = algebraMap D.F D.L π.val → k y = y := fun k hk π y hπ hy =>
      ((mem_tameKernel D.p D.F D.L q k).mp hk).2 1 π y hπ (by rw [pow_one]; exact hy)
    have huI : ∀ k ∈ tameKernel D.p D.F D.L q, u k = 0 := fun k hk =>
      inertia_hom_vanishing D q hpq U u hu (fun g hg h _ => by rw [cu, htrivq g hg]) k
        (tameKernel_le_inertia hk) (hky k hk)
    have hwI : ∀ k ∈ tameKernel D.p D.F D.L q, ∀ x, w k x = 0 := fun k hk x =>
      inertia_hom_vanishing D q hpq (ZMod D.p) (fun g => w g x) (hw.comp (fun f => f x))
        (fun g hg h _ => by
          change w (g * h) x = w g x + w h x
          rw [cw, hfixχ g hg, one_mul, htrivq g⁻¹ (inv_mem hg)]) k
        (tameKernel_le_inertia hk) (hky k hk)
    intro g h k k' hk hk'
    show lg.symm (e (g * k).1 (h * k').1) = lg.symm (e g.1 h.1)
    congr 1
    simp only [e, Subgroup.coe_mul]
    rw [cu, huI _ hk', smul_zero, add_zero, cw, hwI _ hk, mul_zero, add_zero, mul_smul,
      htrivq k.1 (tameKernel_le_inertia hk)]
  have hout : ∀ v : B0198.Arithmetic.Place D.F, (∀ q ∈ Zs, v ≠ .inl q) →
      ∃ b : ((muModule D.p D.F D.L).restrict (decomposition D.L v)).One, IsLocallyConstant b ∧
        ((muModule D.p D.F D.L).restrict (decomposition D.L v)).d₁ b =
          fun g h => ω g.1 h.1 := by
    intro v hv
    obtain ⟨b, hb, hbe⟩ := hloc v hv
    refine ⟨fun g => lg.symm (b g), hb.comp lg.symm, ?_⟩
    refine (d₁_log_eq (muModule D.p D.F D.L) (decomposition D.L v) lg (cyclotomicModP D) hlgs
      b).trans ?_
    funext g h
    exact congrArg lg.symm (hbe g h).symm
  have hsum := tameReciprocityConditional hR D.p D.odd D.inputs D.F D.L (zetaL D) (zetaL_spec D) ω
    hcont hcoc Zs (selTau D) φ hZ hout
  have hconv : ∀ q, lg.symm (relationError (φ q) (selTau D q) (Ideal.absNorm q.asIdeal) e) =
      relationError (φ q) (selTau D q) (Ideal.absNorm q.asIdeal) ω := fun q =>
    (relationError_map lg.symm.toAddMonoidHom _ _ _ e).symm
  have h0 : lg.symm (∑ q ∈ Zs, relationError (φ q) (selTau D q) (Ideal.absNorm q.asIdeal) e) =
      0 := by
    rw [map_sum]
    exact (Finset.sum_congr rfl fun q _ => hconv q).trans hsum
  exact lg.symm.map_eq_zero_iff.mp h0

end B0199.Moment.Local
