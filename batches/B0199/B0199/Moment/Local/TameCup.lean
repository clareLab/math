module

public import B0199.Moment.Local.InertiaCocycles
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Ideal.Pointwise

public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic NumberField
open scoped Pointwise

section Roots

variable {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L]

theorem root_of_unity_eq (q : PrimeIdeal K) (P : Ideal (𝓞 L)) {p : ℕ} (hp : p.Prime)
    (hq : (p : 𝓞 K) ∉ q.asIdeal) (_prime : P.IsPrime) (lies : P.LiesOver q.asIdeal)
    (a b : 𝓞 L) (ha : a ^ p = 1) (hb : b ^ p = 1) (hab : a - b ∈ P) : a = b := by
  have : Fact p.Prime := ⟨hp⟩
  set η := a * b ^ (p - 1) with hηdef
  have hbb : b * b ^ (p - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel hp.one_le, hb]
  have ηp : η ^ p = 1 := by
    rw [hηdef, mul_pow, ha, ← pow_mul, mul_comm (p - 1) p, pow_mul, hb, one_pow, one_mul]
  have hη : η - 1 ∈ P := by
    have e : η - 1 = (a - b) * b ^ (p - 1) := by rw [sub_mul, hbb]
    rw [e]
    exact P.mul_mem_right _ hab
  by_cases e : η = 1
  · calc a = a * (b * b ^ (p - 1)) := by rw [hbb, mul_one]
      _ = η * b := by rw [hηdef]; ring
      _ = b := by rw [e, one_mul]
  exfalso
  have prim : IsPrimitiveRoot η p := IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime ηp e)
  have hη1 : Ideal.Quotient.mk P η = 1 := by
    rw [← map_one (Ideal.Quotient.mk P), Ideal.Quotient.eq]
    exact hη
  have hsum := congrArg (Ideal.Quotient.mk P) (prim.geom_sum_eq_zero hp.one_lt)
  rw [map_sum, map_zero] at hsum
  simp only [map_pow, hη1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one] at hsum
  have hpP : (p : 𝓞 L) ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact hsum
  apply hq
  rw [Ideal.mem_of_liesOver P q.asIdeal, map_natCast]
  exact hpP

theorem frobenius_fixes_root (q : PrimeIdeal K) (P : Ideal (𝓞 L)) {p : ℕ} (hp : p.Prime)
    (hq : (p : 𝓞 K) ∉ q.asIdeal) (prime : P.IsPrime) (lies : P.LiesOver q.asIdeal)
    (hN : Nat.card (𝓞 K ⧸ q.asIdeal) ≡ 1 [MOD p]) (φ : Gal(L/K))
    (hφ : ∀ x : 𝓞 L, φ • x - x ^ Nat.card (𝓞 K ⧸ q.asIdeal) ∈ P) (ξ : L) (hξ : ξ ^ p = 1) :
    φ ξ = ξ := by
  have int : IsIntegral ℤ ξ := by
    apply IsIntegral.of_pow hp.pos
    rw [hξ]
    exact isIntegral_one
  let a : 𝓞 L := ⟨ξ, int⟩
  have ha : a ^ p = 1 := RingOfIntegers.ext hξ
  have hpow : a ^ Nat.card (𝓞 K ⧸ q.asIdeal) = a := by
    conv_lhs => rw [← Nat.mod_add_div (Nat.card (𝓞 K ⧸ q.asIdeal)) p]
    rw [pow_add, pow_mul, ha, one_pow, mul_one, hN, Nat.mod_eq_of_lt hp.one_lt, pow_one]
  have hφa : (φ • a) ^ p = 1 := by rw [← smul_pow', ha, smul_one]
  have hmem := hφ a
  rw [hpow] at hmem
  have e := root_of_unity_eq q P hp hq prime lies (φ • a) a hφa ha hmem
  exact congrArg (fun t : 𝓞 L => (t : L)) e

omit [NumberField K] in
theorem conj_mem_inertia (P : Ideal (𝓞 L)) (φ τ : Gal(L/K))
    (hφ : φ ∈ MulAction.stabilizer Gal(L/K) P) (hτ : τ ∈ P.inertia Gal(L/K)) :
    φ * τ * φ⁻¹ ∈ P.inertia Gal(L/K) := by
  rw [Ideal.mem_inertia] at hτ ⊢
  intro x
  have h := Ideal.smul_mem_pointwise_smul φ _ P (hτ (φ⁻¹ • x))
  rw [MulAction.mem_stabilizer_iff.mp hφ] at h
  simpa only [smul_sub, smul_inv_smul, mul_smul] using h

end Roots

theorem cyclotomicModP_eq_one (D : Datum) (g : Gal(D.L/D.F))
    (hg : g (zetaL D : D.L) = zetaL D) : cyclotomicModP D g = 1 := by
  have hp : D.p.Prime := Fact.out
  have : CharZero D.L := charZero_of_injective_algebraMap (algebraMap D.F D.L).injective
  have : NeZero (D.p : D.L) := ⟨Nat.cast_ne_zero.mpr hp.ne_zero⟩
  have : IsAlgClosed D.L := IsAlgClosure.isAlgClosed D.F
  have hζ : IsPrimitiveRoot (zetaL D : D.L) D.p :=
    IsPrimitiveRoot.coe_units_iff.mpr (zetaL_spec D)
  have hs := cyclotomicCharacter.spec (L := D.L) D.p (n := 1) g.toRingEquiv (zetaL D : D.L)
    (by rw [pow_one]; exact hζ.pow_eq_one)
  set c := (cyclotomicCharacter D.L D.p g.toRingEquiv).val.toZModPow 1 with hc
  change g (zetaL D : D.L) = _ at hs
  rw [hg] at hs
  have hlt : c.val < D.p := by
    have := ZMod.val_lt c
    simpa using this
  have hval : c.val = 1 := by
    have e : (zetaL D : D.L) ^ 1 = (zetaL D : D.L) ^ c.val := by rw [pow_one]; exact hs
    exact (hζ.pow_inj hp.one_lt hlt e).symm
  have hc1 : c = 1 := by
    have : Fact (1 < D.p ^ 1) := ⟨by rw [pow_one]; exact hp.one_lt⟩
    apply ZMod.val_injective
    rw [hval, ZMod.val_one]
  set x : ℤ_[D.p] := (cyclotomicCharacter D.L D.p g.toRingEquiv : ℤ_[D.p]) with hx
  have h1 : x - 1 ∈ RingHom.ker (PadicInt.toZModPow 1 : ℤ_[D.p] →+* ZMod (D.p ^ 1)) := by
    rw [RingHom.mem_ker, map_sub, map_one]
    change c - 1 = 0
    rw [hc1, sub_self]
  rw [PadicInt.ker_toZModPow, pow_one, ← PadicInt.maximalIdeal_eq_span_p,
    ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at h1
  exact h1

theorem inertia_hom_vanishing (D : Datum) (q : PrimeIdeal D.F)
    (hq : (D.p : 𝓞 D.F) ∉ q.asIdeal) (U : Type) [AddCommGroup U] [Module (ZMod D.p) U]
    [Finite U] (u : Gal(D.L/D.F) → U) (hu : IsLocallyConstant u)
    (hom : ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F),
      ∀ h ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), u (g * h) = u g + u h)
    (k : Gal(D.L/D.F)) (hk : k ∈ (primeAbove D.L q).inertia Gal(D.L/D.F))
    (hky : ∀ (π : D.Fˣ) (y : D.L), ord q π = 1 → y ^ D.p = algebraMap D.F D.L π.val →
      k y = y) : u k = 0 := by
  classical
  have hp : D.p.Prime := Fact.out
  set P := primeAbove D.L q
  have over := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) q
  have hτ := selTau_spec D q hq
  obtain ⟨π, y, hπ, hy⟩ := exists_uniformiser_root (L := D.L) q hp.pos
  have hζ : IsPrimitiveRoot ((zetaL D : D.Lˣ) : D.L) D.p :=
    IsPrimitiveRoot.coe_units_iff.mpr (zetaL_spec D)
  have y0 : y ≠ 0 := by
    intro e
    rw [e, zero_pow hp.ne_zero] at hy
    exact (map_ne_zero (algebraMap D.F D.L)).mpr π.ne_zero hy.symm
  let I := P.inertia Gal(D.L/D.F)
  have fixμ : ∀ g ∈ I, ∀ ξ : D.L, ξ ^ D.p = 1 → g ξ = ξ := fun g hg ξ hξ =>
    inertia_fixes_root_of_unity q P hp hq over.1 over.2 ξ hξ g hg
  have quot (g : Gal(D.L/D.F)) : (g y / y) ^ D.p = 1 := by
    rw [div_pow, ← map_pow, hy, g.commutes, div_self ((map_ne_zero _).mpr π.ne_zero)]
  have q0 (g : Gal(D.L/D.F)) : g y / y ≠ 0 :=
    div_ne_zero ((map_ne_zero g).mpr y0) y0
  let r : Gal(D.L/D.F) → rootsOfUnity D.p D.L := fun g =>
    ⟨Units.mk0 (g y / y) (q0 g), by
      rw [mem_rootsOfUnity]
      exact Units.ext (by simpa using quot g)⟩
  have rval (g : Gal(D.L/D.F)) : ((r g : D.Lˣ) : D.L) = g y / y := rfl
  let ρ : I →* Multiplicative U × rootsOfUnity D.p D.L :=
    { toFun := fun g => (Multiplicative.ofAdd (u g.1), r g.1)
      map_one' := by
        refine Prod.ext ?_ ?_
        · have h := hom 1 I.one_mem 1 I.one_mem
          rw [mul_one, left_eq_add] at h
          change Multiplicative.ofAdd (u 1) = 1
          rw [h, ofAdd_zero]
        · apply Subtype.ext
          apply Units.ext
          change (1 : Gal(D.L/D.F)) y / y = 1
          rw [AlgEquiv.one_apply, div_self y0]
      map_mul' := fun g h => by
        refine Prod.ext ?_ ?_
        · change Multiplicative.ofAdd (u (g.1 * h.1)) =
            Multiplicative.ofAdd (u g.1) * Multiplicative.ofAdd (u h.1)
          rw [hom g.1 g.2 h.1 h.2, ofAdd_add]
        · apply Subtype.ext
          apply Units.ext
          change (g.1 * h.1) y / y = (g.1 y / y) * (h.1 y / y)
          have e : h.1 y = (h.1 y / y) * y := by rw [div_mul_cancel₀ _ y0]
          rw [AlgEquiv.mul_apply, e, map_mul, fixμ g.1 g.2 _ (quot h.1)]
          field_simp }
  let _ : TopologicalSpace (Multiplicative U × rootsOfUnity D.p D.L) := ⊥
  have : DiscreteTopology (Multiplicative U × rootsOfUnity D.p D.L) := ⟨rfl⟩
  have hyc : IsLocallyConstant (fun g : Gal(D.L/D.F) => g y) := by
    rw [IsLocallyConstant.iff_isOpen_fiber]
    intro t
    rw [isOpen_iff_forall_mem_open]
    intro g hg
    refine ⟨(fun h => g * h) '' (MulAction.stabilizer Gal(D.L/D.F) y : Set _), ?_,
      (stabilizer_isOpen_of_isIntegral y).leftCoset g, ⟨1, one_mem _, mul_one g⟩⟩
    rintro _ ⟨h, hh, rfl⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hg ⊢
    rw [AlgEquiv.mul_apply, show h y = y from MulAction.mem_stabilizer_iff.mp hh]
    exact hg
  have hr : IsLocallyConstant r := by
    rw [IsLocallyConstant.iff_isOpen_fiber]
    intro s
    have e : r ⁻¹' {s} = (fun g : Gal(D.L/D.F) => g y) ⁻¹' {((s : D.Lˣ) : D.L) * y} := by
      ext g
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · rintro rfl
        rw [rval, div_mul_cancel₀ _ y0]
      · intro h
        apply Subtype.ext
        apply Units.ext
        rw [rval, h, mul_div_cancel_right₀ _ y0]
    rw [e]
    exact hyc.isOpen_fiber _
  have hρc : Continuous ρ := by
    apply continuous_discrete_rng.mpr
    intro s
    have e : ρ ⁻¹' {s} = ((fun g : I => Multiplicative.ofAdd (u g.1)) ⁻¹' {s.1}) ∩
        ((fun g : I => r g.1) ⁻¹' {s.2}) := by
      ext g
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Prod.ext_iff]
      exact Iff.rfl
    rw [e]
    exact (((hu.comp_continuous continuous_subtype_val).comp Multiplicative.ofAdd).isOpen_fiber
      _).inter ((hr.comp_continuous continuous_subtype_val).isOpen_fiber _)
  have hQ : IsPGroup D.p (Multiplicative U × rootsOfUnity D.p D.L) := by
    intro s
    refine ⟨1, ?_⟩
    rw [pow_one]
    refine Prod.ext ?_ ?_
    · apply Multiplicative.toAdd.injective
      change Multiplicative.toAdd (s.1 ^ D.p) = Multiplicative.toAdd (1 : Multiplicative U)
      rw [toAdd_pow, toAdd_one, ← Nat.cast_smul_eq_nsmul (ZMod D.p), ZMod.natCast_self, zero_smul]
    · change s.2 ^ D.p = 1
      exact Subtype.ext ((mem_rootsOfUnity _ _).mp s.2.2)
  have hτy : (selTau D q) y = ((zetaL D : D.Lˣ) : D.L) * y := hτ.2 π y hπ hy
  have hc := inertia_image_cyclic q P hq over.1 over.2 _ hζ π y hy ⟨selTau D q, hτ.1⟩ hτy
    (Multiplicative U × rootsOfUnity D.p D.L) ρ hρc hQ ⟨k, hk⟩
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hc
  let f₂ : Multiplicative U × rootsOfUnity D.p D.L →* D.Lˣ :=
    (rootsOfUnity D.p D.L).subtype.comp (MonoidHom.snd _ _)
  let f₁ : Multiplicative U × rootsOfUnity D.p D.L →* Multiplicative U := MonoidHom.fst _ _
  have e₂ := congrArg f₂ hn
  have e₁ := congrArg f₁ hn
  rw [map_zpow] at e₂ e₁
  have r₂τ : f₂ (ρ ⟨selTau D q, hτ.1⟩) = zetaL D := by
    apply Units.ext
    change (selTau D q) y / y = _
    rw [hτy, mul_div_cancel_right₀ _ y0]
  have r₂k : f₂ (ρ ⟨k, hk⟩) = 1 := by
    apply Units.ext
    change k y / y = _
    rw [hky π y hπ hy, div_self y0, Units.val_one]
  rw [r₂τ, r₂k] at e₂
  obtain ⟨m, rfl⟩ := ((zetaL_spec D).zpow_eq_one_iff_dvd n).mp e₂
  change (Multiplicative.ofAdd (u (selTau D q))) ^ ((D.p : ℤ) * m) =
    Multiplicative.ofAdd (u k) at e₁
  have e₃ := congrArg Multiplicative.toAdd e₁
  rw [toAdd_zpow, toAdd_ofAdd, toAdd_ofAdd, mul_comm, mul_zsmul, natCast_zsmul,
    ← Nat.cast_smul_eq_nsmul (ZMod D.p), ZMod.natCast_self, zero_smul, zsmul_zero] at e₃
  exact e₃.symm

theorem tameCupErrorOdd : TameCupErrorOdd := by
  intro D U _ _ _ _ stab u w hu hw cu cw q hq hN htriv φ hφ
  have hp : D.p.Prime := Fact.out
  set P := primeAbove D.L q with hPdef
  have over := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) q
  have hτ := selTau_spec D q hq
  set τ := selTau D q with hτdef
  set N := Ideal.absNorm q.asIdeal with hNdef
  have hζ : IsPrimitiveRoot ((zetaL D : D.Lˣ) : D.L) D.p :=
    IsPrimitiveRoot.coe_units_iff.mpr (zetaL_spec D)
  have hτi (i : ℕ) : τ ^ i ∈ P.inertia Gal(D.L/D.F) := Subgroup.pow_mem _ hτ.1 i
  have hsφ := selPhi_spec D q
  have hNc : Nat.card (𝓞 D.F ⧸ q.asIdeal) ≡ 1 [MOD D.p] := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
    exact hN
  have fixI : ∀ g ∈ P.inertia Gal(D.L/D.F), ∀ ξ : D.L, ξ ^ D.p = 1 → g ξ = ξ :=
    fun g hg ξ hξ => inertia_fixes_root_of_unity q P hp hq over.1 over.2 ξ hξ g hg
  obtain ⟨a, rfl⟩ := hφ
  set φ := selPhi D q * τ ^ a with hφdef
  have φfix : ∀ ξ : D.L, ξ ^ D.p = 1 → φ ξ = ξ := fun ξ hξ => by
    rw [hφdef, AlgEquiv.mul_apply, fixI _ (hτi a) ξ hξ]
    exact frobenius_fixes_root q P hp hq over.1 over.2 hNc _ hsφ.1 ξ hξ
  have φstab : φ ∈ MulAction.stabilizer Gal(D.L/D.F) P :=
    mul_mem hsφ.2 (Ideal.inertia_le_stabilizer _ (hτi a))
  set k := φ * τ * φ⁻¹ * (τ ^ N)⁻¹ with hkdef
  have hk : k ∈ P.inertia Gal(D.L/D.F) :=
    mul_mem (conj_mem_inertia P φ τ φstab hτ.1) (inv_mem (hτi N))
  have N1 : (N : ZMod D.p) = 1 := by
    rw [← Nat.cast_one]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hN
  have Npos : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h] at N1
      simp at N1
    · exact h
  have hky : ∀ (π : D.Fˣ) (y : D.L), ord q π = 1 → y ^ D.p = algebraMap D.F D.L π.val →
      k y = y := by
    intro π y hπ hy
    have y0 : y ≠ 0 := by
      intro e
      rw [e, zero_pow hp.ne_zero] at hy
      exact (map_ne_zero (algebraMap D.F D.L)).mpr π.ne_zero hy.symm
    let c : Gal(D.L/D.F) → D.L := fun g => g y / y
    have cp (g : Gal(D.L/D.F)) : c g ^ D.p = 1 := by
      simp only [c]
      rw [div_pow, ← map_pow, hy, g.commutes, div_self ((map_ne_zero _).mpr π.ne_zero)]
    let Fx : Gal(D.L/D.F) → Prop := fun g => ∀ ξ : D.L, ξ ^ D.p = 1 → g ξ = ξ
    have Fxinv (g : Gal(D.L/D.F)) (hg : Fx g) : Fx g⁻¹ := fun ξ hξ => by
      have := hg ξ hξ
      rw [← this, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply, this]
    have cmul (g h : Gal(D.L/D.F)) (hg : Fx g) : c (g * h) = c g * c h := by
      simp only [c]
      have e : g (h y) = (h y / y) * g y := by
        conv_lhs => rw [show h y = (h y / y) * y by rw [div_mul_cancel₀ _ y0]]
        rw [map_mul, hg _ (cp h)]
      rw [AlgEquiv.mul_apply, e]
      ring
    have c1 : c 1 = 1 := by simp only [c, AlgEquiv.one_apply, div_self y0]
    have cinv (g : Gal(D.L/D.F)) (hg : Fx g⁻¹) : c g⁻¹ * c g = 1 := by
      rw [← cmul _ _ hg, inv_mul_cancel, c1]
    have Fxτ : Fx τ := fun ξ hξ => fixI τ hτ.1 ξ hξ
    have cτ : c τ = zetaL D := by
      simp only [c]
      rw [hτ.2 π y hπ hy, mul_div_cancel_right₀ _ y0]
    have cτN (i : ℕ) : c (τ ^ i) = (zetaL D : D.L) ^ i := by
      induction i with
      | zero => rw [pow_zero, pow_zero, c1]
      | succ i ih =>
        rw [pow_succ, cmul _ _ (fun ξ hξ => fixI _ (hτi i) ξ hξ), ih, cτ, pow_succ]
    have ζN : (zetaL D : D.L) ^ N = zetaL D := by
      rw [← pow_mod_prime_root hζ, hN, Nat.mod_eq_of_lt hp.one_lt, pow_one]
    have FxτN : Fx (τ ^ N) := fun ξ hξ => fixI _ (hτi N) ξ hξ
    have Fxφτ : Fx (φ * τ) := fun ξ hξ => by rw [AlgEquiv.mul_apply, Fxτ ξ hξ, φfix ξ hξ]
    have Fxconj : Fx (φ * τ * φ⁻¹) := fun ξ hξ => by
      rw [AlgEquiv.mul_apply, Fxinv φ φfix ξ hξ, Fxφτ ξ hξ]
    have ck : c k = 1 := by
      rw [hkdef, cmul _ _ Fxconj, cmul _ _ Fxφτ, cmul _ _ φfix]
      have h1 := cinv φ (Fxinv φ φfix)
      have h2 := cinv (τ ^ N) (Fxinv _ FxτN)
      rw [cτN, ζN] at h2
      rw [cτ]
      calc c φ * (zetaL D : D.L) * c φ⁻¹ * c (τ ^ N)⁻¹
          = (c φ⁻¹ * c φ) * (c (τ ^ N)⁻¹ * (zetaL D : D.L)) := by ring
        _ = 1 := by rw [h1, h2, one_mul]
    have e : k y = c k * y := by simp only [c]; rw [div_mul_cancel₀ _ y0]
    rw [e, ck, one_mul]
  have huk : u k = 0 := inertia_hom_vanishing D q hq U u hu
    (fun g hg h _ => by rw [cu, htriv g hg]) k hk hky
  have κτ (i : ℕ) : cyclotomicModP D (τ ^ i) = 1 :=
    cyclotomicModP_eq_one D _ (fixI _ (hτi i) _ hζ.pow_eq_one)
  have κ1 : cyclotomicModP D 1 = 1 := cyclotomicModP_eq_one D 1 rfl
  have u1 : u 1 = 0 := by
    have h := cu 1 1
    rwa [mul_one, one_smul, left_eq_add] at h
  have w1 (x : U) : w 1 x = 0 := by
    have h := cw 1 1 x
    rw [mul_one, κ1, one_mul, inv_one, one_smul, left_eq_add] at h
    exact h
  have uτi (i : ℕ) : u (τ ^ i) = i • u τ := by
    induction i with
    | zero => rw [pow_zero, u1, zero_smul]
    | succ i ih => rw [pow_succ, cu, ih, htriv _ (hτi i), succ_nsmul]
  have wτi (i : ℕ) (x : U) : w (τ ^ i) x = i • w τ x := by
    induction i with
    | zero => rw [pow_zero, w1, zero_smul]
    | succ i ih =>
      rw [pow_succ, cw, ih, κτ, one_mul, htriv _ (inv_mem (hτi i)), succ_nsmul]
  have Nsmul (x : U) : N • x = x := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod D.p), N1, one_smul]
  have uinv : u φ⁻¹ = -(φ⁻¹ • u φ) := by
    have h := cu φ φ⁻¹
    rw [mul_inv_cancel, u1] at h
    rw [eq_neg_iff_add_eq_zero, add_comm]
    have h2 := congrArg (fun x => φ⁻¹ • x) h
    simp only [smul_zero, smul_add, inv_smul_smul] at h2
    rw [h2]
  have conjI : φ * τ * φ⁻¹ ∈ P.inertia Gal(D.L/D.F) := conj_mem_inertia P φ τ φstab hτ.1
  have uconj : u (φ * τ * φ⁻¹) = φ • u τ := by
    rw [cu, cu, uinv, smul_neg, ← mul_smul, htriv _ conjI]
    abel
  have uconj' : u (φ * τ * φ⁻¹) = u τ := by
    have e : φ * τ * φ⁻¹ = k * τ ^ N := by rw [hkdef, inv_mul_cancel_right]
    rw [e, cu, huk, htriv k hk, uτi, Nsmul, zero_add]
  have φuτ : φ • u τ = u τ := uconj.symm.trans uconj'
  have sumz : ∑ i ∈ Finset.range N, ((i : ℕ) : ZMod D.p) = 0 := by
    have h2 := Finset.sum_range_id_mul_two N
    have h3 := congrArg (fun n : ℕ => (n : ZMod D.p)) h2
    simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_sub Npos, N1, Nat.cast_one, sub_self,
      mul_zero] at h3
    have two : (2 : ZMod D.p) ≠ 0 := by
      intro e
      have : ((2 : ℕ) : ZMod D.p) = 0 := by exact_mod_cast e
      rw [ZMod.natCast_eq_zero_iff] at this
      exact D.odd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
    exact (mul_eq_zero.mp h3).resolve_right (by exact_mod_cast two)
  simp only [relationError]
  rw [φuτ, htriv _ (hτi N), wτi, nsmul_eq_mul, N1, one_mul, one_smul, w1, add_zero]
  have hs : ∑ i ∈ Finset.range N, w (τ ^ i) ((τ ^ i) • u τ) = 0 := by
    have e : ∀ i ∈ Finset.range N, w (τ ^ i) ((τ ^ i) • u τ) =
        ((i : ℕ) : ZMod D.p) * w τ (u τ) := fun i _ => by
      rw [htriv _ (hτi i), wτi, nsmul_eq_mul]
    rw [Finset.sum_congr rfl e, ← Finset.sum_mul, sumz, zero_mul]
  rw [hs, sub_zero]

end B0199.Moment.Local
