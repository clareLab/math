module

public import B0199.Moment.Local.LocalInvariant
public import B0199.Moment.Algebra.Conditions
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.FieldTheory.Galois.Profinite

public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic NumberField B0199.Moment
open Topology

variable {p : ℕ} [Fact p.Prime] {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L]
  [IsAlgClosure K L] {q : PrimeIdeal K} {ζ : Lˣ}

theorem two_ne_zero_of_odd (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  have hp : p.Prime := Fact.out
  have h : ((2 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  exact_mod_cast h

theorem local_invariant_of_local (hR : Algebra.RelationErrorTame) (hp2 : p ≠ 2)
    (inv : ((muModule p K L).restrict (decomposition L (.inl q))).Two →+ ZMod p)
    (hinv : ∀ b : ((muModule p K L).restrict (decomposition L (.inl q))).One,
      IsLocallyConstant b → inv (((muModule p K L).restrict (decomposition L (.inl q))).d₁ b) = 0)
    (c : (ZMod p)ˣ)
    (hnorm : ∀ (x : decomposition L (.inl q) →* Multiplicative (ZMod p)) (π : Kˣ)
      (φ : decomposition L (.inl q)), IsLocallyConstant x →
      (∀ g : decomposition L (.inl q), g.1 ∈ (primeAbove L q).inertia Gal(L/K) → x g = 1) →
      ord q π = 1 → IsFrobenius L q (primeAbove L q) φ.1 →
      inv (cupKummer p K L (.inl q) (fun g => Multiplicative.toAdd (x g)) (π : K)) =
        (c : ZMod p) * Multiplicative.toAdd (x φ))
    (hζ : IsPrimitiveRoot ζ p) (hq : (p : 𝓞 K) ∉ q.asIdeal)
    (hN : Ideal.absNorm q.asIdeal ≡ 1 [MOD p]) (τ φ : Gal(L/K))
    (hτ : IsNormalisedTame p K L ζ q τ) (hφD : φ ∈ decomposition L (.inl q))
    (hφ : IsFrobenius L q (primeAbove L q) φ)
    (ωD : decomposition L (.inl q) → decomposition L (.inl q) → Additive (rootsOfUnity p L))
    (hlc : IsLocallyConstant (Function.uncurry ωD))
    (hcocD : ∀ g h k, ωD g h + ωD (g * h) k = ωD h k + ωD g (h * k))
    (hinf : IsTameInflated p K L q ωD) :
    inv ωD = (c : ZMod p) * rootLog hζ (relationError (⟨φ, hφD⟩ : decomposition L (.inl q))
      ⟨τ, Ideal.inertia_le_stabilizer _ hτ.1⟩ (Ideal.absNorm q.asIdeal) ωD) := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have over := B0198.RamifiedCharacters.primeAbove_spec (L := L) q
  set π := QuotientGroup.mk' (tameSubgroup p K L q)
  have hτD : τ ∈ decomposition L (.inl q) := Ideal.inertia_le_stabilizer _ hτ.1
  set τD : decomposition L (.inl q) := ⟨τ, hτD⟩
  set φD : decomposition L (.inl q) := ⟨φ, hφD⟩
  set N := Ideal.absNorm q.asIdeal with hNdef
  have hN1 : (N : ZMod p) = 1 := by
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
    exact hN
  have hrel : π φD * π τD = π τD ^ N * π φD := tame_relation hq τD φD hτ.1 hφ
  have hcoord := tame_coordinates hq hζ τD φD hτ hφ
  have htriv : ∀ d : decomposition L (.inl q), ∀ a : Additive (rootsOfUnity p L),
      d.1 • a = a := fun d a => decomposition_smul_root hq hN d.2 a
  set lg := rootLog hζ
  let ω' : decomposition L (.inl q) → decomposition L (.inl q) → ZMod p :=
    fun g h => lg (ωD g h)
  have hω'inv : ∀ g h k k', k ∈ tameSubgroup p K L q → k' ∈ tameSubgroup p K L q →
      ω' (g * k) (h * k') = ω' g h := fun g h k k' hk hk' => by
    have e : ωD (g * k) (h * k') = ωD g h := hinf g h k k'
      ((mem_tameSubgroup p K L q k).mp hk) ((mem_tameSubgroup p K L q k').mp hk')
    simp only [ω']
    rw [e]
  have hω'lc : IsLocallyConstant (Function.uncurry ω') := hlc.comp lg
  have hω'coc : ∀ g h k, ω' g h + ω' (g * h) k = ω' h k + ω' g (h * k) := by
    intro g h k
    simp only [ω']
    rw [← map_add, ← map_add, hcocD]
  let cb := descendTwo (tameSubgroup p K L q) ω'
  have hcb : CentralCocycle cb := descendTwo_centralCocycle hω'inv hω'lc hω'coc
  have hcbmk : ∀ g h, cb (π g) (π h) = ω' g h := descendTwo_mk hω'inv
  obtain ⟨-, -, ⟨u, v, hulc, hvlc, huv, -, -, hsplit⟩, -⟩ :=
    (hR p hp2).1 _ (π φD) (π τD) N hN1 hrel hcoord
  obtain ⟨b, hblc, hb⟩ := hsplit cb hcb
  set e := relationError (π φD) (π τD) N cb with he
  have he' : e = lg (relationError φD τD N ωD) := by
    have h2 : relationError φD τD N (fun g h => cb (π g) (π h)) =
        lg (relationError φD τD N ωD) := by
      refine Eq.trans ?_ (relationError_map lg.toAddMonoidHom φD τD N ωD)
      congr 1
      funext g h
      exact hcbmk g h
    rw [he, relationError_comp π, h2]
  have hu_hom := coordinate_hom hN1 hrel hcoord.1 hulc 0 1
    (fun a b' => by rw [(huv a b').1]; ring)
  have hv_hom := coordinate_hom hN1 hrel hcoord.1 hvlc 1 0
    (fun a b' => by rw [(huv a b').2]; ring)
  obtain ⟨π0, r, hπ0, hr⟩ := exists_uniformiser_root (L := L) q hp.pos
  have hπ0L : algebraMap K L π0 ≠ 0 := (map_ne_zero _).mpr π0.ne_zero
  have hr0 : r ≠ 0 := fun h => hπ0L (by rw [← hr, h, zero_pow hp.ne_zero])
  have hκ : ∀ d : decomposition L (.inl q), d.1 r =
      ((Additive.toMul (kummerCocycle p K L (π0 : K) d.1) : rootsOfUnity p L) : Lˣ) * r :=
    fun d => kummer_spec hq hN π0.ne_zero d.2 hr
  let w : decomposition L (.inl q) → ZMod p := fun d => lg (kummerCocycle p K L (π0 : K) d.1)
  have hκeq : ∀ d d' : decomposition L (.inl q), d.1 r = d'.1 r →
      kummerCocycle p K L (π0 : K) d.1 = kummerCocycle p K L (π0 : K) d'.1 := by
    intro d d' h
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    apply mul_right_cancel₀ hr0
    rw [← hκ d, ← hκ d', h]
  have hw_hom : ∀ g h, w (g * h) = w g + w h := by
    intro g h
    simp only [w]
    rw [← map_add]
    congr 1
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    have hfix : g.1 (((Additive.toMul (kummerCocycle p K L (π0 : K) h.1) :
        rootsOfUnity p L) : Lˣ) : L) =
        ((Additive.toMul (kummerCocycle p K L (π0 : K) h.1) : rootsOfUnity p L) : Lˣ) :=
      decomposition_fixes_root hq hN g.2 _ (by
        rw [← Units.val_pow_eq_pow_val, (Additive.toMul (kummerCocycle p K L (π0 : K) h.1)).2,
          Units.val_one])
    apply mul_right_cancel₀ hr0
    have e1 := hκ (g * h)
    rw [Subgroup.coe_mul, AlgEquiv.mul_apply, hκ h, map_mul, hfix, hκ g] at e1
    rw [Subgroup.coe_mul, ← e1, toMul_add]
    simp only [Subgroup.coe_mul, Units.val_mul]
    ring
  have hw_inv : ∀ g k, k ∈ tameSubgroup p K L q → w (g * k) = w g := by
    intro g k hk
    have hkr : k.1 r = r := ((mem_tameKernel p K L q _).mp
      ((mem_tameSubgroup p K L q k).mp hk)).2 1 π0 r hπ0 (by rw [pow_one]; exact hr)
    rw [hw_hom, add_eq_left]
    have : kummerCocycle p K L (π0 : K) k.1 =
        kummerCocycle p K L (π0 : K) (1 : decomposition L (.inl q)).1 :=
      hκeq k 1 (by rw [hkr]; rfl)
    have h1 : w 1 = 0 := by
      have := hw_hom 1 1
      rw [mul_one] at this
      exact left_eq_add.mp this
    change lg _ = 0
    rw [this]
    exact h1
  have hwlc : IsLocallyConstant w :=
    locallyConstant_of_factor ((apply_locallyConstant r).comp_continuous continuous_subtype_val)
      (fun d d' h => by simp only [w]; rw [hκeq d d' h])
  have hwτ : w τD = 1 := by
    change lg _ = 1
    rw [rootLog_eq_iff, ZMod.val_one, pow_one]
    apply Units.ext
    apply mul_right_cancel₀ hr0
    rw [← hκ τD]
    exact hτ.2 π0 r hπ0 hr
  set s := w φD
  have hw_pow : ∀ (g : decomposition L (.inl q)) (n : ℕ), w (g ^ n) = n * w g := by
    intro g n
    induction n with
    | zero =>
      have := hw_hom 1 1
      rw [mul_one] at this
      simpa using (left_eq_add.mp this)
    | succ n ih => rw [pow_succ, hw_hom, ih]; push_cast; ring
  have hwv : ∀ g : decomposition L (.inl q), w g = v (π g) + s * u (π g) := by
    have e := locallyConstant_eq_of_denseRange hcoord.1
      (descendOne_locallyConstant hw_inv hwlc)
      (hvlc.add ((hulc.comp (fun z => s * z))))
      (fun ab => by
        obtain ⟨a, b'⟩ := ab
        have e2 : π τD ^ a * π φD ^ b' = π (τD ^ a * φD ^ b') := by
          rw [map_mul, map_pow, map_pow]
        have e3 : descendOne (tameSubgroup p K L q) w (π (τD ^ a * φD ^ b')) =
            w (τD ^ a * φD ^ b') := descendOne_mk hw_inv _
        show descendOne _ w (π τD ^ a * π φD ^ b') =
          v (π τD ^ a * π φD ^ b') + s * u (π τD ^ a * π φD ^ b')
        rw [e2, e3, hw_hom, hw_pow, hw_pow, hwτ, ← e2, (huv a b').1, (huv a b').2]
        ring)
    intro g
    have h1 := congrFun e (π g)
    change descendOne _ w (π g) = v (π g) + s * u (π g) at h1
    rw [← h1]
    exact (descendOne_mk hw_inv g).symm
  have hu1 : u 1 = 0 := by simpa using (huv 0 0).1
  let x : decomposition L (.inl q) →* Multiplicative (ZMod p) :=
    { toFun := fun g => Multiplicative.ofAdd (u (π g))
      map_one' := by simp [hu1]
      map_mul' := fun g h => by simp [hu_hom] }
  have hxlc : IsLocallyConstant x :=
    (hulc.comp_continuous QuotientGroup.continuous_mk).comp Multiplicative.ofAdd
  have hxI : ∀ g : decomposition L (.inl q), g.1 ∈ (primeAbove L q).inertia Gal(L/K) →
      x g = 1 := by
    intro g hg
    obtain ⟨a, ha⟩ := inertia_value hq hζ τD hτ hulc hg
    have h0 : u (π τD ^ a) = 0 := by
      have := (huv a 0).1
      simpa using this
    change Multiplicative.ofAdd (u (π g)) = 1
    rw [ha, h0]
    rfl
  have hxφ : Multiplicative.toAdd (x φD) = 1 := by
    change u (π φD) = 1
    simpa using (huv 0 1).1
  have hX := hnorm x π0 φD hxlc hxI hπ0 hφ
  rw [hxφ, mul_one] at hX
  let X : decomposition L (.inl q) → decomposition L (.inl q) → Additive (rootsOfUnity p L) :=
    cupKummer p K L (.inl q) (fun g => Multiplicative.toAdd (x g)) (π0 : K)
  have hXgh : ∀ g h, X g h = (u (π g)).val • kummerCocycle p K L (π0 : K) h.1 :=
    fun _ _ => rfl
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_of_odd hp2
  let β : decomposition L (.inl q) → ZMod p := fun g => -(u (π g)) ^ 2 / 2
  let B' : decomposition L (.inl q) → ZMod p := fun g => b (π g) - e * s * β g
  let B'' : decomposition L (.inl q) → Additive (rootsOfUnity p L) := fun g => lg.symm (B' g)
  have hB''lc : IsLocallyConstant B'' := by
    have h1 : IsLocallyConstant B' :=
      (((hblc.comp_continuous QuotientGroup.continuous_mk).prodMk
        (hulc.comp_continuous QuotientGroup.continuous_mk))).comp
        (fun z : ZMod p × ZMod p => z.1 - e * s * (-(z.2) ^ 2 / 2))
    exact h1.comp lg.symm
  have hpt : ∀ g h : decomposition L (.inl q),
      ωD g h = e.val • X g h + (B'' g + B'' h - B'' (g * h)) := by
    intro g h
    apply lg.injective
    have hbgh : b (π g) + b (π h) - b (π g * π h) =
        cb (π g) (π h) - e * (u (π g) * v (π h)) := hb (π g) (π h)
    rw [hcbmk] at hbgh
    have hu' := hu_hom (π g) (π h)
    rw [map_add, map_nsmul, map_sub, map_add, hXgh, map_nsmul]
    simp only [B'', AddEquiv.apply_symm_apply]
    rw [show lg (kummerCocycle p K L (π0 : K) h.1) = w h from rfl, hwv h]
    change ω' g h = _
    simp only [B', β, nsmul_eq_mul, ZMod.natCast_zmod_val, map_mul, hu']
    have hω'gh : ω' g h = b (π g) + b (π h) - b (π g * π h) + e * (u (π g) * v (π h)) := by
      rw [hbgh]
      ring
    rw [hω'gh]
    field_simp
    ring
  let d1B : decomposition L (.inl q) → decomposition L (.inl q) → Additive (rootsOfUnity p L) :=
    ((muModule p K L).restrict (decomposition L (.inl q))).d₁ B''
  have hd1B : inv d1B = 0 := hinv B'' hB''lc
  have hdec : ωD = e.val • X + d1B := by
    funext g h
    refine (hpt g h).trans ?_
    have htR : ∀ (k : ((muModule p K L).restrict (decomposition L (.inl q))).G)
        (a : ((muModule p K L).restrict (decomposition L (.inl q))).A), k • a = a :=
      fun k a => decomposition_smul_root hq hN k.2 a
    have hd1 : d1B g h = B'' g + B'' h - B'' (g * h) := by
      simp only [d1B]
      unfold DiscreteModule.d₁
      exact congrArg (fun t => B'' g + t - B'' (g * h)) (htR g (B'' h))
    rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hd1]
  have hsum : inv (e.val • X + d1B) = inv (e.val • X) + inv d1B := map_add inv _ _
  have hsmul : inv (e.val • X) = e.val • inv X := map_nsmul inv e.val X
  refine (congrArg inv hdec).trans ?_
  rw [hsum, hsmul, hd1B, hX, add_zero, nsmul_eq_mul, ZMod.natCast_zmod_val, he']
  ring

theorem local_invariant (hR : Algebra.RelationErrorTame) (hp2 : p ≠ 2)
    (inv : ((muModule p K L).restrict (decomposition L (.inl q))).Two →+ ZMod p)
    (hinv : ∀ b : ((muModule p K L).restrict (decomposition L (.inl q))).One,
      IsLocallyConstant b → inv (((muModule p K L).restrict (decomposition L (.inl q))).d₁ b) = 0)
    (c : (ZMod p)ˣ)
    (hnorm : ∀ (x : decomposition L (.inl q) →* Multiplicative (ZMod p)) (π : Kˣ)
      (φ : decomposition L (.inl q)), IsLocallyConstant x →
      (∀ g : decomposition L (.inl q), g.1 ∈ (primeAbove L q).inertia Gal(L/K) → x g = 1) →
      ord q π = 1 → IsFrobenius L q (primeAbove L q) φ.1 →
      inv (cupKummer p K L (.inl q) (fun g => Multiplicative.toAdd (x g)) (π : K)) =
        (c : ZMod p) * Multiplicative.toAdd (x φ))
    (hζ : IsPrimitiveRoot ζ p) (hq : (p : 𝓞 K) ∉ q.asIdeal)
    (hN : Ideal.absNorm q.asIdeal ≡ 1 [MOD p]) (τ φ : Gal(L/K))
    (hτ : IsNormalisedTame p K L ζ q τ) (hφD : φ ∈ decomposition L (.inl q))
    (hφ : IsFrobenius L q (primeAbove L q) φ) (ω : (muModule p K L).Two)
    (hω : (muModule p K L).Continuous₂ ω) (hcoc : (muModule p K L).d₂ ω = 0)
    (hinf : IsTameInflated p K L q (fun g h : decomposition L (.inl q) => ω g.1 h.1)) :
    inv (fun g h => ω g.1 h.1) =
      (c : ZMod p) * rootLog hζ (relationError φ τ (Ideal.absNorm q.asIdeal) ω) := by
  let ωa : Gal(L/K) → Gal(L/K) → Additive (rootsOfUnity p L) := ω
  have hcocD : ∀ g h k : decomposition L (.inl q),
      ωa g.1 h.1 + ωa (g.1 * h.1) k.1 = ωa h.1 k.1 + ωa g.1 (h.1 * k.1) := by
    intro g h k
    have e : (muModule p K L).d₂ ω g.1 h.1 k.1 = 0 := by rw [hcoc]; rfl
    unfold DiscreteModule.d₂ at e
    have ht : ∀ k : (muModule p K L).G, k ∈ decomposition L (.inl q) →
        ∀ a : (muModule p K L).A, k • a = a := fun k hk a => decomposition_smul_root hq hN hk a
    rw [ht g.1 g.2] at e
    have e' : ωa h.1 k.1 - ωa (g.1 * h.1) k.1 + ωa g.1 (h.1 * k.1) - ωa g.1 h.1 = 0 := e
    calc ωa g.1 h.1 + ωa (g.1 * h.1) k.1 = ωa g.1 h.1 + ωa (g.1 * h.1) k.1 +
        (ωa h.1 k.1 - ωa (g.1 * h.1) k.1 + ωa g.1 (h.1 * k.1) - ωa g.1 h.1) := by
          rw [e', add_zero]
      _ = ωa h.1 k.1 + ωa g.1 (h.1 * k.1) := by abel
  have h1 := local_invariant_of_local hR hp2 inv hinv c hnorm hζ hq hN τ φ hτ hφD hφ
    (fun g h => ωa g.1 h.1)
    (hω.comp_continuous (continuous_subtype_val.prodMap continuous_subtype_val)) hcocD hinf
  refine h1.trans ?_
  exact congrArg (fun t => (c : ZMod p) * rootLog hζ t)
    (relationError_comp (decomposition L (.inl q)).subtype _ _ _ ω).symm

end B0199.Moment.Local
