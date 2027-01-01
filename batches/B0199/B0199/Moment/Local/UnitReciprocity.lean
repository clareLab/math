module

public import B0199.Moment.Local.KummerUnits

@[expose] public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic NumberField B0199.Moment
open scoped Pointwise ComplexConjugate

variable {p : ℕ} [Fact p.Prime] {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L]
  [IsAlgClosure K L]

omit [Fact p.Prime] in
theorem root_nsmul_eq_zero (a : Additive (rootsOfUnity p L)) : p • a = 0 := by
  apply Additive.toMul.injective
  rw [toMul_nsmul, toMul_zero]
  exact Subtype.ext (Units.ext (by
    rw [Subgroup.coe_pow, Units.val_pow_eq_pow_val]
    exact congrArg Units.val (Additive.toMul a).2))

noncomputable def cupCocycle (x : Gal(L/K) → ZMod p) (y : K) : (muModule p K L).Two :=
  fun g h => (x g).val • kummerCocycle p K L y h

omit [Fact p.Prime] in
theorem cupCocycle_restrict (x : Gal(L/K) → ZMod p) (y : K) (v : B0198.Arithmetic.Place K) :
    (fun g h : decomposition L v => cupCocycle x y g.1 h.1) =
      cupKummer p K L v (fun g => x g.1) y := rfl

theorem cupKummer_mul (hμ : RootsFixed p K L) (v : B0198.Arithmetic.Place K)
    (x : decomposition L v → ZMod p) {y π : K} (hy : y ≠ 0) (hπ : π ≠ 0) :
    cupKummer p K L v x (y * π) = cupKummer p K L v x y + cupKummer p K L v x π := by
  funext (g : decomposition L v) (h : decomposition L v)
  change (x g).val • kummerCocycle p K L (y * π) h.1 =
    (x g).val • kummerCocycle p K L y h.1 + (x g).val • kummerCocycle p K L π h.1
  rw [kummerCocycle_mul_left hμ hy hπ, nsmul_add]

omit [NumberField K] in
theorem cupCocycle_d₂ (hμ : RootsFixed p K L) {x : Gal(L/K) → ZMod p}
    (hx : ∀ g h, x (g * h) = x g + x h) {y : K} (hy : y ≠ 0) :
    (muModule p K L).d₂ (cupCocycle x y) = 0 := by
  funext (g : Gal(L/K)) (h : Gal(L/K)) (k : Gal(L/K))
  have triv : ∀ a : Additive (rootsOfUnity p L), g • a = a := by
    intro a
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    rw [muAction_val]
    apply hμ
    rw [← Units.val_pow_eq_pow_val, (Additive.toMul a).2, Units.val_one]
  change g • ((x h).val • kummerCocycle p K L y k) - (x (g * h)).val • kummerCocycle p K L y k +
      (x g).val • kummerCocycle p K L y (h * k) - (x g).val • kummerCocycle p K L y h = 0
  rw [triv, hx, val_nsmul_add root_nsmul_eq_zero, kummerCocycle_mul_right hμ hy, nsmul_add]
  abel

omit [NumberField K] in
theorem cupCocycle_continuous (hμ : RootsFixed p K L) {x : Gal(L/K) → ZMod p}
    (hx : IsLocallyConstant x) {y : K} (hy : y ≠ 0) :
    (muModule p K L).Continuous₂ (cupCocycle x y) := by
  unfold DiscreteModule.Continuous₂
  have h := (hx.comp_continuous continuous_fst).prodMk
    ((kummerCocycle_locallyConstant hμ hy).comp_continuous continuous_snd)
  exact h.comp fun z => z.1.val • z.2

theorem inv_cupKummer_unit (hμ : RootsFixed p K L)
    (inv : ∀ v : B0198.Arithmetic.Place K,
      ((muModule p K L).restrict (decomposition L v)).Two →+ ZMod p)
    (c : ZMod p)
    (hc : ∀ (q : PrimeIdeal K) (x : decomposition L (.inl q) →* Multiplicative (ZMod p)) (π : Kˣ)
      (φ : decomposition L (.inl q)),
      (p : 𝓞 K) ∉ q.asIdeal → Ideal.absNorm q.asIdeal ≡ 1 [MOD p] → IsLocallyConstant x →
      (∀ g : decomposition L (.inl q), g.1 ∈ (primeAbove L q).inertia Gal(L/K) → x g = 1) →
      ord q π = 1 → IsFrobenius L q (primeAbove L q) φ.1 →
      inv (.inl q) (cupKummer p K L (.inl q) (fun g => Multiplicative.toAdd (x g)) (π : K)) =
        c * Multiplicative.toAdd (x φ))
    (r : PrimeIdeal K) (hr : (p : 𝓞 K) ∉ r.asIdeal) (hN : Ideal.absNorm r.asIdeal ≡ 1 [MOD p])
    (x : decomposition L (.inl r) →* Multiplicative (ZMod p)) (hx : IsLocallyConstant x)
    (hxI : ∀ g : decomposition L (.inl r), g.1 ∈ (primeAbove L r).inertia Gal(L/K) → x g = 1)
    (y : Kˣ) (hy : ord r y = 0) :
    inv (.inl r) (cupKummer p K L (.inl r) (fun g => Multiplicative.toAdd (x g)) (y : K)) = 0 := by
  obtain ⟨π, -, hπ, -⟩ := exists_uniformiser_root (L := L) r (Fact.out : p.Prime).pos
  have over := B0198.RamifiedCharacters.primeAbove_spec (L := L) r
  obtain ⟨φ, hφ⟩ := B0198.RamifiedCharacters.absolute_frobenius K L r _ over.1 over.2
  have hφD : φ ∈ decomposition L (.inl r) :=
    B0198.RamifiedCharacters.frobenius_mem_stabilizer r _ over.1 over.2 φ hφ
  have e1 := hc r x π ⟨φ, hφD⟩ hr hN hx hxI hπ hφ
  have hyπ : ord r (y * π) = 1 := by rw [ord_mul_eq, hy, hπ, zero_add]
  have e2 := hc r x (y * π) ⟨φ, hφD⟩ hr hN hx hxI hyπ hφ
  rw [Units.val_mul, cupKummer_mul hμ _ _ y.ne_zero π.ne_zero, map_add, e1] at e2
  exact add_eq_right.mp e2

end B0199.Moment.Local
