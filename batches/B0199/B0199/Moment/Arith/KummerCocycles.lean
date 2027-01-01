module

public import B0199.Moment.Arith.SupportPrimes
public import B0199.Moment.Arith.InertiaCharacters

@[expose] public section

noncomputable section

namespace B0199.Moment.Arith

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField

variable (p : ℕ) [Fact p.Prime] {K L : Type} [Field K] [Field L] [Algebra K L]

omit [Fact p.Prime] in
theorem kummerCocycle_mul_root (hμ : ∀ y : L, y ^ p = 1 → ∀ g : Gal(L/K), g y = y) {π : K}
    {r : L} (hr : r ^ p = algebraMap K L π) (hr0 : r ≠ 0) (g : Gal(L/K)) :
    (((kummerCocycle p K L π g).toMul : Lˣ) : L) * r = g r := by
  have hπ : algebraMap K L π ≠ 0 := by
    rw [← hr]
    exact pow_ne_zero _ hr0
  have hgr : g r ≠ 0 := (map_ne_zero g).mpr hr0
  have hspec : ∃ a : Additive (rootsOfUnity p L), ∃ r' : L, r' ^ p = algebraMap K L π ∧
      r' ≠ 0 ∧ g r' = ((a.toMul : Lˣ) : L) * r' := by
    refine ⟨Additive.ofMul ⟨Units.mk0 (g r / r) (div_ne_zero hgr hr0), ?_⟩, r, hr, hr0, ?_⟩
    · rw [mem_rootsOfUnity', Units.val_mk0, div_pow, ← map_pow, hr, AlgEquiv.commutes,
        div_self hπ]
    · change g r = g r / r * r
      rw [div_mul_cancel₀ _ hr0]
  obtain ⟨r', hr', hr0', hg⟩ : ∃ r' : L, r' ^ p = algebraMap K L π ∧ r' ≠ 0 ∧
      g r' = (((kummerCocycle p K L π g).toMul : Lˣ) : L) * r' := Classical.epsilon_spec hspec
  set η := r' / r with hη
  have hηp : η ^ p = 1 := by
    rw [hη, div_pow, hr', hr, div_self hπ]
  have hη0 : η ≠ 0 := div_ne_zero hr0' hr0
  have hr'' : r' = η * r := by
    rw [hη, div_mul_cancel₀ _ hr0]
  have hgη : g η = η := hμ η hηp g
  rw [hr'', map_mul, hgη] at hg
  have h2 : η * (g r) = η * ((((kummerCocycle p K L π g).toMul : Lˣ) : L) * r) := by
    rw [hg]
    ring
  exact (mul_left_cancel₀ hη0 h2).symm

theorem kummerCocycle_mul (hμ : ∀ y : L, y ^ p = 1 → ∀ g : Gal(L/K), g y = y) {π : K}
    (hπ : π ≠ 0) [IsAlgClosed L] (g h : Gal(L/K)) :
    kummerCocycle p K L π (g * h) = kummerCocycle p K L π g + kummerCocycle p K L π h := by
  have hp0 := (Fact.out : p.Prime).pos
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K L π) hp0
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [zero_pow hp0.ne', eq_comm, map_eq_zero_iff _ (algebraMap K L).injective] at hr
    exact hπ hr
  have e1 := kummerCocycle_mul_root p hμ hr hr0 (g * h)
  have e2 := kummerCocycle_mul_root p hμ hr hr0 h
  have e3 := kummerCocycle_mul_root p hμ hr hr0 g
  have hκh : (((kummerCocycle p K L π h).toMul : Lˣ) : L) ^ p = 1 := by
    have := ((kummerCocycle p K L π h).toMul).2
    rw [mem_rootsOfUnity'] at this
    exact this
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Units.ext
  apply mul_right_cancel₀ hr0
  rw [toMul_add, Subgroup.coe_mul, Units.val_mul, e1, AlgEquiv.mul_apply, ← e2, map_mul,
    hμ _ hκh g, ← e3]
  ring

omit [Fact p.Prime] in
theorem kummerCocycle_mul_elem (hμ : ∀ y : L, y ^ p = 1 → ∀ g : Gal(L/K), g y = y) {π π' : K}
    {r r' : L} (hr : r ^ p = algebraMap K L π) (hr0 : r ≠ 0) (hr' : r' ^ p = algebraMap K L π')
    (hr0' : r' ≠ 0) (g : Gal(L/K)) :
    kummerCocycle p K L (π * π') g = kummerCocycle p K L π g + kummerCocycle p K L π' g := by
  have hrr : (r * r') ^ p = algebraMap K L (π * π') := by rw [mul_pow, hr, hr', map_mul]
  have e1 := kummerCocycle_mul_root p hμ hrr (mul_ne_zero hr0 hr0') g
  have e2 := kummerCocycle_mul_root p hμ hr hr0 g
  have e3 := kummerCocycle_mul_root p hμ hr' hr0' g
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Units.ext
  apply mul_right_cancel₀ (mul_ne_zero hr0 hr0')
  rw [toMul_add, Subgroup.coe_mul, Units.val_mul, e1, map_mul, ← e2, ← e3]
  ring

omit [Fact p.Prime] in
theorem kummerCocycle_eq_zero_iff (hμ : ∀ y : L, y ^ p = 1 → ∀ g : Gal(L/K), g y = y)
    {π : K} {r : L} (hr : r ^ p = algebraMap K L π) (hr0 : r ≠ 0) (g : Gal(L/K)) :
    kummerCocycle p K L π g = 0 ↔ g r = r := by
  have e := kummerCocycle_mul_root p hμ hr hr0 g
  constructor
  · intro h
    rw [h] at e
    rw [← e]
    simp
  · intro h
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    apply mul_right_cancel₀ hr0
    rw [e, h]
    simp

omit [Fact p.Prime] in
theorem nsmul_rootsOfUnity_eq_zero (m : Additive (rootsOfUnity p L)) : p • m = 0 := by
  apply Additive.toMul.injective
  have h := m.toMul.2
  rw [mem_rootsOfUnity] at h
  rw [toMul_nsmul, toMul_zero]
  exact Subtype.ext h

omit [Fact p.Prime] in
theorem nsmul_mod_rootsOfUnity (m : Additive (rootsOfUnity p L)) (n : ℕ) :
    (n % p) • m = n • m := by
  conv_rhs => rw [← Nat.mod_add_div n p]
  rw [add_nsmul, mul_nsmul, nsmul_rootsOfUnity_eq_zero, nsmul_zero, add_zero]

theorem val_add_nsmul (m : Additive (rootsOfUnity p L)) (a b : ZMod p) :
    (a + b).val • m = a.val • m + b.val • m := by
  rw [ZMod.val_add, nsmul_mod_rootsOfUnity, add_nsmul]

omit [Fact p.Prime] in
theorem muAction_trivial (hμ : ∀ y : L, y ^ p = 1 → ∀ g : Gal(L/K), g y = y) (g : Gal(L/K))
    (a : Additive (rootsOfUnity p L)) : muAction p K L g a = a := by
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Units.ext
  have h := a.toMul.2
  rw [mem_rootsOfUnity'] at h
  exact hμ _ h g

theorem cup_kummer_cocycle [Algebra.IsAlgebraic K L] [IsAlgClosed L]
    (hμ : ∀ y : L, y ^ p = 1 → ∀ g : Gal(L/K), g y = y) {π : K} (hπ : π ≠ 0)
    (ψ : Gal(L/K) →* Multiplicative (ZMod p)) :
    (muModule p K L).d₂ (fun g h => (Multiplicative.toAdd (ψ g)).val • kummerCocycle p K L π h) =
      0 := by
  have key : ∀ g h k : Gal(L/K),
      (Multiplicative.toAdd (ψ h)).val • kummerCocycle p K L π k -
        (Multiplicative.toAdd (ψ (g * h))).val • kummerCocycle p K L π k +
        (Multiplicative.toAdd (ψ g)).val • kummerCocycle p K L π (h * k) -
        (Multiplicative.toAdd (ψ g)).val • kummerCocycle p K L π h = 0 := by
    intro g h k
    rw [kummerCocycle_mul p hμ hπ h k, map_mul, toAdd_mul, val_add_nsmul, nsmul_add]
    abel
  funext g h k
  have e := key g h k
  rw [← muAction_trivial p hμ g ((Multiplicative.toAdd (ψ h)).val • kummerCocycle p K L π k)]
    at e
  exact e

section Tame

variable {T M : Type} [Field T] [NumberField T] [Field M] [Algebra T M] [IsAlgClosure T M]

theorem cupKummer_mul (hμ : ∀ y : M, y ^ p = 1 → ∀ g : Gal(M/T), g y = y) (v : Place T)
    (a : decomposition M v → ZMod p) (π π' : Tˣ) :
    cupKummer p T M v a ((π * π' : Tˣ) : T) =
      cupKummer p T M v a (π : T) + cupKummer p T M v a (π' : T) := by
  have : IsAlgClosed M := IsAlgClosure.isAlgClosed T
  have hp0 := (Fact.out : p.Prime).pos
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap T M π) hp0
  obtain ⟨r', hr'⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap T M π') hp0
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [zero_pow hp0.ne', eq_comm, map_eq_zero_iff _ (algebraMap T M).injective] at hr
    exact π.ne_zero hr
  have hr0' : r' ≠ 0 := by
    rintro rfl
    rw [zero_pow hp0.ne', eq_comm, map_eq_zero_iff _ (algebraMap T M).injective] at hr'
    exact π'.ne_zero hr'
  funext g h
  show (a g).val • kummerCocycle p T M ((π : T) * π') h.1 =
    (a g).val • kummerCocycle p T M π h.1 + (a g).val • kummerCocycle p T M π' h.1
  rw [kummerCocycle_mul_elem p hμ hr hr0 hr' hr0' h.1, nsmul_add]

theorem inv_cupKummer_eq (hμ : ∀ y : M, y ^ p = 1 → ∀ g : Gal(M/T), g y = y) (w : PrimeIdeal T)
    (inv : ((muModule p T M).restrict (decomposition M (.inl w))).Two →+ ZMod p)
    (a : decomposition M (.inl w) → ZMod p) (e : ZMod p)
    (htame : ∀ π : Tˣ, ord w π = 1 → inv (cupKummer p T M (.inl w) a (π : T)) = e) :
    ∀ (k : ℕ) (u : Tˣ), ord w u = k → inv (cupKummer p T M (.inl w) a (u : T)) = k * e := by
  obtain ⟨π, hπ⟩ := exists_ord_eq_one (F := T) w
  have hstep : ∀ y : Tˣ, inv (cupKummer p T M (.inl w) a ((π * y : Tˣ) : T)) =
      e + inv (cupKummer p T M (.inl w) a (y : T)) := by
    intro y
    rw [cupKummer_mul p hμ, map_add, htame π hπ]
  intro k
  induction k with
  | zero =>
    intro u hu
    have h1 := hstep u
    rw [htame (π * u) (by rw [ord_mul', hπ, hu]; norm_num)] at h1
    rw [Nat.cast_zero, zero_mul]
    linear_combination -h1
  | succ k ih =>
    intro u hu
    have hu' : u = π * (π⁻¹ * u) := by group
    have hk : ord w (π⁻¹ * u) = k := by
      have h := ord_mul' w π (π⁻¹ * u)
      rw [← hu', hu, hπ] at h
      push_cast at h
      linarith
    rw [hu', hstep, ih _ hk]
    push_cast
    ring

end Tame

end B0199.Moment.Arith
