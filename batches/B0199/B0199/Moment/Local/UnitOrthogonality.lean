module

public import B0199.Moment.Local.UnitInjectivity

@[expose] public section

noncomputable section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic NumberField B0199.Moment
open Polynomial
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] [NeZero p] {K L : Type} [Field K] [NumberField K] [Field L]
  [Algebra K L] [IsAlgClosure K L]

def kummerHom (hμ : RootsFixed p K L) {ζ : Lˣ} (hζ : IsPrimitiveRoot ζ p) {u : K} (hu : u ≠ 0)
    (v : B0198.Arithmetic.Place K) : decomposition L v →* Multiplicative (ZMod p) where
  toFun g := Multiplicative.ofAdd (rootLog hζ (kummerCocycle p K L u g.1))
  map_one' := by
    have e := kummerCocycle_mul_right hμ hu (1 : Gal(L/K)) 1
    rw [mul_one, left_eq_add] at e
    change Multiplicative.ofAdd (rootLog hζ (kummerCocycle p K L u 1)) = 1
    rw [e, map_zero, ofAdd_zero]
  map_mul' g h := by
    change Multiplicative.ofAdd (rootLog hζ (kummerCocycle p K L u (g.1 * h.1))) = _
    rw [kummerCocycle_mul_right hμ hu, map_add, ofAdd_add]

section Reciprocity

variable (hμ : RootsFixed p K L) {ζ : Lˣ} (hζ : IsPrimitiveRoot ζ p)
  (inv : ∀ v : B0198.Arithmetic.Place K,
    ((muModule p K L).restrict (decomposition L v)).Two →+ ZMod p)

theorem kummerHom_locallyConstant {u : K} (hu : u ≠ 0) (v : B0198.Arithmetic.Place K) :
    IsLocallyConstant (kummerHom hμ hζ hu v) :=
  ((kummerCocycle_locallyConstant hμ hu).comp_continuous continuous_subtype_val).comp _

theorem kummerHom_inertia {u : Kˣ} {w : PrimeIdeal K} (hw : (p : 𝓞 K) ∉ w.asIdeal)
    (hu : ord w u = 0) (g : decomposition L (.inl w))
    (hg : g.1 ∈ (primeAbove L w).inertia Gal(L/K)) : kummerHom hμ hζ u.ne_zero (.inl w) g = 1 := by
  have over := B0198.RamifiedCharacters.primeAbove_spec (L := L) w
  change Multiplicative.ofAdd (rootLog hζ (kummerCocycle p K L u.val g.1)) = 1
  rw [kummerCocycle_unramified hμ hw hu _ over.1 over.2 hg, map_zero, ofAdd_zero]

theorem restrict_cupCocycle (u y : K) (hu : u ≠ 0) (v : B0198.Arithmetic.Place K) :
    (fun g h : decomposition L v =>
      cupCocycle (fun g => rootLog hζ (kummerCocycle p K L u g)) y g.1 h.1) =
      cupKummer p K L v (fun g => Multiplicative.toAdd (kummerHom hμ hζ hu v g)) y := rfl

variable {ζK : K} (hζK : IsPrimitiveRoot ζK p) (hp2 : p ≠ 2)
  (h1 : ∀ v (b : ((muModule p K L).restrict (decomposition L v)).One), IsLocallyConstant b →
      inv v (((muModule p K L).restrict (decomposition L v)).d₁ b) = 0)
  (h2 : ∀ ω : (muModule p K L).Two, (muModule p K L).Continuous₂ ω →
      (muModule p K L).d₂ ω = 0 →
      {v | inv v (fun g h => ω g.1 h.1) ≠ 0}.Finite ∧
        ∑ᶠ v, inv v (fun g h => ω g.1 h.1) = 0)
  (c : ZMod p)
  (hc : ∀ (q : PrimeIdeal K) (x : decomposition L (.inl q) →* Multiplicative (ZMod p)) (π : Kˣ)
      (φ : decomposition L (.inl q)),
      (p : 𝓞 K) ∉ q.asIdeal → Ideal.absNorm q.asIdeal ≡ 1 [MOD p] → IsLocallyConstant x →
      (∀ g : decomposition L (.inl q), g.1 ∈ (primeAbove L q).inertia Gal(L/K) → x g = 1) →
      ord q π = 1 → IsFrobenius L q (primeAbove L q) φ.1 →
      inv (.inl q) (cupKummer p K L (.inl q) (fun g => Multiplicative.toAdd (x g)) (π : K)) =
        c * Multiplicative.toAdd (x φ))
  (S : Finset (PrimeIdeal K)) (hpS : ∀ r : PrimeIdeal K, (p : 𝓞 K) ∈ r.asIdeal → r ∈ S)

open scoped Classical in
include hμ hζ hζK hp2 h1 h2 hc hpS in
theorem reciprocity_sum {u : Kˣ} (huS : u ∈ sUnits S) {y : Kˣ} (T : Finset (PrimeIdeal K))
    (hy : ∀ r : PrimeIdeal K, r ∉ S → r ∉ T → ord r y = 0) :
    ∑ w ∈ S ∪ T, inv (.inl w) (cupKummer p K L (.inl w)
      (fun g => Multiplicative.toAdd (kummerHom hμ hζ u.ne_zero (.inl w) g)) y.val) = 0 := by
  classical
  set x : Gal(L/K) → ZMod p := fun g => rootLog hζ (kummerCocycle p K L u.val g)
  have hx : ∀ g h, x (g * h) = x g + x h := fun g h => by
    simp only [x]
    rw [kummerCocycle_mul_right hμ u.ne_zero, map_add]
  have hxl : IsLocallyConstant x := (kummerCocycle_locallyConstant hμ u.ne_zero).comp _
  obtain ⟨-, hsum⟩ := h2 (cupCocycle x y.val) (cupCocycle_continuous hμ hxl y.ne_zero)
    (cupCocycle_d₂ hμ hx y.ne_zero)
  have hsupp : Function.support (fun v => inv v (fun g h => cupCocycle x y.val g.1 h.1)) ⊆
      ((S ∪ T).image Sum.inl : Finset (B0198.Arithmetic.Place K)) := by
    intro v hv
    rcases v with w | w
    · by_contra hn
      apply hv
      have hw : w ∉ S ∪ T := fun h => hn (Finset.mem_image_of_mem _ h)
      have hwS : w ∉ S := fun h => hw (Finset.mem_union_left _ h)
      have hwT : w ∉ T := fun h => hw (Finset.mem_union_right _ h)
      have hpw : (p : 𝓞 K) ∉ w.asIdeal := fun h => hwS (hpS w h)
      have huw : ord w u = 0 := (mem_sUnits S u).mp huS w hwS
      exact inv_cupKummer_unit hμ inv c hc w hpw (absNorm_modEq_one hζK w hpw)
        (kummerHom hμ hζ u.ne_zero (.inl w)) (kummerHom_locallyConstant hμ hζ u.ne_zero _)
        (kummerHom_inertia hμ hζ hpw huw) y (hy w hwS hwT)
    · exact absurd (inv_infinite_eq_zero inv h1 hζK hp2 w _) hv
  rw [finsum_eq_sum_of_support_subset _ hsupp,
    Finset.sum_image (fun a _ b _ h => Sum.inl_injective h)] at hsum
  exact hsum

theorem cupKummer_kummerHom_eq_zero {u : Kˣ} {w : PrimeIdeal K}
    (hloc : ∀ σ ∈ decomposition L (.inl w), kummerCocycle p K L u.val σ = 0) (y : K) :
    cupKummer p K L (.inl w)
      (fun g => Multiplicative.toAdd (kummerHom hμ hζ u.ne_zero (.inl w) g)) y = 0 := by
  funext (g : decomposition L (.inl w)) (h : decomposition L (.inl w))
  change (rootLog hζ (kummerCocycle p K L u.val g.1)).val • kummerCocycle p K L y h.1 = 0
  rw [hloc g.1 g.2, map_zero, ZMod.val_zero, zero_nsmul]

open scoped Classical in
include hμ hζ hζK hp2 h1 h2 hc hpS in
theorem kummer_trivial_outside (hc0 : c ≠ 0) {u : Kˣ} (huS : u ∈ sUnits S)
    (hloc : ∀ w ∈ S, ∀ σ ∈ decomposition L (.inl w), kummerCocycle p K L u.val σ = 0)
    {𝔓 : PrimeIdeal K} (h𝔓 : 𝔓 ∉ S) {y : Kˣ}
    (hy : ∀ r : PrimeIdeal K, r ∉ S → ord r y = if r = 𝔓 then 1 else 0) :
    ∀ σ ∈ decomposition L (.inl 𝔓), kummerCocycle p K L u.val σ = 0 := by
  have over := B0198.RamifiedCharacters.primeAbove_spec (L := L) 𝔓
  obtain ⟨φ, hφ⟩ := B0198.RamifiedCharacters.absolute_frobenius K L 𝔓 _ over.1 over.2
  have hφD : φ ∈ decomposition L (.inl 𝔓) :=
    B0198.RamifiedCharacters.frobenius_mem_stabilizer 𝔓 _ over.1 over.2 φ hφ
  have hp𝔓 : (p : 𝓞 K) ∉ 𝔓.asIdeal := fun h => h𝔓 (hpS 𝔓 h)
  have hu𝔓 : ord 𝔓 u = 0 := (mem_sUnits S u).mp huS 𝔓 h𝔓
  have hsum := reciprocity_sum hμ hζ inv hζK hp2 h1 h2 c hc S hpS huS {𝔓}
    (fun r hrS hrT => by
      rw [hy r hrS, ite_eq_right_iff.mpr (fun h => absurd h (by simpa using hrT))])
  rw [Finset.sum_union (Finset.disjoint_singleton_right.mpr h𝔓), Finset.sum_singleton] at hsum
  have hzero : ∑ w ∈ S, inv (.inl w) (cupKummer p K L (.inl w)
      (fun g => Multiplicative.toAdd (kummerHom hμ hζ u.ne_zero (.inl w) g)) y.val) = 0 :=
    Finset.sum_eq_zero fun w hw =>
      (congrArg (inv (.inl w)) (cupKummer_kummerHom_eq_zero hμ hζ (hloc w hw) y.val)).trans
        (map_zero _)
  rw [hzero, zero_add, hc 𝔓 (kummerHom hμ hζ u.ne_zero (.inl 𝔓)) y ⟨φ, hφD⟩ hp𝔓
    (absNorm_modEq_one hζK 𝔓 hp𝔓) (kummerHom_locallyConstant hμ hζ u.ne_zero _)
    (kummerHom_inertia hμ hζ hp𝔓 hu𝔓) (by rw [hy 𝔓 h𝔓]; simp) hφ] at hsum
  have hx : rootLog hζ (kummerCocycle p K L u.val φ) = 0 :=
    (mul_eq_zero.mp hsum).resolve_left hc0
  exact kummer_vanishes_on_decomposition hμ hp𝔓 hu𝔓 φ hφ ((rootLog hζ).map_eq_zero_iff.mp hx)

include hμ hζ hζK hp2 h1 h2 hc hpS in
theorem pth_power_of_locallyTrivial (hc0 : c ≠ 0) (hcl : outsidePrincipal S) {u : Kˣ}
    (huS : u ∈ sUnits S)
    (hloc : ∀ w ∈ S, ∀ σ ∈ decomposition L (.inl w), kummerCocycle p K L u.val σ = 0) :
    ∃ b : K, b ^ p = u.val := by
  by_contra hnot
  push Not at hnot
  have hp : p.Prime := Fact.out
  have H : Irreducible (X ^ p - C u.val) := irreducible_X_pow_sub_C_of_prime hp hnot
  have : IsSplittingField K (kummerField p L u.val) (X ^ p - C u.val) :=
    kummerField_splitting u.val
  have hζne : (primitiveRoots p K).Nonempty := ⟨ζK, (mem_primitiveRoots hp.pos).mpr hζK⟩
  have : IsGalois K (kummerField p L u.val) :=
    isGalois_of_isSplittingField_X_pow_sub_C hζne H (kummerField p L u.val)
  have : FiniteDimensional K (kummerField p L u.val) :=
    IsSplittingField.finiteDimensional (kummerField p L u.val) (X ^ p - C u.val)
  have hfin : Module.finrank K (kummerField p L u.val) = p :=
    finrank_of_isSplittingField_X_pow_sub_C hζne H (kummerField p L u.val)
  have : NumberField (kummerField p L u.val) := NumberField.of_module_finite K _
  obtain ⟨r, hr⟩ := exists_root (p := p) (L := L) u.val
  have hrE := root_mem_kummerField (p := p) hr
  apply false_of_split (kummerField p L u.val) (by rw [hfin]; exact hp.two_le) S
  intro 𝔓 h𝔓
  obtain ⟨y, hy⟩ := hcl 𝔓 h𝔓
  exact splitsCompletely_of_decomposition hμ hζ hnot _ hfin hr hrE
    (kummer_trivial_outside hμ hζ inv hζK hp2 h1 h2 c hc S hpS hc0 huS hloc h𝔓 hy)

end Reciprocity

end B0199.Moment.Local
