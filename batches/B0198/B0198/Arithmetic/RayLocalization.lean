module

public import B0198.Arithmetic.PrincipalRay
public import B0198.Arithmetic.SupportFibers

@[expose] public section

namespace B0198.Arithmetic

open NumberField
open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K] {S : Finset (PrimeIdeal K)}

noncomputable def localUnits (S : Finset (PrimeIdeal K)) : Subgroup (LocalClasses S) :=
  (outsideParity S).ker.map (localizationHom S)

theorem mem_localUnits (hS : outsidePrincipal S) (ξ : LocalClasses S) :
    ξ ∈ localUnits S ↔ ∃ u : sUnits S, localize S (QuotientGroup.mk u.val) = ξ := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨u, rfl⟩ := (outsideParity_ker_eq hS _).mp hx
    exact ⟨u, rfl⟩
  · rintro ⟨u, rfl⟩
    exact ⟨_, (outsideParity_ker_eq hS _).mpr ⟨u, rfl⟩, rfl⟩

section

variable {G : Type*} [Group G] (U : Subgroup G)

def CosetGroup := G ⧸ U

variable [U.Normal]

instance : Group (CosetGroup U) := inferInstanceAs (Group (G ⧸ U))

def cosetHom : G →* CosetGroup U := QuotientGroup.mk' U

theorem cosetHom_eq (x y : G) : cosetHom U x = cosetHom U y ↔ x⁻¹ * y ∈ U :=
  QuotientGroup.eq

theorem cosetHom_surjective : Function.Surjective (cosetHom U) :=
  QuotientGroup.mk_surjective

end

instance localUnits_normal (S : Finset (PrimeIdeal K)) : (localUnits S).Normal where
  conj_mem x hx y := by
    have he : y * x * y⁻¹ = x := by
      exact (congrArg (· * y⁻¹) (mul_comm y x)).trans (mul_inv_cancel_right x y)
    rw [he]
    exact hx

noncomputable def localQuotient (S : Finset (PrimeIdeal K)) :
    SquareClass K →* CosetGroup (localUnits S) :=
  (cosetHom _).comp (localizationHom S)

theorem localQuotient_eq {x y : SquareClass K} (h : outsideParity S x = outsideParity S y) :
    localQuotient S x = localQuotient S y := by
  rw [localQuotient, MonoidHom.comp_apply, MonoidHom.comp_apply, cosetHom_eq]
  refine ⟨x⁻¹ * y, ?_, ?_⟩
  · change outsideParity S (x⁻¹ * y) = 1
    rw [map_mul, map_inv, h, inv_mul_cancel]
  · rw [map_mul, map_inv]

theorem outsidePrincipal.exists_generator (hS : outsidePrincipal S) (I : IntegralIdeal K) :
    ∃ x : Kˣ, ∀ p : PrimeIdeal K, p ∉ S → ord p x = multiplicity p.asIdeal I.val := by
  apply hS.exists_ord
  refine (Ideal.finite_factors (nonZeroDivisors.coe_ne_zero I)).subset ?_
  intro p hp
  by_contra hn
  exact hp (by simp only [multiplicity_eq_zero_of_not_dvd hn, Nat.cast_zero])

noncomputable def outsideGenerator (hS : outsidePrincipal S) (I : IntegralIdeal K) : Kˣ :=
  (hS.exists_generator I).choose

theorem ord_outsideGenerator (hS : outsidePrincipal S) (I : IntegralIdeal K)
    (p : PrimeIdeal K) (hp : p ∉ S) :
    ord p (outsideGenerator hS I) = multiplicity p.asIdeal I.val :=
  (hS.exists_generator I).choose_spec p hp

theorem localQuotient_of_generator (hS : outsidePrincipal S) (I : IntegralIdeal K)
    (x : Kˣ) (hx : ∀ p : PrimeIdeal K, p ∉ S → ord p x = multiplicity p.asIdeal I.val) :
    localQuotient S (QuotientGroup.mk (outsideGenerator hS I)) =
      localQuotient S (QuotientGroup.mk x) := by
  apply localQuotient_eq
  funext p
  change valuationParity p.val (QuotientGroup.mk _) = valuationParity p.val (QuotientGroup.mk _)
  rw [valuationParity_mk, valuationParity_mk, ord_outsideGenerator hS I p.val p.property,
    hx p.val p.property]

noncomputable def rayLocalization (hS : outsidePrincipal S) :
    IntegralIdeal K →* CosetGroup (localUnits S) where
  toFun I := localQuotient S (QuotientGroup.mk (outsideGenerator hS I))
  map_one' := by
    refine (localQuotient_of_generator hS 1 1 ?_).trans (by rw [QuotientGroup.mk_one, map_one])
    intro p _
    rw [Submonoid.coe_one, multiplicity_eq_zero_of_not_dvd (mt isUnit_of_dvd_one
      p.prime.not_isUnit)]
    simp [ord]
  map_mul' I J := by
    rw [← map_mul, ← QuotientGroup.mk_mul]
    apply localQuotient_of_generator
    intro p hp
    rw [Submonoid.coe_mul, multiplicity_mul p.prime
      (FiniteMultiplicity.of_prime_left p.prime (nonZeroDivisors.coe_ne_zero (I * J))),
      Nat.cast_add, ← ord_outsideGenerator hS I p hp, ← ord_outsideGenerator hS J p hp]
    simp [ord, add_comm]

theorem rayLocalization_principal (hS : outsidePrincipal S) (x : 𝓞 K) (hx : x ≠ 0)
    (hm : x - 1 ∈ rayModulus S) (hs : ∀ σ : K →+* ℝ, 0 < σ x.val) :
    rayLocalization hS (principalIdeal x hx) = 1 := by
  refine (localQuotient_of_generator hS (principalIdeal x hx)
    (Units.mk0 (algebraMap (𝓞 K) K x) (by simpa using hx))
    (fun p _ => ord_integral p x hx)).trans ?_
  exact congrArg (cosetHom (localUnits S)) (localize_principal_ray S x hx hm hs) |>.trans
    (map_one _)

theorem rayLocalization_eq (hS : outsidePrincipal S) {I J : IntegralIdeal K}
    (h : rayEquivalent (finiteModulus S) I J) : rayLocalization hS I = rayLocalization hS J := by
  obtain ⟨x, y, hx, hy, hx', hy', hs, he⟩ := h
  have he' : principalIdeal x hx * I = principalIdeal y hy * J := Subtype.ext he
  have h' := congrArg (rayLocalization hS) he'
  rwa [map_mul, map_mul, rayLocalization_principal hS x hx hx' (fun σ => (hs σ).1),
    rayLocalization_principal hS y hy hy' (fun σ => (hs σ).2), one_mul, one_mul] at h'

end B0198.Arithmetic
