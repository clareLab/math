module

public import B0192.Rational.Restrict
public import B0192.SkewLaurent.Transport
public import Mathlib.Tactic.Group

@[expose] public section

namespace B0192

noncomputable section

namespace SkewLaurentPolynomial

theorem eq_sum_single {E : Type*} [Ring E] {σ : RingAut E} (p : SkewLaurentPolynomial E σ) :
    ∃ S : Finset ℤ, p = ∑ n ∈ S, single (p.coeff n) n := by
  classical
  obtain ⟨lo, hi, h⟩ := exists_bounds p
  refine ⟨Finset.Icc lo hi, ext fun m => ?_⟩
  rw [coeff_sum]
  by_cases hm : m ∈ Finset.Icc lo hi
  · rw [Finset.sum_eq_single_of_mem m hm fun n _ hn => by
      rw [coeff_single, ite_eq_right hn.symm]]
    rw [coeff_single, ite_eq_left rfl]
  · rw [Finset.sum_eq_zero fun n hn => by
      rw [coeff_single, ite_eq_right fun h2 => hm (by rw [h2]; exact hn)]]
    by_contra hne
    exact hm (Finset.mem_Icc.2 (h m hne))

end SkewLaurentPolynomial

variable {U G : Type*} [Group U] [Group G] (deg : U →* G) {D : Type*} [DivisionRing D]
  (φ : U →* Dˣ)

def unitClosure (M : Subgroup G) : Subfield D :=
  Subfield.closure ((fun u => (φ u : D)) '' (M.comap deg : Set U))

theorem unit_mem_unitClosure {M : Subgroup G} {u : U} (hu : deg u ∈ M) :
    (φ u : D) ∈ unitClosure deg φ M :=
  Subfield.subset_closure ⟨u, hu, rfl⟩

theorem unitClosure_mono {M N : Subgroup G} (h : M ≤ N) :
    unitClosure deg φ M ≤ unitClosure deg φ N :=
  Subfield.closure_mono (Set.image_mono fun _ hu => h hu)

theorem value_mem_unitClosure {M : Subgroup G} (t : RationalTerm U)
    (ht : t.unitSet ⊆ M.comap deg) {d : D} (h : t.value φ = some d) :
    d ∈ unitClosure deg φ M :=
  RationalTerm.value_mem φ (unitClosure deg φ M) t
    (fun _ hu => unit_mem_unitClosure deg φ (ht hu)) h

variable {deg φ} {ε : U}

theorem exists_value_eq_zero (hε : deg ε = 1) (hφε : (φ ε : D) = -1) (M : Subgroup G) :
    ∃ t : RationalTerm U, t.unitSet ⊆ M.comap deg ∧ t.value φ = some 0 := by
  refine ⟨(RationalTerm.ofUnit 1).append (RationalTerm.ofUnit ε), ?_, ?_⟩
  · rw [RationalTerm.unitSet_append, RationalTerm.unitSet_ofUnit, RationalTerm.unitSet_ofUnit]
    exact Set.union_subset (Set.singleton_subset_iff.2 (Subgroup.one_mem _))
      (Set.singleton_subset_iff.2 (show deg ε ∈ M by rw [hε]; exact M.one_mem))
  · rw [RationalTerm.value_append, RationalTerm.value_ofUnit, RationalTerm.value_ofUnit,
      extendedAdd_some, map_one, Units.val_one, hφε, add_neg_cancel]

def representedSubfield (hε : deg ε = 1) (hφε : (φ ε : D) = -1) (M : Subgroup G) :
    Subfield D where
  carrier := {d | ∃ t : RationalTerm U, t.unitSet ⊆ M.comap deg ∧ t.value φ = some d}
  zero_mem' := exists_value_eq_zero hε hφε M
  one_mem' := ⟨RationalTerm.ofUnit 1, by
    rw [RationalTerm.unitSet_ofUnit]
    exact Set.singleton_subset_iff.2 (Subgroup.one_mem _), by
    rw [RationalTerm.value_ofUnit, map_one, Units.val_one]⟩
  add_mem' := by
    rintro a b ⟨t, ht, ha⟩ ⟨t', ht', hb⟩
    refine ⟨t.append t', ?_, ?_⟩
    · rw [RationalTerm.unitSet_append]
      exact Set.union_subset ht ht'
    · rw [RationalTerm.value_append, ha, hb, extendedAdd_some]
  mul_mem' := by
    rintro a b ⟨t, ht, ha⟩ ⟨t', ht', hb⟩
    exact ⟨t.mul t', RationalTerm.unitSet_mul_subset t t' ht ht', by
      rw [RationalTerm.value_mul, ha, hb, extendedMul_some]⟩
  neg_mem' := by
    rintro a ⟨t, ht, ha⟩
    refine ⟨(RationalTerm.ofUnit ε).mul t, RationalTerm.unitSet_mul_subset _ t ?_ ht, ?_⟩
    · rw [RationalTerm.unitSet_ofUnit]
      exact Set.singleton_subset_iff.2 (show deg ε ∈ M by rw [hε]; exact M.one_mem)
    · rw [RationalTerm.value_mul, ha, RationalTerm.value_ofUnit, hφε, extendedMul_some,
        neg_one_mul]
  inv_mem' := by
    rintro a ⟨t, ht, ha⟩
    by_cases h0 : a = 0
    · rw [h0, inv_zero]
      exact exists_value_eq_zero hε hφε M
    · exact ⟨t.star, t.unitSet_star_subset ht, by
        rw [RationalTerm.value_star, ha, extendedInv_some_of_ne h0]⟩

theorem exists_value_eq (hε : deg ε = 1) (hφε : (φ ε : D) = -1) (M : Subgroup G) {d : D}
    (hd : d ∈ unitClosure deg φ M) :
    ∃ t : RationalTerm U, t.unitSet ⊆ M.comap deg ∧ t.value φ = some d := by
  have hle : unitClosure deg φ M ≤ representedSubfield hε hφε M := by
    refine Subfield.closure_le.2 ?_
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨RationalTerm.ofUnit u, ?_, ?_⟩
    · rw [RationalTerm.unitSet_ofUnit]
      exact Set.singleton_subset_iff.2 hu
    · rw [RationalTerm.value_ofUnit]
  exact hle hd

variable (φ)

def unitConjugation (t : U) : D →+* D where
  toFun x := (φ t : D) * x * ((φ t)⁻¹ : Dˣ)
  map_one' := by rw [mul_one, Units.mul_inv]
  map_mul' x y := by simp only [mul_assoc, Units.inv_mul_cancel_left]
  map_zero' := by rw [mul_zero, zero_mul]
  map_add' x y := by rw [mul_add, add_mul]

theorem unitConjugation_apply (t : U) (x : D) :
    unitConjugation φ t x = (φ t : D) * x * ((φ t)⁻¹ : Dˣ) :=
  rfl

theorem unitConjugation_unit (t u : U) : unitConjugation φ t (φ u) = φ (t * u * t⁻¹) := by
  rw [unitConjugation_apply, map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul]

theorem unitConjugation_mul (a b : U) (x : D) :
    unitConjugation φ a (unitConjugation φ b x) = unitConjugation φ (a * b) x := by
  rw [unitConjugation_apply, unitConjugation_apply, unitConjugation_apply, map_mul, mul_inv_rev,
    Units.val_mul, Units.val_mul]
  simp only [mul_assoc]

theorem unitConjugation_one (x : D) : unitConjugation φ 1 x = x := by
  rw [unitConjugation_apply, map_one, inv_one, Units.val_one, one_mul, mul_one]

variable (deg)

theorem unitConjugation_mem {L₁ : Subgroup G} {t : U}
    (hs : ∀ h ∈ L₁, deg t * h * (deg t)⁻¹ ∈ L₁) {x : D} (hx : x ∈ unitClosure deg φ L₁) :
    unitConjugation φ t x ∈ unitClosure deg φ L₁ := by
  have hle : unitClosure deg φ L₁ ≤ (unitClosure deg φ L₁).comap (unitConjugation φ t) := by
    refine Subfield.closure_le.2 ?_
    rintro _ ⟨u, hu, rfl⟩
    rw [SetLike.mem_coe, Subfield.mem_comap, unitConjugation_unit]
    refine unit_mem_unitClosure deg φ ?_
    rw [map_mul, map_mul, map_inv]
    exact hs _ hu
  exact hle hx

theorem conj_inv_mem {L₁ : Subgroup G} {t : U} (hs : ∀ h, h ∈ L₁ ↔ deg t * h * (deg t)⁻¹ ∈ L₁)
    (h : G) (hh : h ∈ L₁) : deg t⁻¹ * h * (deg t⁻¹)⁻¹ ∈ L₁ := by
  rw [map_inv]
  refine (hs _).2 ?_
  rw [show deg t * ((deg t)⁻¹ * h * (deg t)⁻¹⁻¹) * (deg t)⁻¹ = h by group]
  exact hh

def conjugationAut {L₁ : Subgroup G} {t : U} (hs : ∀ h, h ∈ L₁ ↔ deg t * h * (deg t)⁻¹ ∈ L₁) :
    RingAut (unitClosure deg φ L₁) where
  toFun x := ⟨unitConjugation φ t x, unitConjugation_mem deg φ (fun h hh => (hs h).1 hh) x.2⟩
  invFun x := ⟨unitConjugation φ t⁻¹ x, unitConjugation_mem deg φ (conj_inv_mem deg hs) x.2⟩
  left_inv x := Subtype.ext (by
    show unitConjugation φ t⁻¹ (unitConjugation φ t x) = x
    rw [unitConjugation_mul, inv_mul_cancel, unitConjugation_one])
  right_inv x := Subtype.ext (by
    show unitConjugation φ t (unitConjugation φ t⁻¹ x) = x
    rw [unitConjugation_mul, mul_inv_cancel, unitConjugation_one])
  map_mul' x y := Subtype.ext (map_mul (unitConjugation φ t) (x : D) (y : D))
  map_add' x y := Subtype.ext (map_add (unitConjugation φ t) (x : D) (y : D))

theorem coe_conjugationAut_zpow {L₁ : Subgroup G} {t : U}
    (hs : ∀ h, h ∈ L₁ ↔ deg t * h * (deg t)⁻¹ ∈ L₁) (n : ℤ) (x : unitClosure deg φ L₁) :
    (((conjugationAut deg φ hs) ^ n) x : D) = unitConjugation φ (t ^ n) x := by
  induction n using Int.induction_on generalizing x with
  | zero =>
    rw [zpow_zero, zpow_zero, unitConjugation_one]
    rfl
  | succ n ih =>
    rw [zpow_add_one, zpow_add_one]
    change (((conjugationAut deg φ hs) ^ (n : ℤ)) (conjugationAut deg φ hs x) : D) = _
    rw [ih, ← unitConjugation_mul]
    rfl
  | pred n ih =>
    rw [zpow_sub_one, zpow_sub_one]
    change (((conjugationAut deg φ hs) ^ (-(n : ℤ))) ((conjugationAut deg φ hs).symm x) : D) = _
    rw [ih, ← unitConjugation_mul]
    rfl

def zpowOfHom (t : U) : Multiplicative ℤ →* D :=
  (Units.coeHom D).comp (φ.comp (zpowersHom U t))

theorem zpowOfHom_apply (t : U) (n : ℤ) :
    zpowOfHom φ t (.ofAdd n) = (φ (t ^ n) : D) := by
  simp [zpowOfHom]

theorem conjugationAut_commute {L₁ : Subgroup G} {t : U}
    (hs : ∀ h, h ∈ L₁ ↔ deg t * h * (deg t)⁻¹ ∈ L₁) (x : unitClosure deg φ L₁) (n : ℤ) :
    (unitClosure deg φ L₁).subtype (((conjugationAut deg φ hs) ^ n) x) *
        zpowOfHom φ t (.ofAdd n) =
      zpowOfHom φ t (.ofAdd n) * (unitClosure deg φ L₁).subtype x := by
  rw [Subfield.subtype_apply, Subfield.subtype_apply, coe_conjugationAut_zpow, zpowOfHom_apply,
    unitConjugation_apply, mul_assoc, Units.inv_mul, mul_one]

theorem exists_laurentExpansion {L L₁ : Subgroup G} {t : U}
    (hs : ∀ h, h ∈ L₁ ↔ deg t * h * (deg t)⁻¹ ∈ L₁) (hL₁ : L₁ ≤ L) (htL : deg t ∈ L)
    (hcos : ∀ l ∈ L, ∃ j : ℤ, l * deg t ^ (-j) ∈ L₁)
    (hind : ∀ (S : Finset ℤ) (c : ℤ → D), (∀ j, c j ∈ unitClosure deg φ L₁) →
      ∑ j ∈ S, c j * (φ (t ^ j) : D) = 0 → ∀ j ∈ S, c j = 0) :
    ∃ j : unitClosure deg φ L →+*
        SkewLaurentSeries (unitClosure deg φ L₁) (conjugationAut deg φ hs),
      (∀ e : unitClosure deg φ L₁,
        j ⟨e, unitClosure_mono deg φ hL₁ e.2⟩ = SkewLaurentSeries.C _ e) ∧
      j ⟨φ t, unit_mem_unitClosure deg φ htL⟩ = SkewLaurentSeries.single 1 1 := by
  classical
  set κ := SkewLaurentPolynomial.lift (unitClosure deg φ L₁).subtype (zpowOfHom φ t)
    (conjugationAut_commute deg φ hs) with hκ
  have hκs : ∀ (e : unitClosure deg φ L₁) (n : ℤ),
      κ (SkewLaurentPolynomial.single e n) = e * (φ (t ^ n) : D) := fun e n => by
    rw [hκ, SkewLaurentPolynomial.lift_single, zpowOfHom_apply, Subfield.subtype_apply]
  have hinj : Function.Injective κ := by
    refine (injective_iff_map_eq_zero κ).2 fun p hp => ?_
    obtain ⟨S, hS⟩ := SkewLaurentPolynomial.eq_sum_single p
    rw [hS, map_sum] at hp
    simp only [hκs] at hp
    have h0 := hind S (fun n => (p.coeff n : D)) (fun n => (p.coeff n).2) hp
    rw [hS]
    refine Finset.sum_eq_zero fun n hn => ?_
    have hc : p.coeff n = 0 := Subtype.ext (h0 n hn)
    rw [hc]
    exact SkewLaurentPolynomial.ext fun m => by
      rw [SkewLaurentPolynomial.coeff_single, SkewLaurentPolynomial.coeff_zero, ite_self]
  have hmem : ∀ p, κ p ∈ unitClosure deg φ L := fun p => by
    refine SkewLaurentPolynomial.induction p ?_ ?_ ?_
    · rw [map_zero]
      exact Subfield.zero_mem _
    · intro e n
      rw [hκs]
      refine Subfield.mul_mem _ (unitClosure_mono deg φ hL₁ e.2)
        (unit_mem_unitClosure deg φ ?_)
      rw [map_zpow]
      exact L.zpow_mem htL n
    · intro f g hf hg
      rw [map_add]
      exact Subfield.add_mem _ hf hg
  have hge : unitClosure deg φ L ≤ Subfield.closure (Set.range κ) := by
    refine Subfield.closure_le.2 ?_
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨j, hj⟩ := hcos _ hu
    have hj' : deg (u * t ^ (-j)) ∈ L₁ := by
      rw [map_mul, map_zpow]
      exact hj
    have hl : (φ u : D) =
        κ (SkewLaurentPolynomial.single ⟨_, unit_mem_unitClosure deg φ hj'⟩ j) := by
      rw [hκs]
      show (φ u : D) = (φ (u * t ^ (-j)) : D) * (φ (t ^ j) : D)
      rw [← Units.val_mul, ← map_mul, zpow_neg, inv_mul_cancel_right]
    change (φ u : D) ∈ _
    rw [hl]
    exact Subfield.subset_closure ⟨_, rfl⟩
  obtain ⟨j₀, hj₀⟩ := SkewLaurentPolynomial.exists_ringHom_closure
    (unitClosure deg φ L₁).subtype (zpowOfHom φ t) (conjugationAut_commute deg φ hs) hinj
  have key : ∀ p, j₀.comp (Subfield.inclusion hge) ⟨κ p, hmem p⟩ =
      SkewLaurentPolynomial.toSeries p := fun p => hj₀ p
  refine ⟨j₀.comp (Subfield.inclusion hge), fun e => ?_, ?_⟩
  · have h1 : (⟨e, unitClosure_mono deg φ hL₁ e.2⟩ : unitClosure deg φ L) =
        ⟨κ (SkewLaurentPolynomial.single e 0), hmem _⟩ :=
      Subtype.ext (by
        show (e : D) = κ (SkewLaurentPolynomial.single e 0)
        rw [hκs, zpow_zero, map_one, Units.val_one, mul_one])
    rw [h1, key, SkewLaurentPolynomial.toSeries_single, SkewLaurentSeries.C_apply]
  · have h1 : (⟨φ t, unit_mem_unitClosure deg φ htL⟩ : unitClosure deg φ L) =
        ⟨κ (SkewLaurentPolynomial.single 1 1), hmem _⟩ :=
      Subtype.ext (by
        show (φ t : D) = κ (SkewLaurentPolynomial.single 1 1)
        rw [hκs, zpow_one, OneMemClass.coe_one, one_mul])
    rw [h1, key, SkewLaurentPolynomial.toSeries_single]

end

end B0192
