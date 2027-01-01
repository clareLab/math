module

public import B0199.Moment.Local.TameGenerator
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.LinearAlgebra.LinearIndependent.Basic

public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists NumberField IntermediateField

theorem pgroup_image_cyclic {p : ℕ} [Fact p.Prime] {G Q : Type} [Group G] [TopologicalSpace G]
    [Group Q] [Finite Q] [TopologicalSpace Q] [DiscreteTopology Q]
    (π : G →* Q) (cont : Continuous π) (hp : IsPGroup p Q) (τ : G)
    (test : ∀ χ : G →* Multiplicative (ZMod p), IsLocallyConstant χ → χ τ = 1 → ∀ g, χ g = 1)
    (g : G) : π g ∈ Subgroup.zpowers (π τ) := by
  classical
  by_contra ng
  have hR : IsPGroup p π.range := hp.to_subgroup π.range
  have : Group.IsNilpotent π.range := hR.isNilpotent
  set t : π.range := π.rangeRestrict τ with ht
  have hD : Subgroup.zpowers t ≠ ⊤ := by
    intro h
    apply ng
    have hm : π.rangeRestrict g ∈ Subgroup.zpowers t := h ▸ Subgroup.mem_top _
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hm
    refine Subgroup.mem_zpowers_iff.mpr ⟨k, ?_⟩
    have e := congrArg Subtype.val hk
    simpa [ht] using e
  obtain ⟨M, hM, hDM⟩ := (eq_top_or_exists_le_coatom (Subgroup.zpowers t)).resolve_left hD
  have hMn : M.Normal :=
    Subgroup.NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent hM
  have hMi : M.index = p := hR.isCoatom_iff_index_eq_prime.mp hM
  have hc : Nat.card (π.range ⧸ M) = p := by
    rw [← Subgroup.index_eq_card]
    exact hMi
  have hc' : Nat.card (Multiplicative (ZMod p)) = p := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let e : π.range ⧸ M ≃* Multiplicative (ZMod p) := mulEquivOfPrimeCardEq hc hc'
  let χ : G →* Multiplicative (ZMod p) :=
    e.toMonoidHom.comp ((QuotientGroup.mk' M).comp π.rangeRestrict)
  have h1 : IsLocallyConstant (fun x : G => π.rangeRestrict x) :=
    (IsLocallyConstant.iff_continuous _).mpr (cont.subtype_mk fun x => ⟨x, rfl⟩)
  have hχ : IsLocallyConstant χ := h1.comp (fun r => e (QuotientGroup.mk r))
  have hτ : χ τ = 1 := by
    change e (QuotientGroup.mk (π.rangeRestrict τ)) = 1
    rw [(QuotientGroup.eq_one_iff _).mpr (hDM (Subgroup.mem_zpowers t)), map_one]
  obtain ⟨r, hr⟩ : ∃ r : π.range, r ∉ M := by
    by_contra h
    push Not at h
    exact hM.1 (eq_top_iff.mpr fun r _ => h r)
  obtain ⟨g', rfl⟩ := π.rangeRestrict_surjective r
  have h2 := test χ hχ hτ g'
  change e (QuotientGroup.mk (π.rangeRestrict g')) = 1 at h2
  rw [map_eq_one_iff _ e.injective, QuotientGroup.eq_one_iff] at h2
  exact hr h2

theorem pow_mod_prime_root {L : Type} [Field L] {p : ℕ} {ζ : L} (hζ : IsPrimitiveRoot ζ p)
    (n : ℕ) : ζ ^ (n % p) = ζ ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n p]
  rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]

theorem subgroup_character_root (F L : Type) [Field F] [NumberField F] [Field L]
    [Algebra F L] [IsAlgClosure F L] {p : ℕ} [Fact p.Prime] (H : Subgroup Gal(L/F)) (ζ : L)
    (hζ : IsPrimitiveRoot ζ p) (fix : ∀ h : H, h.val ζ = ζ)
    (χ : H →* Multiplicative (ZMod p)) (hχ : IsLocallyConstant χ) :
    ∃ y : L, y ≠ 0 ∧ (∀ h : H, h.val (y ^ p) = y ^ p) ∧ ∀ h : H, h.val y = y ↔ χ h = 1 := by
  classical
  have hp : p.Prime := Fact.out
  by_cases triv : ∀ h, χ h = 1
  · exact ⟨1, one_ne_zero, fun h => by simp, fun h => by simp [triv h]⟩
  push Not at triv
  obtain ⟨τ, nt⟩ := triv
  set a : ZMod p := Multiplicative.toAdd (χ τ) with ha
  have a0 : a ≠ 0 := fun h => nt (by rw [← ofAdd_toAdd (χ τ), ← ha, h, ofAdd_zero])
  have op : IsOpen (χ.ker : Set H) := hχ.isOpen_fiber 1
  obtain ⟨U, ou, pre⟩ := isOpen_induced_iff.mp op
  have one : (1 : Gal(L/F)) ∈ U := by
    change (1 : H) ∈ Subtype.val ⁻¹' U
    rw [pre]
    exact χ.ker.one_mem
  obtain ⟨E, fin, nor, sub⟩ := (krullTopology_mem_nhds_one_iff_of_normal F L U).mp
    (ou.mem_nhds one)
  let π := (AlgEquiv.restrictNormalHom (F := F) (K₁ := L) E).comp H.subtype
  let J := χ.ker.map π
  have mem (g : H) : π g ∈ J ↔ χ g = 1 := by
    refine ⟨?_, fun h => ⟨g, h, rfl⟩⟩
    rintro ⟨u, hu, eq⟩
    have w : (u⁻¹ * g : H).val ∈ E.fixingSubgroup := by
      rw [← E.restrictNormalHom_ker, MonoidHom.mem_ker]
      change π (u⁻¹ * g) = 1
      rw [map_mul, map_inv, eq, inv_mul_cancel]
    have h : u⁻¹ * g ∈ (χ.ker : Set H) := by
      rw [← pre]
      exact sub w
    have h' := χ.ker.mul_mem hu h
    rwa [mul_inv_cancel_left, MonoidHom.mem_ker] at h'
  have eq (x : fixedField J) (g h : H) (e : χ g = χ h) : π g x = π h x := by
    have v := (mem (h⁻¹ * g)).mpr (by rw [map_mul, map_inv, e, inv_mul_cancel])
    rw [map_mul, map_inv] at v
    simpa using congrArg (fun y => π h y) ((mem_fixedField_iff J x).mp x.2 _ v)
  let ω : ZMod p → L := fun k => ζ ^ k.val
  have ωadd (k l : ZMod p) : ω (k + l) = ω k * ω l := by
    simp only [ω]
    rw [ZMod.val_add, pow_mod_prime_root hζ, pow_add]
  have ω0 : ω 0 = 1 := by simp [ω]
  have ωfix (h : H) (k : ZMod p) : h.val (ω k) = ω k := by
    simp only [ω, map_pow, fix h]
  have ωp (k : ZMod p) : ω k ^ p = 1 := by
    simp only [ω]
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have ω1 (k : ZMod p) : ω k = 1 ↔ k = 0 := by
    constructor
    · intro h
      have hd := (hζ.pow_eq_one_iff_dvd _).mp h
      rw [← ZMod.natCast_zmod_val k, (ZMod.natCast_eq_zero_iff _ _).mpr hd]
    · rintro rfl
      exact ω0
  let s : ZMod p → H := fun i => τ ^ i.val
  have χs (i : ZMod p) : Multiplicative.toAdd (χ (s i)) = i * a := by
    simp only [s, map_pow, toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val, ha]
  let f : ZMod p → (fixedField J →* L) := fun i =>
    { toFun := fun x => ((π (s i) x : E) : L)
      map_one' := by simp
      map_mul' := fun x y => by simp }
  have finj : Function.Injective f := by
    intro i j hij
    have hfix : (π (s j))⁻¹ * π (s i) ∈ (fixedField J).fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      have e1 := congrArg (fun φ : fixedField J →* L => φ ⟨x, hx⟩) hij
      simp only [f, MonoidHom.coe_mk, OneHom.coe_mk] at e1
      have e2 : π (s i) x = π (s j) x := Subtype.ext e1
      rw [AlgEquiv.mul_apply, e2]
      exact (π (s j)).symm_apply_apply x
    rw [fixingSubgroup_fixedField, ← map_inv, ← map_mul, mem, map_mul, map_inv,
      inv_mul_eq_one] at hfix
    have e3 := congrArg Multiplicative.toAdd hfix
    rw [χs, χs] at e3
    have e4 : (j - i) * a = 0 := by rw [sub_mul, e3, sub_self]
    have e5 := (mul_eq_zero.mp e4).resolve_right a0
    exact (sub_eq_zero.mp e5).symm
  have li := (linearIndependent_monoidHom (fixedField J) L).comp f finj
  obtain ⟨x, hx⟩ : ∃ x : fixedField J, ∑ i, ω (-i) * f i x ≠ 0 := by
    by_contra hn
    push Not at hn
    have h0 : ∑ i, ω (-i) • (⇑(f i) : fixedField J → L) = 0 := by
      funext x
      simpa using hn x
    have := Fintype.linearIndependent_iff.mp li (fun i => ω (-i)) h0 0
    rw [neg_zero, ω0] at this
    exact one_ne_zero this
  set y := ∑ i, ω (-i) * f i x with hy
  have act (h : H) (e : E) : h.val (e : L) = ((π h e : E) : L) :=
    (AlgEquiv.restrictNormalHom_apply E h.val e).symm
  have shift (h : H) (i : ZMod p) :
      h.val (f i x) = f (i + Multiplicative.toAdd (χ h) * a⁻¹) x := by
    simp only [f, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [act, ← AlgEquiv.mul_apply, ← map_mul]
    congr 1
    apply eq x
    apply Multiplicative.toAdd.injective
    rw [map_mul, toAdd_mul, χs, χs, add_mul, mul_assoc, inv_mul_cancel₀ a0, mul_one, add_comm]
  have hyh (h : H) : h.val y = ω (Multiplicative.toAdd (χ h) * a⁻¹) * y := by
    set c := Multiplicative.toAdd (χ h) * a⁻¹
    rw [hy, map_sum]
    simp only [map_mul, ωfix, shift]
    rw [Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.addRight c) _ _ fun i => by
      simp only [Equiv.coe_addRight]
      rw [show -i = c + -(i + c) by ring, ωadd]
      ring
  refine ⟨y, hx, fun h => ?_, fun h => ?_⟩
  · rw [map_pow, hyh, mul_pow, ωp, one_mul]
  · rw [hyh]
    constructor
    · intro e
      have e1 : ω (Multiplicative.toAdd (χ h) * a⁻¹) = 1 := by
        have := mul_right_cancel₀ hx (e.trans (one_mul y).symm)
        exact this
      have e2 := (ω1 _).mp e1
      have e3 := (mul_eq_zero.mp e2).resolve_right (inv_ne_zero a0)
      rw [← ofAdd_toAdd (χ h), e3, ofAdd_zero]
    · intro e
      rw [e, toAdd_one, zero_mul, ω0, one_mul]

theorem ord_mul_eq {K : Type} [Field K] [NumberField K] (q : PrimeIdeal K) (x y : Kˣ) :
    ord q (x * y) = ord q x + ord q y := by
  simp only [ord, map_mul, toAdd_mul]
  ring

theorem ord_pow_eq {K : Type} [Field K] [NumberField K] (q : PrimeIdeal K) (x : Kˣ) (n : ℕ) :
    ord q (x ^ n) = n * ord q x := by
  simp only [ord, map_pow, toAdd_pow, nsmul_eq_mul]
  ring

theorem inertia_character_trivial {F L : Type} [Field F] [NumberField F] [Field L]
    [Algebra F L] [IsAlgClosure F L] {p : ℕ} [Fact p.Prime] (q : PrimeIdeal F)
    (P : Ideal (𝓞 L)) (hq : (p : 𝓞 F) ∉ q.asIdeal) (prime : P.IsPrime)
    (lies : P.LiesOver q.asIdeal) (ζ : L) (hζ : IsPrimitiveRoot ζ p) (π : Fˣ) (yπ : L)
    (hyπ : yπ ^ p = algebraMap F L π.val) (τ : P.inertia Gal(L/F)) (hτ : τ.val yπ = ζ * yπ)
    (χ : P.inertia Gal(L/F) →* Multiplicative (ZMod p)) (hχ : IsLocallyConstant χ)
    (hχτ : χ τ = 1) (g : P.inertia Gal(L/F)) : χ g = 1 := by
  classical
  have hp : p.Prime := Fact.out
  let I := P.inertia Gal(L/F)
  have fixζ : ∀ h : I, h.val ζ = ζ := fun h =>
    inertia_fixes_root_of_unity q P hp hq prime lies ζ hζ.pow_eq_one h.val h.2
  obtain ⟨y, y0, yfix, yiff⟩ := subgroup_character_root F L I ζ hζ fixζ χ hχ
  set b := y ^ p with hb
  have b0 : b ≠ 0 := pow_ne_zero p y0
  let K := F⟮b⟯
  have : FiniteDimensional F K := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral b)
  have : NumberField K := NumberField.of_module_finite F K
  have fixK (s : I) : s.val ∈ K.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have inc : K ≤ fixedField I := by
      apply adjoin_simple_le_iff.mpr
      exact (mem_fixedField_iff I _).mpr fun t ht => yfix ⟨t, ht⟩
    exact (mem_fixedField_iff I _).mp (inc hx) _ s.property
  let q' : PrimeIdeal K := ⟨P.under (𝓞 K), inferInstance,
    Ideal.ne_bot_of_liesOver_of_ne_bot q.ne_bot _⟩
  have hq' : q'.asIdeal.LiesOver q.asIdeal := Ideal.LiesOver.tower_bot P q'.asIdeal _
  have oq : (p : 𝓞 K) ∉ q'.asIdeal := by
    rwa [Ideal.mem_of_liesOver q'.asIdeal q.asIdeal, map_natCast] at hq
  have root (d : Kˣ) (w : L) (hw : w ^ p = algebraMap K L d.val)
      (hd : (p : ℤ) ∣ ord q' d) (s : I) : s.val w = w :=
    unramified_root q' P hp oq prime ⟨rfl⟩ d hd w hw
      (K.fixingSubgroupEquiv ⟨s.val, fixK s⟩) s.property
  let π' : Kˣ := Units.map (algebraMap F K).toMonoidHom π
  have hyπ' : yπ ^ p = algebraMap K L π'.val := by
    rw [hyπ, IsScalarTower.algebraMap_apply F K L]
    rfl
  have yπ0 : yπ ≠ 0 := by
    intro e
    rw [e, zero_pow hp.ne_zero] at hyπ
    exact (map_ne_zero (algebraMap F L)).mpr π.ne_zero hyπ.symm
  have nπ : ¬ (p : ℤ) ∣ ord q' π' := by
    intro h
    have e := root π' yπ hyπ' h τ
    rw [hτ] at e
    have e2 : ζ = 1 := mul_right_cancel₀ yπ0 (e.trans (one_mul yπ).symm)
    exact hζ.ne_one hp.one_lt e2
  let b' : Kˣ := Units.mk0 ⟨b, mem_adjoin_simple_self F b⟩
    (fun e => b0 (congrArg Subtype.val e))
  have hb' : y ^ p = algebraMap K L b'.val := rfl
  by_cases hdiv : (p : ℤ) ∣ ord q' b'
  · exact (yiff g).mp (root b' y hb' hdiv g)
  exfalso
  set e₁ : ZMod p := (ord q' b' : ZMod p) with he₁
  set e₂ : ZMod p := (ord q' π' : ZMod p) with he₂
  have e₁0 : e₁ ≠ 0 := fun h => hdiv ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h)
  have e₂0 : e₂ ≠ 0 := fun h => nπ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h)
  set k := (-e₁ * e₂⁻¹).val with hk
  have hkz : (k : ZMod p) = -e₁ * e₂⁻¹ := ZMod.natCast_zmod_val _
  have hdk : (p : ℤ) ∣ ord q' (b' * π' ^ k) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    rw [ord_mul_eq, ord_pow_eq, Int.cast_add, Int.cast_mul, Int.cast_natCast, ← he₁, ← he₂,
      hkz, mul_assoc, inv_mul_cancel₀ e₂0, mul_one, add_neg_cancel]
  set z := y * yπ ^ k with hz
  have hzp : z ^ p = algebraMap K L (b' * π' ^ k).val := by
    rw [hz, mul_pow, ← pow_mul, mul_comm k p, pow_mul, hb', hyπ', Units.val_mul,
      Units.val_pow_eq_pow_val, map_mul, map_pow]
  have τz := root _ z hzp hdk τ
  have τy : τ.val y = y := (yiff τ).mpr hχτ
  rw [hz, map_mul, map_pow, τy, hτ, mul_pow] at τz
  have z0 : y * yπ ^ k ≠ 0 := mul_ne_zero y0 (pow_ne_zero k yπ0)
  have ζk : ζ ^ k = 1 := by
    have e : ζ ^ k * (y * yπ ^ k) = 1 * (y * yπ ^ k) := by
      rw [one_mul]
      calc ζ ^ k * (y * yπ ^ k) = y * (ζ ^ k * yπ ^ k) := by ring
        _ = y * yπ ^ k := τz
    exact mul_right_cancel₀ z0 e
  have hdvd := (hζ.pow_eq_one_iff_dvd k).mp ζk
  have hk0 : (k : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  rw [hkz] at hk0
  exact (mul_ne_zero (neg_ne_zero.mpr e₁0) (inv_ne_zero e₂0)) hk0

theorem inertia_image_cyclic {F L : Type} [Field F] [NumberField F] [Field L]
    [Algebra F L] [IsAlgClosure F L] {p : ℕ} [Fact p.Prime] (q : PrimeIdeal F)
    (P : Ideal (𝓞 L)) (hq : (p : 𝓞 F) ∉ q.asIdeal) (prime : P.IsPrime)
    (lies : P.LiesOver q.asIdeal) (ζ : L) (hζ : IsPrimitiveRoot ζ p) (π : Fˣ) (yπ : L)
    (hyπ : yπ ^ p = algebraMap F L π.val) (τ : P.inertia Gal(L/F)) (hτ : τ.val yπ = ζ * yπ)
    (Q : Type) [Group Q] [Finite Q] [TopologicalSpace Q] [DiscreteTopology Q]
    (ρ : P.inertia Gal(L/F) →* Q) (cont : Continuous ρ) (hQ : IsPGroup p Q)
    (g : P.inertia Gal(L/F)) : ρ g ∈ Subgroup.zpowers (ρ τ) :=
  pgroup_image_cyclic ρ cont hQ τ (fun χ hχ hχτ g =>
    inertia_character_trivial q P hq prime lies ζ hζ π yπ hyπ τ hτ χ hχ hχτ g) g

end B0199.Moment.Local
