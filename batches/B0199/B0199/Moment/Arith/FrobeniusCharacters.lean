module

public import B0199.Moment.Arith.LocalRoots
public import B0199.Moment.Arith.AllowedPrimes

@[expose] public section

noncomputable section

namespace B0199.Moment.Arith

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField IntermediateField WithZero
  IsDedekindDomain.HeightOneSpectrum
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {T L : Type} [Field T] [NumberField T] [Field L] [Algebra T L]

omit [Fact p.Prime] [NumberField T] in
theorem coe_algebraMap_ringOfIntegers (a : 𝓞 T) :
    ((algebraMap (𝓞 T) (𝓞 L) a : 𝓞 L) : L) = algebraMap T L (algebraMap (𝓞 T) T a) := by
  change algebraMap (𝓞 L) L (algebraMap (𝓞 T) (𝓞 L) a) = _
  rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (𝓞 T) T L]

variable [IsAlgClosure T L]

omit [Fact p.Prime] in
theorem frobenius_fixed_congr (w : PrimeIdeal T) (φ : Gal(L/T))
    (hφ : IsFrobenius L w (primeAbove L w) φ) (c : 𝓞 L) (hc : φ • c = c) :
    ∀ g ∈ decomposition L (.inl w), g • c - c ∈ primeAbove L w := by
  classical
  obtain ⟨hP, hlies⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := L) w
  have hwm := w.isMaximal
  have hPmax : (primeAbove L w).IsMaximal :=
    Ideal.IsMaximal.of_liesOver_isMaximal (primeAbove L w) w.asIdeal
  let := Ideal.Quotient.field (primeAbove L w)
  let := Ideal.Quotient.field w.asIdeal
  have : Finite (𝓞 T ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  let := Fintype.ofFinite (𝓞 T ⧸ w.asIdeal)
  have hN : Ideal.Quotient.mk (primeAbove L w) c ^ Fintype.card (𝓞 T ⧸ w.asIdeal) =
      Ideal.Quotient.mk (primeAbove L w) c := by
    rw [← map_pow, ← Nat.card_eq_fintype_card]
    have h := hφ c
    rw [hc] at h
    exact (Ideal.Quotient.eq.mpr h).symm
  obtain ⟨t0, ht0⟩ := mem_range_of_pow_card_eq (k := 𝓞 T ⧸ w.asIdeal) _ hN
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t0
  have hct : c - algebraMap (𝓞 T) (𝓞 L) t ∈ primeAbove L w := by
    rw [← Ideal.Quotient.eq, ← ht0]
    rfl
  intro g hg
  have hgP : g • primeAbove L w = primeAbove L w := MulAction.mem_stabilizer_iff.mp hg
  have h1 : g • (c - algebraMap (𝓞 T) (𝓞 L) t) ∈ primeAbove L w := by
    rw [← hgP, Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_smul_smul]
    exact hct
  have hgt : g • algebraMap (𝓞 T) (𝓞 L) t = algebraMap (𝓞 T) (𝓞 L) t := by
    apply RingOfIntegers.ext
    change g ((algebraMap (𝓞 T) (𝓞 L) t : 𝓞 L) : L) = _
    rw [coe_algebraMap_ringOfIntegers]
    exact g.commutes _
  rw [smul_sub, hgt] at h1
  have h2 := Ideal.sub_mem _ h1 hct
  rwa [sub_sub_sub_cancel_right] at h2

theorem character_trivial_on_decomposition {ζ : T} (hζ : IsPrimitiveRoot ζ p)
    (χ : PChar p T L) (w : PrimeIdeal T) (hw : (p : 𝓞 T) ∉ w.asIdeal)
    (hχ : ∀ g ∈ (primeAbove L w).inertia Gal(L/T), χ.1 g = 1) (φ : Gal(L/T))
    (hφ : IsFrobenius L w (primeAbove L w) φ) (hχφ : χ.1 φ = 1) :
    ∀ g ∈ decomposition L (.inl w), χ.1 g = 1 := by
  classical
  have hp := (Fact.out : p.Prime)
  have hpos := hp.pos
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed T
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨hP, hlies⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := L) w
  have hpP := p_notMem_of_liesOver p w hw (primeAbove L w)
  set ζL := algebraMap T L ζ with hζLdef
  have hζL : IsPrimitiveRoot ζL p := hζ.map_of_injective (algebraMap T L).injective
  obtain ⟨r, hr0, hrK, hr⟩ := exists_kummer_root χ ⊥ ζL hζL (IntermediateField.algebraMap_mem ⊥ ζ)
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp hrK
  have hall : ∀ σ : Gal(L/T), σ r = ζL ^ (Multiplicative.toAdd (χ.1 σ)).val * r := fun σ =>
    hr σ (by rw [IntermediateField.fixingSubgroup_bot]; exact Subgroup.mem_top σ)
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero, eq_comm] at ha
    exact hr0 ((pow_eq_zero_iff hp.ne_zero).mp ha)
  have hdiv := B0198.RamifiedCharacters.inertia_divisibility T L w (primeAbove L w) hP hlies p
    hpos (Units.mk0 a ha0) r ha.symm (fun g hg => by rw [hall, hχ g hg]; simp)
  obtain ⟨k, hk⟩ := hdiv
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer T
  have nπ : π ≠ 0 := by
    intro h
    rw [h, map_zero] at hπ
    exact exp_ne_zero hπ.symm
  let b := Units.mk0 π nπ
  have hb : ord w b = 1 := by
    have e := ord_valuation w b
    change w.valuation T π = _ at e
    rwa [hπ, exp_inj, neg_inj, eq_comm] at e
  let u : Tˣ := Units.mk0 a ha0 * (b ^ k)⁻¹ ^ p
  have hu : ord w u = 0 := by
    have e : ord w u = ord w (Units.mk0 a ha0) - p * (k * ord w b) := by
      simp only [u, ord, map_mul, map_inv, map_pow, map_zpow, toAdd_mul, toAdd_inv, toAdd_pow,
        toAdd_zpow, smul_eq_mul, nsmul_eq_mul]
      ring
    rw [e, hb, hk]
    ring
  have hπL : algebraMap T L π ≠ 0 := (map_ne_zero_iff _ (algebraMap T L).injective).mpr nπ
  set y := r * (algebraMap T L π ^ k)⁻¹ with hy
  have hyp : y ^ p = algebraMap T L u.val := by
    simp only [hy, u, b, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
      Units.val_zpow_eq_zpow_val, Units.val_mk0, map_mul, map_pow, map_inv₀, map_zpow₀]
    rw [mul_pow, ← ha, ← zpow_natCast]
  have hgy : ∀ σ : Gal(L/T), σ y = ζL ^ (Multiplicative.toAdd (χ.1 σ)).val * y := by
    intro σ
    rw [hy, map_mul, hall, map_inv₀, map_zpow₀, σ.commutes, mul_assoc]
  have hv : w.valuation T u.val = 1 := by rw [ord_valuation, hu, neg_zero, exp_zero]
  obtain ⟨n, d, hnd⟩ := w.exists_primeCompl_mul_eq_of_integer _ hv.le
  have hn : n ∉ w.asIdeal := by
    rw [← valuation_eq_one_iff_notMem (K := T), ← hnd, map_mul, hv, one_mul,
      (valuation_eq_one_iff_notMem (K := T) w).mpr d.property]
  have hy0 : y ≠ 0 := mul_ne_zero hr0 (inv_ne_zero (zpow_ne_zero _ hπL))
  set dL := algebraMap T L (algebraMap (𝓞 T) T d.val)
  have hd0 : dL ≠ 0 := by
    rw [map_ne_zero_iff _ (algebraMap T L).injective]
    intro h
    apply d.property
    rw [(map_eq_zero_iff _ (IsFractionRing.injective (𝓞 T) T)).mp h]
    exact w.asIdeal.zero_mem
  set c := y * dL
  have hc : c ^ p = algebraMap T L (algebraMap (𝓞 T) T (n * d.val ^ (p - 1))) := by
    rw [mul_pow, hyp, map_mul, map_pow, map_mul, map_pow, ← hnd, map_mul]
    rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hp.one_le]
  have intc : IsIntegral ℤ c := IsIntegral.of_pow hpos (by
    rw [hc]
    exact (RingOfIntegers.isIntegral_coe _).algebraMap)
  let cO : 𝓞 L := ⟨c, intc⟩
  have hcO : cO ^ p = algebraMap (𝓞 T) (𝓞 L) (n * d.val ^ (p - 1)) :=
    RingOfIntegers.ext (by rw [coe_algebraMap_ringOfIntegers]; exact hc)
  have hcP : cO ∉ primeAbove L w := by
    intro h
    have h' : algebraMap (𝓞 T) (𝓞 L) (n * d.val ^ (p - 1)) ∈ primeAbove L w := by
      rw [← hcO, ← Nat.sub_add_cancel hpos, pow_succ]
      exact Ideal.mul_mem_left _ _ h
    rw [← Ideal.mem_of_liesOver (primeAbove L w) w.asIdeal] at h'
    rcases w.isPrime.mem_or_mem h' with h1 | h1
    · exact hn h1
    · exact d.property (w.isPrime.mem_of_pow_mem _ h1)
  have hσc : ∀ σ : Gal(L/T), σ c = ζL ^ (Multiplicative.toAdd (χ.1 σ)).val * c := by
    intro σ
    rw [map_mul, hgy, σ.commutes, mul_assoc]
  have hφc : φ • cO = cO := by
    apply RingOfIntegers.ext
    change φ c = c
    rw [hσc, hχφ]
    simp
  intro g hg
  have hmem := frobenius_fixed_congr w φ hφ cO hφc g hg
  set m := (Multiplicative.toAdd (χ.1 g)).val with hm
  have hζm : IsIntegral ℤ (ζL ^ m) := (hζL.isIntegral hpos).pow m
  let zO : 𝓞 L := ⟨ζL ^ m, hζm⟩
  have hzp : zO ^ p = 1 := RingOfIntegers.ext (by
    change (ζL ^ m) ^ p = 1
    rw [← pow_mul, mul_comm, pow_mul, hζL.pow_eq_one, one_pow])
  have hgc : g • cO - cO = (zO - 1) * cO := by
    apply RingOfIntegers.ext
    change g c - c = (ζL ^ m - 1) * c
    rw [hσc]
    ring
  rw [hgc] at hmem
  have hz1 : zO - 1 ∈ primeAbove L w := (hP.mem_or_mem hmem).resolve_right hcP
  have hz := root_eq_of_sub_mem p (primeAbove L w) hpP 1 zO (one_pow p) hzp hz1
  have hζ1 : ζL ^ m = 1 := congrArg (fun z : 𝓞 L => (z : L)) hz
  have hdvd : p ∣ m := (hζL.pow_eq_one_iff_dvd m).mp hζ1
  have hm0 : m = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt _)
  have h0 : Multiplicative.toAdd (χ.1 g) = 0 := (ZMod.val_eq_zero _).mp hm0
  exact h0

end B0199.Moment.Arith
