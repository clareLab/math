module

public import B0198.Arithmetic.QuadraticPrimeFibers
public import B0198.Arithmetic.QuadraticReciprocity

public section

namespace B0198.Arithmetic

open NumberField IsDedekindDomain HeightOneSpectrum WithZero
open scoped Classical WithZero

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable [FiniteDimensional K L] [IsGalois K L] {σ : Gal(L/K)}
variable {S : Finset (PrimeIdeal K)} {T : Finset (PrimeIdeal L)}

omit [NumberField K] in
theorem quadraticNorm_norm (hd : Module.finrank K L = 2)
    (a : Kˣ) (ha : ¬ IsSquare a.val) (hs : IsSquare (algebraMap K L a.val)) (x : L) :
    quadraticNorm a.val (Algebra.norm K x) := by
  obtain ⟨σ, hσ, hu⟩ := exists_conjugation hd
  obtain ⟨z, hz⟩ := hs
  have hz0 : z ≠ 0 := by
    intro he
    simp [he, a.ne_zero] at hz
  obtain ⟨u, hu'⟩ := (fixed_iff hu (x + σ x)).mp (by
    rw [map_add, conjugation_sq hσ hu, add_comm])
  obtain ⟨v, hv⟩ := (fixed_iff hu ((x - σ x) / z)).mp (by
    rw [map_div₀, map_sub, conjugation_sq hσ hu, conjugation_root hu ha hz, div_neg,
      ← neg_div, neg_sub])
  refine ⟨u / 2, v / 2, (algebraMap K L).injective ?_⟩
  rw [norm_conjugate hσ hu, map_sub, map_pow, map_div₀, map_mul, map_pow, map_div₀,
    map_ofNat, hu', hv, hz]
  field_simp
  ring

theorem splitPrimeNorm (hd : Module.finrank K L = 2) (a : Kˣ) (ha : ¬ IsSquare a.val)
    (hs : IsSquare (algebraMap K L a.val)) (hT : ↑T = placesAbove L S)
    (hc : outsidePrincipal T) (p : PrimeIdeal K) (hp : p ∉ S) (hn : ¬ nonsplit a (.inl p)) :
    ∃ b : Kˣ, quadraticNorm a.val b.val ∧ ∀ r : PrimeIdeal K, r ∉ S →
      ord r b = if r = p then 1 else 0 := by
  obtain ⟨σ, hσ, hu⟩ := exists_conjugation hd
  obtain ⟨q, hq⟩ := exists_above L p
  have hq' := mt (above_mem_iff hT hq).mp hp
  obtain ⟨y, hy⟩ := hc q hq'
  let b := Units.map (Algebra.norm K : L →* K) y
  refine ⟨b, quadraticNorm_norm hd a ha hs y.val, ?_⟩
  intro r hr
  obtain ⟨w, hw, hw'⟩ : ∃ w : PrimeIdeal L, w.asIdeal ∈ r.asIdeal.primesOver (𝓞 L) ∧
      (r = p → w = q) := by
    by_cases h : r = p
    · subst r
      exact ⟨q, hq, fun _ => rfl⟩
    obtain ⟨w, hw⟩ := exists_above L r
    exact ⟨w, hw, fun e => False.elim (h e)⟩
  obtain ⟨t, ht, ht'⟩ := exists_conjugate_prime hw σ
  have htq : t ≠ q := by
    intro e
    subst t
    have hrp : r = p := HeightOneSpectrum.ext (ht.2.1.trans hq.2.1.symm)
    rw [hw' hrp] at ht'
    exact hn (nonsplit_of_valuation_eq hu hq ha hs (valuation_eq_of_fixed_prime hσ hu hq ht'))
  have hv : w.valuation L (σ y.val) = 1 := valuation_conjugate_one σ w t ht' _ (by
    rw [ord_valuation, hy t (mt (above_mem_iff hT ht).mp hr), ite_eq_right htq,
      neg_zero, exp_zero])
  have he : algebraMap K L b.val = y.val * σ y.val := norm_conjugate hσ hu _
  have e := congrArg (w.valuation L) he
  have em : (Units.map (algebraMap K L : K →* L) b).val = algebraMap K L b.val := rfl
  rw [← em, ord_valuation, ord_extension hw, map_mul, hv, mul_one, ord_valuation, exp_inj,
    neg_inj, hy w (mt (above_mem_iff hT hw).mp hr)] at e
  have hd' : w = q ↔ r = p :=
    ⟨fun h => by subst w; exact HeightOneSpectrum.ext (hw.2.1.trans hq.2.1.symm), hw'⟩
  rw [hd'] at e
  have hpos : (0 : ℤ) < w.asIdeal.ramificationIdx (𝓞 K) :=
    by exact_mod_cast Ideal.ramificationIdx_pos (𝓞 K) w.asIdeal
  split at e <;> rename_i h
  · rw [ite_eq_left h]
    have hb : 0 < ord r b := pos_of_mul_pos_right (by rw [e]; decide) hpos.le
    nlinarith
  · rw [ite_eq_right h]
    exact (mul_eq_zero.mp e).resolve_left hpos.ne'

end B0198.Arithmetic
