module

public import B0198.Arithmetic.SUnitExtension

public section

namespace B0198.Arithmetic

open NumberField IsDedekindDomain HeightOneSpectrum WithZero
open scoped WithZero

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem valuation_extension {p : PrimeIdeal K} {q : PrimeIdeal L}
    (h : q.asIdeal ∈ p.asIdeal.primesOver (𝓞 L)) {x y : K}
    (he : q.valuation L (algebraMap K L x) = q.valuation L (algebraMap K L y)) :
    p.valuation K x = p.valuation K y := by
  have := h.2
  rw [← valuation_liesOver L p q, ← valuation_liesOver L p q] at he
  exact (pow_left_strictMonoOn₀ (Ideal.ramificationIdx_pos (𝓞 K) q.asIdeal).ne').injOn
    zero_le zero_le he

theorem even_ord_product {p : PrimeIdeal K} (a : Kˣ) (ha : Even (ord p a)) {b : Kˣ}
    (x : K) (h : p.valuation K b.val = p.valuation K (a.val * x ^ 2)) : Even (ord p b) := by
  have hx : x ≠ 0 := by
    intro he
    simp [he, b.ne_zero] at h
  let u := Units.mk0 x hx
  change _ = p.valuation K (a.val * u.val ^ 2) at h
  rw [map_mul, sq, map_mul, ord_valuation, ord_valuation, ord_valuation, ← exp_add,
    ← exp_add, ← neg_add, ← neg_add, exp_inj, neg_inj] at h
  rw [h]
  exact ha.add ⟨_, rfl⟩

variable [FiniteDimensional K L] [IsGalois K L] {σ : Gal(L/K)}
variable (hσ : σ ≠ 1) (hu : ∀ τ : Gal(L/K), τ = 1 ∨ τ = σ)

include hσ hu in
theorem even_ord_norm_of_invariant {p : PrimeIdeal K} {q : PrimeIdeal L}
    (h : q.asIdeal ∈ p.asIdeal.primesOver (𝓞 L)) (hp : (2 : 𝓞 K) ∉ p.asIdeal)
    {a : Kˣ} (ha : ¬ IsSquare a.val) (hs : IsSquare (algebraMap K L a.val))
    (he : Even (ord p a)) (y : Lˣ) (hy : q.valuation L (σ y.val) = q.valuation L y.val) :
    Even (ord p (Units.map (Algebra.norm K : L →* K) y)) := by
  let v := q.valuation L
  let b := Units.map (Algebra.norm K : L →* K) y
  have hb : v (algebraMap K L b.val) = v y.val ^ 2 := by
    change v (algebraMap K L (Algebra.norm K y.val)) = _
    rw [norm_conjugate hσ hu, map_mul, hy, sq]
  by_cases ht : v (y.val + σ y.val) = v y.val
  · obtain ⟨x, hx⟩ := (fixed_iff hu (y.val + σ y.val)).mp (by
      rw [map_add, conjugation_sq hσ hu, add_comm])
    apply even_ord_product (p := p) (b := b) 1 (by simp [ord]) x
    apply valuation_extension h
    rw [hb, Units.val_one, one_mul, map_pow, hx, map_pow, ht]
  obtain ⟨z, hz⟩ := hs
  have hz0 : z ≠ 0 := by
    intro ez
    simp [ez, a.ne_zero] at hz
  obtain ⟨x, hx⟩ := (fixed_iff hu ((y.val - σ y.val) / z)).mp (by
    rw [map_div₀, map_sub, conjugation_sq hσ hu, conjugation_root hu ha hz,
      div_neg, ← neg_div, neg_sub])
  have hv : v (2 : L) = 1 := by
    have := h.2
    have e := valuation_liesOver L p q (2 : K)
    have h2 := (valuation_eq_one_iff_notMem (K := K) p).mpr hp
    rw [map_ofNat] at h2
    rw [h2, one_pow, map_ofNat (algebraMap K L)] at e
    exact e.symm
  have hl : v (y.val + σ y.val) < v y.val :=
    lt_of_le_of_ne (v.map_add_le le_rfl hy.le) ht
  have hd : v (y.val - σ y.val) = v y.val := by
    rw [show y.val - σ y.val = 2 * y.val - (y.val + σ y.val) by ring,
      v.map_sub_eq_of_lt_left (by rw [map_mul, hv, one_mul]; exact hl), map_mul, hv, one_mul]
  apply even_ord_product a he x
  apply valuation_extension h
  rw [hb, map_mul, hz, map_pow, hx, ← sq, ← mul_pow, mul_div_cancel₀ _ hz0, map_pow, hd]

end B0198.Arithmetic
