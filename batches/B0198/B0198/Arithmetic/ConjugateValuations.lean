module

public import B0198.Arithmetic.LocalQuadraticSplitting

public section

namespace B0198.Arithmetic

open NumberField IsDedekindDomain HeightOneSpectrum

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable [FiniteDimensional K L] [IsGalois K L] {σ : Gal(L/K)}
variable {p : PrimeIdeal K} {q : PrimeIdeal L} {a : Kˣ}
variable (hσ : σ ≠ 1) (hu : ∀ τ : Gal(L/K), τ = 1 ∨ τ = σ)
variable (h : q.asIdeal ∈ p.asIdeal.primesOver (𝓞 L))
variable (ha : ¬ IsSquare a.val) (hs : IsSquare (algebraMap K L a.val))

include hσ hu h ha hs in
theorem square_of_valuation_lt (y : L) (hy : q.valuation L y < q.valuation L (σ y)) :
    IsSquare (algebraMap K (p.adicCompletion K) a.val) := by
  let v := q.valuation L
  obtain ⟨z, hz⟩ := hs
  have h0 : y - σ y ≠ 0 := sub_ne_zero.mpr fun e => hy.ne (congrArg v e)
  obtain ⟨x, hx⟩ := (fixed_iff hu (z * (y + σ y) / (y - σ y))).mp (by
    rw [map_div₀, map_mul, map_add, map_sub, conjugation_sq hσ hu,
      conjugation_root hu ha hz, add_comm, neg_mul, neg_div, ← div_neg, neg_sub])
  apply (square_approximation p a).mpr
  refine ⟨x, (valuation_extension_lt h).mp ?_⟩
  have he : algebraMap K L (x ^ 2 - a.val) =
      algebraMap K L (2 ^ 2 * a.val) * (y * σ y / (y - σ y) ^ 2) := by
    rw [map_sub, map_pow, hx, map_mul, map_pow, map_ofNat, hz]
    field_simp
    ring
  rw [he, map_mul v]
  have hp : 0 < v (algebraMap K L (2 ^ 2 * a.val)) := by
    exact lt_of_le_of_ne zero_le (Ne.symm (by simp [v, a.ne_zero]))
  apply mul_lt_of_lt_one_right hp
  rw [map_div₀, map_mul, map_pow, v.map_sub_eq_of_lt_right hy, sq]
  have hp' : 0 < v (σ y) := zero_le.trans_lt hy
  rw [div_lt_iff₀ (mul_pos hp' hp'), one_mul]
  exact mul_lt_mul_of_pos_right hy hp'

include hu h ha hs in
theorem nonsplit_of_valuation_eq (he : ∀ y : L, q.valuation L y = q.valuation L (σ y)) :
    nonsplit a (.inl p) := by
  intro hl
  obtain ⟨x, hx⟩ := (square_approximation p a).mp hl
  obtain ⟨z, hz⟩ := hs
  let t := algebraMap K L x
  let v := q.valuation L
  have ht : v (t - z) = v (t + z) := by
    have e := he (algebraMap K L x - z)
    rw [map_sub σ, σ.commutes, conjugation_root hu ha hz, sub_neg_eq_add] at e
    exact e
  have hle : v (2 * z) ≤ v (t + z) := by
    rw [show 2 * z = (t + z) - (t - z) by ring]
    exact (v.map_sub _ _).trans (max_le le_rfl ht.le)
  have e := (valuation_extension_lt h).mpr hx
  rw [map_sub, map_pow, map_mul, map_pow, map_ofNat, hz, ← sq, sq_sub_sq,
    ← mul_pow, map_pow v, map_mul v, ht, ← sq] at e
  exact e.not_ge (pow_le_pow_left₀ zero_le hle 2)

include hσ hu h ha hs in
theorem nonsplit_iff_valuation_eq :
    nonsplit a (.inl p) ↔ ∀ y : L, q.valuation L y = q.valuation L (σ y) := by
  refine ⟨fun hn y => le_antisymm (le_of_not_gt fun hy => hn ?_)
    (le_of_not_gt fun hy => hn (square_of_valuation_lt hσ hu h ha hs y hy)),
    nonsplit_of_valuation_eq hu h ha hs⟩
  apply square_of_valuation_lt hσ hu h ha hs (σ y)
  rwa [conjugation_sq hσ hu]

end B0198.Arithmetic
