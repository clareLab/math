module

public import B0198.Arithmetic.SquareCongruence
public import B0198.Arithmetic.SUnitExtension

public section

namespace B0198.Arithmetic

open NumberField IsDedekindDomain HeightOneSpectrum
open scoped WithZero

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem square_approximation (p : PrimeIdeal K) (a : Kˣ) :
    IsSquare (algebraMap K (p.adicCompletion K) a.val) ↔
      ∃ x : K, p.valuation K (x ^ 2 - a.val) < p.valuation K (2 ^ 2 * a.val) := by
  let i := algebraMap K (p.adicCompletion K)
  have hv (y : K) : Valued.v (i y) = p.valuation K y :=
    valuedAdicCompletion_eq_valuation' p y
  have ht (x : K) :
      p.valuation K (x ^ 2 - a.val) < p.valuation K (2 ^ 2 * a.val) ↔
        ‖i x ^ 2 - i a.val‖ < ‖2 ^ 2 * i a.val‖ := by
    rw [Valued.toNormedField.norm_lt_iff, ← hv, ← hv, map_sub, map_pow, map_mul, map_pow,
      map_ofNat i]
  have h0 := (map_ne_zero i).mpr a.ne_zero
  have : CharZero (p.adicCompletion K) := charZero_of_injective_algebraMap i.injective
  constructor
  · rintro ⟨z, hz⟩
    let U := {x : p.adicCompletion K | ‖x ^ 2 - i a.val‖ < ‖2 ^ 2 * i a.val‖}
    have ho : IsOpen U := isOpen_lt (by fun_prop) continuous_const
    have hm : z ∈ U := by
      change ‖z ^ 2 - i a.val‖ < _
      rw [sq, ← hz, sub_self, norm_zero]
      exact norm_pos_iff.mpr (mul_ne_zero (by norm_num) h0)
    obtain ⟨x, hx⟩ := (p.denseRange_algebraMap K).exists_mem_open ho ⟨z, hm⟩
    exact ⟨x, (ht x).mpr hx⟩
  · rintro ⟨x, hx⟩
    let := properSpace_adicCompletion p
    have hs : IsSquare (i x ^ 2 / i a.val) := by
      apply isSquare_of_norm_sub_one
      rw [div_sub_one h0, norm_div, div_lt_iff₀ (norm_pos_iff.mpr h0), ← norm_mul]
      exact (ht x).mp hx
    have hx0 : i x ^ 2 ≠ 0 := by
      intro he
      have hh := (ht x).mp hx
      rw [he, zero_sub, norm_neg, norm_mul, norm_pow] at hh
      have h2 : ‖(2 : p.adicCompletion K)‖ ≤ 1 := by
        rw [Valued.toNormedField.norm_le_one_iff, ← map_ofNat i, hv,
          ← map_ofNat (algebraMap (𝓞 K) K)]
        exact p.valuation_le_one _
      exact hh.not_ge (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h2))
    obtain ⟨t, ht'⟩ := hs
    have ht0 : t ≠ 0 := fun h => hx0 (by simpa [h, h0] using ht')
    rw [div_eq_iff h0] at ht'
    refine ⟨i x / t, ?_⟩
    change i a.val = _
    field_simp
    linear_combination -ht'

theorem valuation_extension_lt {p : PrimeIdeal K} {q : PrimeIdeal L}
    (h : q.asIdeal ∈ p.asIdeal.primesOver (𝓞 L)) {x y : K} :
    q.valuation L (algebraMap K L x) < q.valuation L (algebraMap K L y) ↔
      p.valuation K x < p.valuation K y := by
  have := h.2
  rw [← valuation_liesOver L p q, ← valuation_liesOver L p q]
  exact (pow_left_strictMonoOn₀ (Ideal.ramificationIdx_pos (𝓞 K) q.asIdeal).ne').lt_iff_lt
    (show 0 ≤ p.valuation K x from zero_le) (show 0 ≤ p.valuation K y from zero_le)

end B0198.Arithmetic
