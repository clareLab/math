module

public import B0198.Arithmetic.LocalNormSubgroup

public section

namespace B0198.Arithmetic

open NumberField InfinitePlace Completion

variable {K : Type*} [Field K] [NumberField K]

theorem infinite_nonNorm (a : Kˣ) (v : InfinitePlace K) (hn : nonsplit a (.inr v)) :
    ¬ localNorm a (-1) (.inr v) := by
  rcases v.isReal_or_isComplex with hr | hc
  · let e := ringEquivRealOfIsReal hr
    let A := algebraMap K v.Completion a.val
    have ha : e A < 0 := by
      by_contra! h
      obtain ⟨z, hz⟩ := Real.isSquare_iff.mpr h
      exact hn ⟨e.symm z, e.injective (by rw [map_mul, e.apply_symm_apply]; exact hz)⟩
    rintro ⟨x, y, he⟩
    change algebraMap K v.Completion (-1) = x ^ 2 - A * y ^ 2 at he
    have h := congrArg e he
    rw [map_neg, map_one, map_neg, map_one, map_sub, map_pow, map_mul, map_pow] at h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg ha.le (sq_nonneg (e y))]
  · let e := ringEquivComplexOfIsComplex hc
    obtain ⟨z, hz⟩ := Complex.isSquare (e (algebraMap K v.Completion a.val))
    exact False.elim (hn ⟨e.symm z, e.injective (by rw [map_mul, e.apply_symm_apply, hz])⟩)

theorem odd_valuation_exists (p : PrimeIdeal K) :
    ∃ b : Kˣ, ¬ Even (ord p b) := by
  obtain ⟨x, hx⟩ := p.valuation_exists_uniformizer K
  have hx0 : x ≠ 0 := fun h => by
    rw [h, map_zero] at hx
    exact WithZero.exp_ne_zero hx.symm
  let b := Units.mk0 x hx0
  have he := ord_valuation p b
  rw [show b.val = x from rfl, hx, WithZero.exp_inj, neg_inj] at he
  exact ⟨b, by rw [← he]; simp⟩

theorem unramified_nonNorm (a : Kˣ) (p : PrimeIdeal K) (hp : (2 : 𝓞 K) ∉ p.asIdeal)
    (he : Even (ord p a)) (hn : nonsplit a (.inl p)) :
    ∃ b : Kˣ, ¬ localNorm a b (.inl p) := by
  obtain ⟨b, hb⟩ := odd_valuation_exists p
  refine ⟨b, ?_⟩
  rw [unramifiedNormCriterion K p hp a b he]
  exact not_or.mpr ⟨not_not.mpr hn, hb⟩

end B0198.Arithmetic
