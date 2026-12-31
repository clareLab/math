module

public import B0198.Arithmetic.SquareCongruence
public import B0198.Arithmetic.QuadraticReciprocity
public import Mathlib.FieldTheory.Finite.Basic

public section

namespace B0198.Arithmetic

open NumberField IsDedekindDomain HeightOneSpectrum IsLocalRing Polynomial
open scoped WithZero

theorem finiteField_quadraticNorm {k : Type*} [Field k] [Finite k]
    (ht : (2 : k) ≠ 0) {a : k} (ha : a ≠ 0) (b : k) : quadraticNorm a b := by
  let := Fintype.ofFinite k
  have hc : ringChar k ≠ 2 := by
    intro he
    have : (ringChar k : k) = 0 := ringChar.Nat.cast_ringChar
    rw [he, Nat.cast_ofNat] at this
    exact ht this
  obtain ⟨x, y, h⟩ := FiniteField.exists_root_sum_quadratic
    (degree_X_pow_sub_C two_pos b) (degree_C_mul_X_pow 2 (neg_ne_zero.mpr ha))
    (FiniteField.odd_card_of_char_ne_two hc)
  simp only [eval_sub, eval_pow, eval_X, eval_C, eval_mul] at h
  exact ⟨x, y, by linear_combination -h⟩

theorem quadraticNorm_of_approximation {k : Type*} [NormedField k] [IsUltrametricDist k]
    [ProperSpace k] {a b x y : k} (ht : ‖(2 : k)‖ = 1) (hb : ‖b‖ = 1)
    (h : ‖x ^ 2 - a * y ^ 2 - b‖ < 1) : quadraticNorm a b := by
  have hb' : b ≠ 0 := norm_ne_zero_iff.mp (by rw [hb]; exact one_ne_zero)
  let u := x ^ 2 - a * y ^ 2
  have hs : IsSquare (u / b) := by
    apply isSquare_of_norm_sub_one
    rw [div_sub_one hb', norm_div, hb, div_one, norm_pow, ht, one_pow]
    exact h
  obtain ⟨z, hz⟩ := hs
  rw [← sq, div_eq_iff hb'] at hz
  have hz' : z ≠ 0 := by
    intro he
    have hu : u = 0 := by simp [hz, he]
    change ‖u - b‖ < 1 at h
    simp [hu, hb] at h
  exact (quadraticNorm_square_mul_iff hz').mp ⟨x, y, hz.symm⟩

variable {K : Type*} [Field K] [NumberField K] (p : PrimeIdeal K)

theorem quadraticNorm_of_valuation_one (ht : Valued.v (2 : p.adicCompletion K) = 1)
    {a b : p.adicCompletion K} (ha : Valued.v a = 1) (hb : Valued.v b = 1) :
    quadraticNorm a b := by
  let A := p.adicCompletionIntegers K
  let := finite_residueField p
  let := properSpace_adicCompletion p
  have he (z : A) : residue A z = 0 ↔ Valued.v z.val < 1 := by
    rw [residue_eq_zero_iff]
    exact Valuation.mem_maximalIdeal_iff (p.adicCompletion K) Valued.v
  have ht' : (2 : ResidueField A) ≠ 0 := by
    rw [← map_ofNat (residue A) 2, ne_eq, he]
    change ¬ Valued.v (2 : p.adicCompletion K) < 1
    rw [ht]
    exact lt_irrefl _
  let a' : A := ⟨a, ha.le⟩
  let b' : A := ⟨b, hb.le⟩
  have ha' : residue A a' ≠ 0 := fun h => (he a').mp h |>.ne ha
  obtain ⟨x, y, h⟩ := finiteField_quadraticNorm ht' ha' (residue A b')
  obtain ⟨r, rfl⟩ := residue_surjective x
  obtain ⟨s, rfl⟩ := residue_surjective y
  have h' : Valued.v (r.val ^ 2 - a * s.val ^ 2 - b) < 1 := by
    have hl := (he (r ^ 2 - a' * s ^ 2 - b')).mp (by
      rw [map_sub, map_sub, map_mul, map_pow, map_pow, ← h, sub_self])
    let i := algebraMap A (p.adicCompletion K)
    change Valued.v (i (r ^ 2 - a' * s ^ 2 - b')) < 1 at hl
    rw [map_sub i, map_sub i, map_mul i, map_pow i, map_pow i] at hl
    exact hl
  have hn (z : p.adicCompletion K) (hz : Valued.v z = 1) : ‖z‖ = 1 := by
    apply le_antisymm (Valued.toNormedField.norm_le_one_iff.mpr hz.le)
    exact Valued.toNormedField.one_le_norm_iff.mpr hz.ge
  exact quadraticNorm_of_approximation (hn _ ht) (hn _ hb)
    (Valued.toNormedField.norm_lt_one_iff.mpr h')

theorem localNorm_of_units (a b : Kˣ) (ht : p.valuation K 2 = 1)
    (ha : p.valuation K a.val = 1) (hb : p.valuation K b.val = 1) :
    localNorm a b (.inl p) := by
  have hv (x : K) : Valued.v (algebraMap K (p.adicCompletion K) x) = p.valuation K x :=
    valuedAdicCompletion_eq_valuation' p x
  apply quadraticNorm_of_valuation_one p _ ((hv _).trans ha) ((hv _).trans hb)
  simpa only [map_ofNat] using (hv 2).trans ht

theorem finiteHilbertSupport : Statements.FiniteHilbertSupport := by
  intro K _ _ a b
  let s := {p : PrimeIdeal K | p.valuation K 2 ≠ 1} ∪
    {p : PrimeIdeal K | p.valuation K a.val ≠ 1} ∪
    {p : PrimeIdeal K | p.valuation K b.val ≠ 1}
  have hs : s.Finite := ((finite_valuation_support 2 (by simp)).union
    (finite_valuation_support a.val a.ne_zero)).union (finite_valuation_support b.val b.ne_zero)
  refine ((hs.image (Sum.inl : PrimeIdeal K → Place K)).union
    (Set.finite_range (Sum.inr : InfinitePlace K → Place K))).subset ?_
  rintro (p | v) h
  · left
    refine ⟨p, ?_, rfl⟩
    by_contra hn
    simp only [s, Set.mem_union, Set.mem_ofPred, not_or, not_not] at hn
    exact h (ite_eq_left (localNorm_of_units p a b hn.1.1 hn.1.2 hn.2))
  · exact Or.inr ⟨v, rfl⟩

end B0198.Arithmetic
