module

public import B0198.Arithmetic.Defs

public section

namespace B0198.Arithmetic

open NumberField IsDedekindDomain HeightOneSpectrum WithZero
open scoped WithZero

variable {K : Type*} [Field K] [NumberField K]

theorem squareClass_eq {k : Type*} [Field k] (x y : kˣ) :
    (QuotientGroup.mk x : SquareClass k) = QuotientGroup.mk y ↔
      ∃ z : kˣ, y = x * z ^ 2 := by
  rw [QuotientGroup.eq]
  change (∃ z : kˣ, z ^ 2 = x⁻¹ * y) ↔ _
  exact exists_congr fun z => by rw [eq_inv_mul_iff_mul_eq, eq_comm]

omit [NumberField K] in
theorem localClass_mk (L : Type*) [Field L] [Algebra K L] (a : Kˣ) :
    localClass L (QuotientGroup.mk a) =
      QuotientGroup.mk (Units.map (algebraMap K L : K →* L) a) := by
  have he : (QuotientGroup.mk (Quotient.out (QuotientGroup.mk a : SquareClass K)) :
      SquareClass K) = QuotientGroup.mk a := Quotient.out_eq _
  obtain ⟨z, hz⟩ := (squareClass_eq _ _).mp he
  refine (squareClass_eq _ _).mpr ⟨Units.map (algebraMap K L : K →* L) z, ?_⟩
  exact (congrArg (Units.map (algebraMap K L : K →* L)) hz).trans (by rw [map_mul, map_pow])

theorem ord_valuation (p : PrimeIdeal K) (x : Kˣ) :
    p.valuation K x.val = exp (-ord p x) := by
  rw [ord, neg_neg, ← valuationOfNeZero_eq]
  rfl

theorem ord_two_at_odd (p : PrimeIdeal K) (h : (2 : 𝓞 K) ∉ p.asIdeal) :
    ord p (Units.mk0 2 (by simp)) = 0 := by
  have he : p.valuation K (algebraMap (𝓞 K) K 2) = 1 :=
    (valuation_eq_one_iff_notMem (K := K) p).mpr h
  rw [map_ofNat] at he
  have h' := ord_valuation p (Units.mk0 2 (by simp))
  rw [Units.val_mk0, he, eq_comm, exp_eq_one] at h'
  exact neg_eq_zero.mp h'

theorem finite_valuation_support (x : K) (hx : x ≠ 0) :
    {p : PrimeIdeal K | p.valuation K x ≠ 1}.Finite := by
  have hi (a : 𝓞 K) (ha : a ≠ 0) :
      {p : PrimeIdeal K | p.valuation K (algebraMap (𝓞 K) K a) ≠ 1}.Finite := by
    have he : Ideal.span {a} ≠ (0 : Ideal (𝓞 K)) := by
      exact fun he => ha (Ideal.span_singleton_eq_bot.mp he)
    refine (Ideal.finite_factors he).subset ?_
    intro p hp
    exact Ideal.dvd_span_singleton.mpr (by
      by_contra hn
      exact hp ((valuation_eq_one_iff_notMem (K := K) p).mpr hn))
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (𝓞 K) x
  simp only [ne_eq, div_eq_zero_iff, FaithfulSMul.algebraMap_eq_zero_iff, not_or] at hx
  refine ((hi a hx.1).union (hi b hx.2)).subset ?_
  intro p hp
  simp only [Set.mem_union, Set.mem_ofPred_eq] at hp ⊢
  by_contra! h
  exact hp (by rw [map_div₀, h.1, h.2, div_one])

theorem ord_support_finite (a : Kˣ) : {p : PrimeIdeal K | ord p a ≠ 0}.Finite := by
  refine (finite_valuation_support a.val a.ne_zero).subset ?_
  intro p hp
  change p.valuation K a.val ≠ 1
  intro he
  rw [ord_valuation, exp_eq_one, neg_eq_zero] at he
  exact hp he

end B0198.Arithmetic
