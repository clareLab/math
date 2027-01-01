module

public import B0198.Arithmetic.RaySign
public import B0198.Arithmetic.NormValuation

@[expose] public section

namespace B0198.Arithmetic

open NumberField Finset
open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K] (a : Kˣ) (S : Finset (PrimeIdeal K))

noncomputable def nonsplitMultiplicity (I : IntegralIdeal K) (p : PrimeIdeal K) : ZMod 2 :=
  if p ∉ S ∧ nonsplit a (.inl p) then (multiplicity p.asIdeal I.val : ZMod 2) else 0

noncomputable def nonsplitParity (I : IntegralIdeal K) : ZMod 2 :=
  ∑ᶠ p, nonsplitMultiplicity a S I p

theorem nonsplitMultiplicity_finite (I : IntegralIdeal K) :
    (Function.support (nonsplitMultiplicity a S I)).Finite := by
  refine (Ideal.finite_factors (nonZeroDivisors.coe_ne_zero I)).subset ?_
  intro p hp
  by_contra hn
  exact hp (by simp [nonsplitMultiplicity, multiplicity_eq_zero_of_not_dvd hn])

theorem nonsplitParity_mul (I J : IntegralIdeal K) :
    nonsplitParity a S (I * J) = nonsplitParity a S I + nonsplitParity a S J := by
  unfold nonsplitParity
  rw [← finsum_add_distrib (nonsplitMultiplicity_finite a S I)
    (nonsplitMultiplicity_finite a S J)]
  congr 1
  funext p
  simp only [nonsplitMultiplicity, Submonoid.coe_mul, multiplicity_mul p.prime
    (FiniteMultiplicity.of_prime_left p.prime (nonZeroDivisors.coe_ne_zero (I * J))),
    Nat.cast_add]
  split <;> simp

theorem nonsplitParity_prime (p : PrimeIdeal K) (hp : p ∉ S) :
    nonsplitParity a S (supportIdeal {p}) = if nonsplit a (.inl p) then 1 else 0 := by
  rw [nonsplitParity, finsum_eq_single _ p]
  · simp [nonsplitMultiplicity, multiplicity_supportIdeal, hp]
  · intro q hq
    simp [nonsplitMultiplicity, multiplicity_supportIdeal, hq]

theorem localNorm_of_square_right (a b : Kˣ) (v : Place K) (h : ¬ nonsplit b v) :
    localNorm a b v := by
  cases v with
  | inl p =>
    obtain ⟨z, hz⟩ := not_not.mp h
    change quadraticNorm _ (algebraMap K (p.adicCompletion K) b.val)
    rw [hz, ← sq]
    exact quadraticNorm_of_square _ _
  | inr w =>
    obtain ⟨z, hz⟩ := not_not.mp h
    change quadraticNorm _ (algebraMap K w.Completion b.val)
    rw [hz, ← sq]
    exact quadraticNorm_of_square _ _

theorem hilbertSymbol_odd (p : PrimeIdeal K) (hp : (2 : 𝓞 K) ∉ p.asIdeal)
    (he : Even (ord p a)) (b : Kˣ) :
    hilbertSymbol a b (.inl p) = if nonsplit a (.inl p) then (ord p b : ZMod 2) else 0 := by
  rw [hilbertSymbol, unramifiedNormCriterion K p hp a b he]
  have hz : (ord p b : ZMod 2) = 0 ↔ Even (ord p b) := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ofNat, even_iff_two_dvd]
  have hb : (ord p b : ZMod 2) = 0 ∨ (ord p b : ZMod 2) = 1 :=
    (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) _
  rw [← hz]
  split_ifs <;> tauto

end B0198.Arithmetic
