module

public import B0198.Statements.Main
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import Mathlib.FieldTheory.Galois.Basic

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists NumberField Polynomial

theorem card_le_of_pow_eq_self {k : Type*} [Field k] [Finite k] {n : ℕ} (hn : 1 < n)
    (h : ∀ z : k, z ^ n = z) : Nat.card k ≤ n := by
  classical
  have := Fintype.ofFinite k
  have hdeg : (X ^ n - X : k[X]).natDegree = n := by
    rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hn]
  have hp : (X ^ n - X : k[X]) ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hdeg
    omega
  have hsub : (Finset.univ : Finset k).val ⊆ (X ^ n - X : k[X]).roots := by
    intro z _
    rw [mem_roots hp, IsRoot, eval_sub, eval_pow, eval_X, h z, sub_self]
  have := card_le_degree_of_subset_roots hsub
  rw [hdeg, Finset.card_univ] at this
  rwa [Nat.card_eq_fintype_card]

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]

theorem card_under_eq (K : IntermediateField F L) [NumberField K] (p : PrimeIdeal F)
    (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver p.asIdeal] (φ : Gal(L/F))
    (hφ : IsFrobenius L p P φ) (hK : φ ∈ K.fixingSubgroup) :
    Nat.card (𝓞 K ⧸ P.under (𝓞 K)) = Nat.card (𝓞 F ⧸ p.asIdeal) := by
  set Q := P.under (𝓞 K)
  have hQ0 : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot Q
  have hp0 : p.asIdeal ≠ ⊥ := p.ne_bot
  have := Ring.HasFiniteQuotients.finiteQuotient hQ0
  have := Ring.HasFiniteQuotients.finiteQuotient hp0
  have hQm : Q.IsMaximal := Ring.HasFiniteQuotients.maximalOfPrime hQ0
  have hpm : p.asIdeal.IsMaximal := Ring.HasFiniteQuotients.maximalOfPrime hp0
  let _ : Field (𝓞 K ⧸ Q) := Ideal.Quotient.field Q
  have hover : Q.LiesOver p.asIdeal := Ideal.LiesOver.tower_bot P Q p.asIdeal
  have hcomap : Q.comap (algebraMap (𝓞 F) (𝓞 K)) = p.asIdeal := (Ideal.LiesOver.over).symm
  have hinj : Function.Injective (Ideal.quotientMap Q (algebraMap (𝓞 F) (𝓞 K)) hcomap.ge) :=
    Ideal.quotientMap_injective' hcomap.le
  have hge := Nat.card_le_card_of_injective _ hinj
  have hn : 1 < Nat.card (𝓞 F ⧸ p.asIdeal) := by
    have : Nontrivial (𝓞 F ⧸ p.asIdeal) := Ideal.Quotient.nontrivial_iff.mpr hpm.ne_top
    exact Finite.one_lt_card
  refine le_antisymm (card_le_of_pow_eq_self hn ?_) hge
  intro z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [← map_pow, Ideal.Quotient.eq, ← Ideal.neg_mem_iff, neg_sub]
  have hfix : φ • algebraMap (𝓞 K) (𝓞 L) x = algebraMap (𝓞 K) (𝓞 L) x :=
    RingOfIntegers.ext ((IntermediateField.mem_fixingSubgroup_iff K φ).mp hK _ x.val.2)
  have h := hφ (algebraMap (𝓞 K) (𝓞 L) x)
  rw [hfix, ← map_pow, ← map_sub] at h
  exact Ideal.mem_comap.mpr h

theorem frobenius_under (K : IntermediateField F L) [NumberField K] (p : PrimeIdeal F)
    (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver p.asIdeal] (φ : Gal(L/F))
    (hφ : IsFrobenius L p P φ) (hK : φ ∈ K.fixingSubgroup) :
    let q : PrimeIdeal K :=
      ⟨P.under (𝓞 K), inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot _⟩
    primeNorm q = primeNorm p ∧ P.LiesOver q.asIdeal ∧
      IsFrobenius L q P (K.fixingSubgroupEquiv ⟨φ, hK⟩) := by
  intro q
  have hc := card_under_eq K p P φ hφ hK
  refine ⟨?_, Ideal.over_under P, ?_⟩
  · simp only [primeNorm, Ideal.absNorm_apply, Submodule.cardQuot_apply]
    exact congrArg Nat.cast hc
  intro x
  change _ - x ^ Nat.card (𝓞 K ⧸ P.under (𝓞 K)) ∈ P
  rw [hc]
  exact hφ x

theorem under_injective (K : IntermediateField F L) {p p' : PrimeIdeal F}
    (P P' : Ideal (𝓞 L)) [P.LiesOver p.asIdeal] [P'.LiesOver p'.asIdeal]
    (h : P.under (𝓞 K) = P'.under (𝓞 K)) : p = p' := by
  have hQ : (P.under (𝓞 K)).LiesOver p.asIdeal := Ideal.LiesOver.tower_bot P _ p.asIdeal
  have hQ' : (P'.under (𝓞 K)).LiesOver p'.asIdeal := Ideal.LiesOver.tower_bot P' _ p'.asIdeal
  rw [h] at hQ
  ext1
  rw [Ideal.over_def (P'.under (𝓞 K)) p.asIdeal, Ideal.over_def (P'.under (𝓞 K)) p'.asIdeal]

end B0198.Moment.Means
