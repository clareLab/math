module

public import B0198.Arithmetic.Discriminant
public import B0198.Arithmetic.LocalMass

public section

namespace B0198.Arithmetic

open Finset NumberField
open scoped Classical

theorem discriminantSupport : Statements.DiscriminantSupport := by
  intro K _ _ S hS a
  let x : SquareClass K := QuotientGroup.mk a
  let d := fun p : PrimeIdeal K => discriminantExponent p (localClass (p.adicCompletion K) x)
  let t := (discriminantExponents K).2 a |>.1.toFinset
  let s := t \ S
  have ht (p : PrimeIdeal K) : p ∈ t ↔ d p ≠ 0 := Set.Finite.mem_toFinset _
  have hodd (p : PrimeIdeal K) (hp : p ∉ S) : d p = (ord p a % 2).toNat :=
    discriminantExponent_odd p a (mt (hS p) hp)
  have hs (p : PrimeIdeal K) : p ∈ s ↔ p ∉ S ∧ ¬ Even (ord p a) := by
    rw [show s = t \ S from rfl, mem_sdiff, ht, Int.even_iff]
    by_cases h : p ∈ S
    · simp [h]
    · simp only [hodd p h, h, not_false_eq_true, and_true, true_and]
      omega
  have hd (p : PrimeIdeal K) (hp : p ∈ s) : d p = 1 := by
    obtain ⟨h, h'⟩ := (hs p).mp hp
    rw [hodd p h]
    rw [Int.even_iff] at h'
    omega
  let f := fun p : PrimeIdeal K => Ideal.absNorm p.asIdeal ^ d p
  have he : discriminantNorm x = ∏ p ∈ S ∪ s, f p := by
    apply finprod_eq_prod_of_mulSupport_subset f
    intro p hp
    have h : p ∈ t := (ht p).mpr (fun hz => hp (by simp [f, hz]))
    exact mem_union.mpr (or_iff_not_imp_left.mpr fun hn => mem_sdiff.mpr ⟨h, hn⟩)
  have hsplit : (discriminantNorm x : ℝ) =
      (∏ p ∈ S, primeNorm p ^ d p) * ∏ p ∈ s, primeNorm p := by
    have hdis : Disjoint S s := disjoint_left.mpr fun p hp hp' => ((hs p).mp hp').1 hp
    rw [he, prod_union hdis, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod]
    congr 1
    · exact prod_congr rfl fun p _ => Nat.cast_pow _ _
    · apply prod_congr rfl
      intro p hp
      simp only [f, hd p hp, pow_one, primeNorm]
  have hpos : 0 < ∏ p ∈ S, primeNorm p ^ d p :=
    prod_pos fun p _ => pow_pos (primeNorm_pos p) _
  refine ⟨?_, s, hs, ?_⟩
  · apply Nat.cast_pos (α := ℝ) |>.mp
    rw [hsplit]
    exact mul_pos hpos (prod_pos fun p _ => primeNorm_pos p)
  · change (discriminantNorm x : ℝ) * (∏ p : S, primeNorm p.val ^ d p.val)⁻¹ = _
    rw [hsplit, prod_coe_sort (s := S) (f := fun p => primeNorm p ^ d p),
      mul_comm _ (∏ p ∈ S, primeNorm p ^ d p)⁻¹, ← mul_assoc, inv_mul_cancel₀ hpos.ne',
      one_mul]

end B0198.Arithmetic
