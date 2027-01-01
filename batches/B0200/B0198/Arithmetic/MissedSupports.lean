module

public import B0198.Arithmetic.AvoidanceProduct
public import B0198.Arithmetic.SmallPrimeProducts

@[expose] public section

namespace B0198.Arithmetic

open Finset NumberField
open scoped Classical

variable {F K : Type*} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

noncomputable def missedSupports (X b : ℝ) (t : Finset (PrimeIdeal F)) (χ : RayCharacter K) :=
  (primesUpTo F X).powerset.filter fun s =>
    supportNorm s ≤ X ∧ smallPart b s = t ∧ (t.card : ℝ) ≤ b ^ (1 / 10 : ℝ) ∧ missesPrime b s χ

theorem missedSupports_bound {X b E : ℝ} (hx : 1 < X) (hb : 1 ≤ b)
    (hc : 2 * b ^ 9 ≤ Real.log X) (he : 0 < E)
    {t : Finset (PrimeIdeal F)} (ht : t ⊆ primesUpTo F (Real.exp (b ^ 8))) (χ : RayCharacter K)
    (hp : primeProduct (allowedPrimes (F := F) χ b X) ≤ E * Real.log X) :
    ((missedSupports X b t χ).card : ℝ) ≤
      2 * (1 + Module.finrank ℚ F * Real.log 4) * X * E / supportNorm t := by
  let A := missedSupports X b t χ
  let T := A.image (fun s => s \ t)
  let P := allowedPrimes (F := F) χ b X
  have hn := supportNorm_pos t
  have hx' := one_pos.trans hx
  have hl := Real.log_pos hx
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  by_cases h : (t.card : ℝ) ≤ b ^ (1 / 10 : ℝ)
  case neg =>
    have hz : A = ∅ := eq_empty_iff_forall_notMem.mpr fun s hs => h (mem_filter.mp hs).2.2.2.1
    change (A.card : ℝ) ≤ _
    rw [hz, card_empty, Nat.cast_zero]
    positivity
  have hs (s) (ha : s ∈ A) : t ⊆ s := by
    rw [← (mem_filter.mp ha).2.2.1]
    exact filter_subset _ _
  have hi : Set.InjOn (fun s => s \ t) A := by
    intro s ha u hu hed
    have hh := congrArg (· ∪ t) hed
    simpa only [sdiff_union_of_subset (hs _ ha), sdiff_union_of_subset (hs _ hu)] using hh
  have ht' : T ⊆ P.powerset := by
    intro u hu
    obtain ⟨s, ha, rfl⟩ := mem_image.mp hu
    obtain ⟨ha', _, heq, _, hm⟩ := mem_filter.mp ha
    apply mem_powerset.mpr
    intro p hu
    obtain ⟨hs, hnt⟩ := mem_sdiff.mp hu
    have hh : Real.exp (b ^ 8) < primeNorm p := by
      by_contra! hle
      exact hnt (heq ▸ (show p ∈ smallPart b s from mem_filter.mpr ⟨hs, hle⟩))
    exact mem_filter.mpr ⟨mem_powerset.mp ha' hs, hh, hm p hs hh⟩
  have hu (u) (hu : u ∈ T) : supportNorm u ≤ X / supportNorm t := by
    obtain ⟨s, ha, rfl⟩ := mem_image.mp hu
    rw [le_div_iff₀ hn, supportNorm, supportNorm, norm_supportIdeal, norm_supportIdeal,
      prod_sdiff (hs _ ha), ← norm_supportIdeal]
    exact (mem_filter.mp ha).2.1
  have hh := support_count_log_le P T ht' (div_pos hx' hn) hu
  have hlog : Real.log X / 2 ≤ Real.log (X / supportNorm t) := by
    rw [Real.log_div hx'.ne' hn.ne']
    linarith [smallPart_log_le hb ht h]
  have hcard : T.card = A.card := card_image_of_injOn hi
  rw [hcard] at hh
  apply le_of_mul_le_mul_right _ (half_pos hl)
  refine ((mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)).trans hh).trans ?_
  refine (mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq ?_
  ring

end B0198.Arithmetic
