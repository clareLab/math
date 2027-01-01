module

public import B0198.Moment.Arith.CompositumBounds
public import B0198.Arithmetic.PrimeSquares

@[expose] public section

namespace B0198.Moment.Arith

open B0198.Arithmetic B0198.Twists NumberField B0198.Moment B0198.RamifiedCharacters
open scoped Classical

theorem log_absoluteDiscriminant_nonneg (K : Type*) [Field K] [NumberField K] :
    0 ≤ Real.log (absoluteDiscriminant K) := by
  apply Real.log_nonneg
  unfold absoluteDiscriminant
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero K)

theorem sum_log_primeNorm_union_le {F : Type*} [Field F] [NumberField F]
    (S R : Finset (PrimeIdeal F)) :
    ∑ p ∈ S ∪ R, Real.log (primeNorm p) ≤
      ∑ p ∈ S, Real.log (primeNorm p) + ∑ p ∈ R, (Real.log (primeNorm p) + 1) := by
  have hnn : ∀ p : PrimeIdeal F, 0 ≤ Real.log (primeNorm p) := fun p =>
    Real.log_nonneg (le_trans (by norm_num) (primeNorm_two_le p))
  have h1 := Finset.sum_union_inter (s₁ := S) (s₂ := R) (f := fun p => Real.log (primeNorm p))
  have h2 : 0 ≤ ∑ p ∈ S ∩ R, Real.log (primeNorm p) := Finset.sum_nonneg fun p _ => hnn p
  have h3 : ∑ p ∈ R, Real.log (primeNorm p) ≤ ∑ p ∈ R, (Real.log (primeNorm p) + 1) :=
    Finset.sum_le_sum fun p _ => by linarith
  linarith

theorem prefixFieldBounds_of_twoPowerDiscriminantBound (hd : TwoPowerDiscriminantBound) :
    PrefixFieldBounds := by
  intro D d k _ K₀ S' Adm
  have hTd := isStableLattice_of_mem_lowLattices D d.1.2
  have : IsGalois D.F K₀ := isGalois_residualField hTd
  obtain ⟨J, hJ⟩ := prefixCompositumBounds D d k
  refine ⟨J, fun E P η f hA => ?_, ?_⟩
  · exact prefixFieldStructure D d k E P η f hA.2.1 hA.2.2.1 hA.2.2.2
  intro ι _ _ E P η f R hι hA hR hRk T U
  obtain ⟨hfd, hgal, hK₀T, ⟨s, hs, hdeg⟩, hU, hCl⟩ := hJ ι E P η f R hι
    (fun i j => (hA i).2.1 j) (fun i j q hq hqP => (hA i).2.2.1 j q hq hqP)
    (fun i => (hA i).2.2.2) hR hRk
  refine ⟨hU, hCl, ?_⟩
  intro _ _ r
  have hTn : (⨆ i, prefixField d (η i) (f i) : IntermediateField D.F D.L).fixingSubgroup.Normal :=
    (InfiniteGalois.normal_iff_isGalois _).mpr hgal
  have hAin := fun q hq Q hQ hl => inertia_le_iSup_prefixField d E P η f R
    (fun i j q hq hqP => (hA i).2.2.1 j q hq hqP) (fun i => (hA i).2.2.2) hR hTn q hq Q hQ hl
  have hdy : ∀ q : PrimeIdeal D.F, (2 : 𝓞 D.F) ∈ q.asIdeal → q ∈ S' ∪ R := fun q h =>
    Finset.mem_union_left _ ((isEnlargedAll D).1 (D.dyadic q h))
  have hb := hd D.F D.L K₀ T hK₀T s hdeg (S' ∪ R) hdy hAin
  have ha := log_absoluteDiscriminant_nonneg K₀
  have hu := sum_log_primeNorm_union_le S' R
  have hnn : 0 ≤ ∑ p ∈ S' ∪ R, Real.log (primeNorm p) := Finset.sum_nonneg fun p _ =>
    Real.log_nonneg (le_trans (by norm_num) (primeNorm_two_le p))
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hF : (0 : ℝ) ≤ Module.finrank ℚ D.F := Nat.cast_nonneg _
  have hK : (0 : ℝ) ≤ Module.finrank D.F K₀ := Nat.cast_nonneg _
  have hp : (2 : ℝ) ^ s ≤ 2 ^ r := pow_le_pow_right₀ (by norm_num) hs
  have hm : ((s * 2 ^ (s - 1) : ℕ) : ℝ) ≤ ((r * 2 ^ (r - 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul hs (Nat.pow_le_pow_right two_pos (Nat.sub_le_sub_right hs 1))
  push_cast at hm
  have hc : 2 * Module.finrank ℚ D.F * Real.log 2 + ∑ p ∈ S' ∪ R, Real.log (primeNorm p) ≤
      3 * Module.finrank ℚ D.F * Real.log 2 + ∑ p ∈ S', Real.log (primeNorm p) +
        ∑ p ∈ R, (Real.log (primeNorm p) + 1) := by
    nlinarith
  have hc0 : 0 ≤ 2 * Module.finrank ℚ D.F * Real.log 2 + ∑ p ∈ S' ∪ R, Real.log (primeNorm p) :=
    by positivity
  have hm0 : (0 : ℝ) ≤ s * 2 ^ (s - 1) := by positivity
  refine hb.trans ?_
  have e1 : (2 : ℝ) ^ s * Real.log (absoluteDiscriminant K₀) ≤
      2 ^ r * Real.log (absoluteDiscriminant K₀) := mul_le_mul_of_nonneg_right hp ha
  have e2 : (s : ℝ) * 2 ^ (s - 1) * Module.finrank D.F K₀ *
      (2 * Module.finrank ℚ D.F * Real.log 2 + ∑ p ∈ S' ∪ R, Real.log (primeNorm p)) ≤
      r * 2 ^ (r - 1) * Module.finrank D.F K₀ *
        (3 * Module.finrank ℚ D.F * Real.log 2 + ∑ p ∈ S', Real.log (primeNorm p) +
          ∑ p ∈ R, (Real.log (primeNorm p) + 1)) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hm hK) hc hc0
      (mul_nonneg (le_trans hm0 hm) hK)
  linarith

end B0198.Moment.Arith
