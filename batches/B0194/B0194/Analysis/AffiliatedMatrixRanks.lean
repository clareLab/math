module

public import B0194.Analysis.AffiliatedConvolution
public import B0194.Rank.MoorePenrose

@[expose] public noncomputable section

namespace B0194.GroupVonNeumannAlgebra

open ContinuousLinearMap
open scoped InnerProductSpace InnerProduct

universe u

variable {G : Type*} [Group G] {n : ℕ}

theorem map_finite_sum {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (x : Fin n → R) :
    f (∑ i, x i) = ∑ i, f (x i) := map_sum _ _ _

theorem eq_zero_of_sum_mul_adj (x : Fin n → Bounded G)
    (hx : ∑ i, x i * adj (x i) = 0) (i : Fin n) : x i = 0 := by
  have he (v : L2 (Fin 1 × G)) :
      ∑ j, (x j).val (((x j).val†) v) = 0 := by
    have hh := congrArg (groupVonNeumannAlgebra _ _).subtype hx
    rw [map_finite_sum, map_zero] at hh
    have hh' := congrArg (fun T : L2 (Fin 1 × G) →L[ℂ] L2 (Fin 1 × G) => T v) hh
    rw [sum_apply] at hh'
    exact hh'
  have hz : (x i).val† = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    have hs : ∑ j, ‖((x j).val†) v‖ ^ 2 = 0 := by
      simp_rw [← re_inner_gram, adjoint_adjoint]
      rw [← map_sum, ← sum_inner, he, inner_zero_left, map_zero]
    exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hs i (Finset.mem_univ _)))
  apply Subtype.ext
  rw [← adjoint_adjoint (x i).val, hz, map_zero]
  rfl

theorem eq_zero_of_sum_mul_star (x : Fin n → Unbounded G)
    (hx : ∑ i, x i * star (x i) = 0) (i : Fin n) : x i = 0 := by
  obtain ⟨S, hs, he⟩ := finite_denominator x Finset.univ
  choose A ha using fun i => he i (Finset.mem_univ _)
  have hz : ∑ j, A j * adj (A j) = 0 := by
    apply inclusion_injective
    rw [map_finite_sum, map_zero]
    have hstar (a : Bounded G) : inclusion (adj a) = star (inclusion a) :=
      (involution_inclusion a).symm
    simp only [map_mul, hstar, ← ha, star_mul, mul_assoc]
    have hh := congrArg (fun z => inclusion S * (z * star (inclusion S))) hx
    rw [Finset.sum_mul, Finset.mul_sum, zero_mul, mul_zero] at hh
    simpa only [mul_assoc] using hh
  apply hs.mul_left_cancel
  rw [ha, eq_zero_of_sum_mul_adj A hz i, map_zero, mul_zero]

theorem isAffiliatedRing (G : Type*) [Group G] : IsAffiliatedRing G (groupAlgebra G) := by
  refine ⟨groupVonNeumannAlgebra (Fin 1) G, inclusion, convolutionHom G, ?_,
    inclusion_injective, fun A => ⟨adj A, rfl, (involution_inclusion A).symm⟩,
    ?_, ?_, fun _ _ => convolveCLM_apply _ _, rfl⟩
  · intro T
    change CommutesWithRightTranslations T ↔ _
    constructor
    · intro ht g x y hy i h
      have he : y = rightTranslate g x := lp.ext (funext fun p => hy p.1 p.2)
      rw [he, ht]
      rfl
    intro ht g x
    exact lp.ext (funext fun p => ht g x _ (fun _ _ => rfl) p.1 p.2)
  · intro A
    exact (isUnit_inclusion_iff A).trans (LinearMap.ker_eq_bot (f := A.val.toLinearMap))
  · intro x
    obtain ⟨S, A, hs, he⟩ := exists_denominator x
    exact ⟨S, A, LinearMap.ker_eq_bot.mp hs, he⟩

theorem affiliatedMatrixRanks : Statements.AffiliatedMatrixRanks.{u} := by
  intro G _
  refine ⟨Unbounded G, inferInstance, inferInstance, groupAlgebra G, affiliatedRank G,
    isAffiliatedRing G, groupAlgebra_injective, fun _ _ => affiliatedRank_faithful,
    fun _ _ => affiliatedRank_groupAlgebra, ?_, fun _ => isUnit_iff_rank,
    integralRanks_iff_divisionClosure G⟩
  exact moorePenroseInverses (Unbounded G) exists_inner_inverse
    (fun _ => eq_zero_of_sum_mul_star)

end B0194.GroupVonNeumannAlgebra
