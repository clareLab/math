module

public import B0199.Moment.Algebra.Residues
public import B0199.Moment.Algebra.Subsets
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

namespace B0199.Moment.Algebra

open Finset Polynomial

variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ} {Z : Module.End ℚ_[p] (SpaceP p n)}
  {T : AddSubgroup (SpaceP p n)} {S : Type} [Fintype S] [DecidableEq S]

theorem mobius_add {M : Type} [AddCommGroup M] (X Y : Cube S → M) (J : Finset S) :
    mobius (X + Y) J = mobius X J + mobius Y J := by
  simp [mobius, smul_add, sum_add_distrib]

theorem mobius_sub {M : Type} [AddCommGroup M] (X Y : Cube S → M) (J : Finset S) :
    mobius (X - Y) J = mobius X J - mobius Y J := by
  simp [mobius, smul_sub, sum_sub_distrib]

theorem mobius_mem {X : Cube S → SpaceP p n} {G : AddSubgroup (SpaceP p n)} (h : ∀ ε, X ε ∈ G)
    (J : Finset S) : mobius X J ∈ G :=
  G.sum_mem fun ε _ => G.zsmul_mem (h ε) _

set_option linter.unusedSectionVars false in
theorem prod_lam_mul (K : Finset S) (w : S → ℤ[X]) :
    ∏ s ∈ K, ((X : ℤ[X]) - 1) * w s = (X - 1) ^ K.card * ∏ s ∈ K, w s := by
  rw [prod_mul_distrib, prod_const]

set_option linter.unusedSectionVars false in
theorem cubeOperator_expand (Z A : Module.End ℚ_[p] (SpaceP p n)) (w : S → ℤ[X]) (ε : Cube S)
    (x : SpaceP p n) :
    cubeOperator Z A w ε x =
      ∑ K ∈ (cornerSet ε).powerset, (A * aeval Z (∏ s ∈ K, ((X : ℤ[X]) - 1) * w s)) x := by
  rw [cubeOperator, prod_one_add, map_sum, mul_sum, LinearMap.sum_apply]

theorem mobius_cubeOperator (Z A : Module.End ℚ_[p] (SpaceP p n)) (w : S → ℤ[X])
    (X' : Cube S → SpaceP p n) (J : Finset S) :
    mobius (fun ε => cubeOperator Z A w ε (X' ε)) J =
      ∑ K ∈ J.powerset, ∑ K' ∈ J.powerset with K ∪ K' = J,
        (A * aeval Z (∏ s ∈ K, ((X : ℤ[X]) - 1) * w s)) (mobius X' K') := by
  have e : (fun ε => cubeOperator Z A w ε (X' ε)) = fun ε =>
      ∑ K ∈ (cornerSet ε).powerset, ∑ K' ∈ (cornerSet ε).powerset,
        (A * aeval Z (∏ s ∈ K, ((X : ℤ[X]) - 1) * w s)) (mobius X' K') := by
    funext ε
    rw [cubeOperator_expand]
    refine sum_congr rfl fun K _ => ?_
    rw [cube_eq_sum_mobius X' ε, map_sum]
  rw [e, mobius_product]

set_option linter.deprecated false in
theorem term_mem (hZ : aeval Z (cyclotomic p ℚ_[p]) = 0) (hT : IsZStableLattice Z T)
    {A : Module.End ℚ_[p] (SpaceP p n)} (hA : ∀ x ∈ T, A x ∈ T) (hc : Commute A Z)
    (w : S → ℤ[X]) (K : Finset S) {k : ℕ} {y : SpaceP p n} (hy : y ∈ lamPowSet Z T k) :
    (A * aeval Z (∏ s ∈ K, ((X : ℤ[X]) - 1) * w s)) y ∈ lamPowSet Z T (K.card + k) := by
  rw [prod_lam_mul, map_mul, map_pow, map_sub, aeval_X, map_one, Module.End.mul_apply,
    Module.End.mul_apply]
  exact commute_mem_lamPowSet hZ hA hc _
    (lam_pow_mem_lamPowSet _ _ (aeval_mem_lamPowSet hZ hT _ k hy))

set_option linter.deprecated false in
theorem lamInv_term (hZ : aeval Z (cyclotomic p ℚ_[p]) = 0) {A : Module.End ℚ_[p] (SpaceP p n)}
    (hc : Commute A Z) (w : S → ℤ[X]) {K J : Finset S} (hK : K ⊆ J) (y : SpaceP p n) :
    (lamInv Z ^ J.card) ((A * aeval Z (∏ s ∈ K, ((X : ℤ[X]) - 1) * w s)) y) =
      A ((aeval Z (∏ s ∈ K, w s)) ((lamInv Z ^ (J \ K).card) y)) := by
  have hcard : J.card = (J \ K).card + K.card := by
    rw [card_sdiff_of_subset hK]
    have := card_le_card hK
    omega
  have cW : Commute (aeval Z (∏ s ∈ K, w s)) (lamInv Z) := commute_lamInv hZ (commute_aeval _)
  have cA : Commute A (lamInv Z) := commute_lamInv hZ hc
  rw [prod_lam_mul, map_mul, map_pow, map_sub, aeval_X, map_one, hcard, pow_add,
    Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply]
  rw [← Module.End.mul_apply (lamInv Z ^ K.card) A, ← (cA.pow_right _).eq, Module.End.mul_apply,
    lamInv_pow_apply hZ, ← Module.End.mul_apply (lamInv Z ^ (J \ K).card) A,
    ← (cA.pow_right _).eq, Module.End.mul_apply, ← Module.End.mul_apply (lamInv Z ^ _),
    ← (cW.pow_right _).eq, Module.End.mul_apply]

theorem commute_aeval_of {A : Module.End ℚ_[p] (SpaceP p n)} (hc : Commute A Z) (f : ℤ[X]) :
    Commute A (aeval Z f) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add]
    exact hf.add_right hg
  | monomial k a =>
    rw [aeval_monomial, algebraMap_int_eq, eq_intCast]
    exact (Int.cast_commute a A).symm.mul_right (hc.pow_right k)

set_option linter.deprecated false in
theorem booleanCoefficients : BooleanCoefficients := by
  intro p _ n Z T S _ _ hZ hT
  refine ⟨fun Xc Yc hX hY hnX hnY => ⟨fun J => ?_, ?_⟩, fun A w hA hc Xc hX hnX => ⟨?_, ?_, ?_⟩⟩
  · rw [mobius_add]
    exact (lamPowSet Z T J.card).add_mem (hnX J) (hnY J)
  · funext J
    simp only [residueB, Pi.add_apply]
    rw [mobius_add, map_add]
    exact toResidue_add ((mem_lamPowSet hZ _ _).mp (hnX J)) ((mem_lamPowSet hZ _ _).mp (hnY J))
  · intro ε
    rw [cubeOperator, Module.End.mul_apply]
    exact hA _ (aeval_int_mem hT _ (hX ε))
  · intro J
    rw [mobius_cubeOperator]
    refine (lamPowSet Z T J.card).sum_mem fun K hK => (lamPowSet Z T J.card).sum_mem
      fun K' hK' => ?_
    rw [mem_filter] at hK'
    refine lamPowSet_mono hT ?_ (term_mem hZ hT hA hc w K (hnX K'))
    rw [← hK'.2]
    exact card_union_le K K'
  · funext J
    have hsum : ∀ K ∈ J.powerset, ∑ K' ∈ J.powerset with K ∪ K' = J,
        (A * aeval Z (∏ s ∈ K, ((X : ℤ[X]) - 1) * w s)) (mobius Xc K') ∈ lamPowSet Z T J.card := by
      intro K _
      refine (lamPowSet Z T J.card).sum_mem fun K' hK' => ?_
      rw [mem_filter] at hK'
      refine lamPowSet_mono hT ?_ (term_mem hZ hT hA hc w K (hnX K'))
      rw [← hK'.2]
      exact card_union_le K K'
    have key : ∀ K ∈ J.powerset, toResidue Z T ((lamInv Z ^ J.card)
        (∑ K' ∈ J.powerset with K ∪ K' = J,
          (A * aeval Z (∏ s ∈ K, ((X : ℤ[X]) - 1) * w s)) (mobius Xc K'))) =
        (∏ i ∈ K, (w i).eval 1) • residueOp Z T A (residueB Z T Xc (J \ K)) := by
      intro K hK
      rw [mem_powerset] at hK
      rw [map_sum, toResidue_sum]
      · rw [sum_eq_single (J \ K)]
        · have hx' : (lamInv Z ^ (J \ K).card) (mobius Xc (J \ K)) ∈ T :=
            (mem_lamPowSet hZ _ _).mp (hnX _)
          rw [lamInv_term hZ hc w hK, ← Module.End.mul_apply A,
            (commute_aeval_of hc (∏ s ∈ K, w s)).eq, Module.End.mul_apply,
            toResidue_aeval hZ hT _ (hA _ hx'), ← residueOp_toResidue hZ hT hA hc hx', eval_prod]
          rfl
        · intro K' hK' hne
          rw [mem_filter, mem_powerset] at hK'
          apply toResidue_eq_zero hT
          have hne' : (K ∩ K').Nonempty := by
            rw [nonempty_iff_ne_empty]
            intro h0
            apply hne
            ext x
            simp only [mem_sdiff]
            constructor
            · intro hx
              refine ⟨hK'.1 hx, fun hxK => ?_⟩
              have : x ∈ K ∩ K' := mem_inter.mpr ⟨hxK, hx⟩
              rw [h0] at this
              exact notMem_empty x this
            · rintro ⟨hxJ, hxK⟩
              rw [← hK'.2, mem_union] at hxJ
              exact hxJ.resolve_left hxK
          have hc2 : J.card + 1 ≤ K.card + K'.card := by
            rw [← card_union_add_card_inter, hK'.2]
            have := hne'.card_pos
            omega
          have hm := lamPowSet_mono hT hc2 (term_mem hZ hT hA hc w K (hnX K'))
          obtain ⟨y, hy, hyy⟩ := hm
          simp only [LinearMap.toAddMonoidHom_coe] at hyy
          rw [← hyy, pow_succ, Module.End.mul_apply, lamInv_pow_apply hZ]
          exact ⟨y, hy, by simp⟩
        · intro h
          exfalso
          apply h
          rw [mem_filter, mem_powerset]
          exact ⟨sdiff_subset, union_sdiff_of_subset hK⟩
      · intro K' hK'
        rw [mem_filter] at hK'
        refine (mem_lamPowSet hZ _ _).mp (lamPowSet_mono hT ?_
          (term_mem hZ hT hA hc w K (hnX K')))
        rw [← hK'.2]
        exact card_union_le K K'
    simp only [residueB]
    rw [mobius_cubeOperator, map_sum, toResidue_sum _ _ fun K hK =>
      (mem_lamPowSet hZ _ _).mp (hsum K hK)]
    rw [sqAct]
    exact sum_congr rfl key

end B0199.Moment.Algebra
