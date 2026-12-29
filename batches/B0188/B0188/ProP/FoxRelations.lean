module

public import B0188.ProP.SectionVanishing

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open MonoidAlgebra

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {p : ℕ} [Fact p.Prime] {X : Type w} {R : Type u} [Field R]
  {f : G →* Multiplicative ℤ_[p]} {t : Multiplicative ℤ_[p] →* G} [CompactSpace f.ker]
  {he : Function.RightInverse t f} {hp : (p : R) ∈ (⊥ : Ideal R)}
  {hG : IsProPGroup p G} {b : FreeProPBasis p f.ker X}

local notation "A" => completedGroupAlgebra G R
local notation "π" => quotientEvaluation R

namespace FoxDerivatives

variable (D : FoxDerivatives f t he hp hG b)

abbrev kernelDifference (R : Type u) [Field R] (b : FreeProPBasis p f.ker X) (x : X) :
    completedGroupAlgebra G R :=
  groupElement R (b.generators x).val - 1

abbrev sectionDifference (R : Type u) [Field R] (t : Multiplicative ℤ_[p] →* G) :
    completedGroupAlgebra G R :=
  groupElement R (t (Multiplicative.ofAdd 1)) - 1

local notation "Y" => kernelDifference R b
local notation "z" => sectionDifference R t

theorem proj_kernelDifference (i : X) : D.proj (Y i) = 0 := by
  rw [kernelDifference, map_sub, D.proj_apply, D.proj_one,
    MonoidHom.mem_ker.mp (b.generators i).property, map_one, groupElement_one, sub_self]

theorem proj_kernelSum (J : Finset X) (c : X → A) :
    D.proj (∑ i ∈ J, c i * Y i) = 0 := by
  simp only [map_sum, D.proj_mul, D.proj_kernelDifference, mul_zero, Finset.sum_const_zero]

theorem deriv_kernelSum (J : Finset X) (c : X → A) (i : X) (hi : i ∈ J) :
    D.deriv i (∑ j ∈ J, c j * Y j) = c i := by
  classical
  simp only [map_sum, kernelDifference, D.deriv_mul_generator]
  rw [Finset.sum_ite_eq_of_mem J i (fun j => c j) hi]

theorem deriv_kernelSum_mul (J : Finset X) (c : X → A) (i : X) (u : A) :
    D.deriv i ((∑ j ∈ J, c j * Y j) * u) =
      ∑ j ∈ J, c j * D.deriv i (Y j * u) := by
  rw [Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, D.deriv_mul_of_proj_eq_zero _ _ _ (by
    rw [D.proj_mul, D.proj_kernelDifference, zero_mul])]

theorem exists_deriv_quotient (U : OpenNormalSubgroup G) (I : Finset X) :
    ∃ V : OpenNormalSubgroup G, V ≤ U ∧ ∀ i ∈ I, ∀ a c : A, π V a = π V c →
      π U (D.deriv i a) = π U (D.deriv i c) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨U, le_rfl, by simp⟩
  | @insert i I _ ih =>
    obtain ⟨V, hv, hV⟩ := ih
    obtain ⟨W, hw⟩ := D.continuous_deriv i U
    refine ⟨V ⊓ W, inf_le_left.trans hv, fun j hj a c e => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hw _ _ (quotientEvaluation_eq_of_le inf_le_right e)
    · exact hV j hj _ _ (quotientEvaluation_eq_of_le inf_le_left e)

theorem exists_proj_quotient [CharP R p] (hf : Continuous (t.comp f)) (ht : Continuous t)
    (V : OpenNormalSubgroup G) :
    ∃ W : OpenNormalSubgroup G, W ≤ V ∧ ∀ a c : A, D.proj c = 0 →
      π W (a * z + c) = 0 → π V (D.proj a) = 0 := by
  obtain ⟨l, hl⟩ := hG.index V
  obtain ⟨n, hn, B, hb, hB⟩ := D.exists_padic_quotients hf V ht ∅ l
  obtain ⟨m, hm, U, W, hu, hw, S, g, hg, hcard, _⟩ := hB 1
  have hle : W ≤ V := hw.trans (hu.trans hb)
  refine ⟨W, hle, fun a c hc e => ?_⟩
  have hs : sectionEvaluation S R (a * z + c) = 0 := by
    rw [sectionEvaluation, AlgHom.comp_apply, e, map_zero]
  have hsc : sectionEvaluation S R c = 0 := by
    have hh := D.quotientEvaluation_proj S c
    rw [hc, map_zero] at hh
    have hmap := congrArg (mapDomainAlgHom R R S.proj.rangeRestrict) hh.symm
    rw [map_zero] at hmap
    refine Eq.trans ?_ hmap
    generalize sectionEvaluation S R c = x
    rw [← sum_coeff_single x, Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mapDomainAlgHom_apply, mapDomain_single, S.rightInverse he i]
  rw [map_add, hsc, add_zero] at hs
  refine D.proj_eq_zero_of_sectionEvaluation V ht hle S g hg (e := 1) hl ?_ a ?_
  · rw [hcard, add_comm 1]
    exact Nat.succ_le_of_lt (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (by omega))
  · rw [pow_one]
    exact hs

end FoxDerivatives

end B0188
