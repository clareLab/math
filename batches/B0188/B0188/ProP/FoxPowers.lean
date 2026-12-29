module

public import B0188.ProP.FoxCovariance

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open MonoidAlgebra

universe u v w z

variable {G : Type v} [Group G] [TopologicalSpace G] {Q : Type z} [Group Q]
  {f : G →* Q} {t : Q →* G} {he : Function.RightInverse t f}
  {R : Type u} [Field R] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [CompactSpace f.ker] {p : ℕ} [Fact p.Prime] {X : Type w}
  {hp : (p : R) ∈ (⊥ : Ideal R)} {hG : IsProPGroup p G} {b : FreeProPBasis p f.ker X}

local notation "A" => completedGroupAlgebra G R

namespace FoxDerivatives

variable (D : FoxDerivatives f t he hp hG b)

theorem exists_deriv_mul_pow (U : OpenNormalSubgroup G) (J : Finset X) :
    ∃ n : ℕ, ∀ V : OpenNormalSubgroup G,
      subgroupIntersection f.ker V = subgroupIntersection f.ker U →
      ∀ x ∈ J, ∀ j : Q, ∀ a : A,
        quotientEvaluation R V (D.deriv x (a * groupElement R (t (j ^ (p ^ n))))) =
          quotientEvaluation R V (D.deriv x a * groupElement R (t (j ^ (p ^ n)))) := by
  obtain ⟨W, hw, hc⟩ := exists_kernelDerivative_conjugation (t := t) hp hG b U J
  obtain ⟨n, hn⟩ := hG.index W
  refine ⟨n, fun V hv x hx j a => ?_⟩
  have hm : t (j ^ (p ^ n)) ∈ W.toSubgroup := by
    rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.coe_mk', map_pow, map_pow, ← hn,
      Subgroup.index_eq_card, pow_card_eq_one']
  apply D.deriv_mul_section V x _ (hc x hx V hv _ hm)
  intro z
  let g := t (j ^ (p ^ n))
  have hg : QuotientGroup.mk' U.toSubgroup g = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (hw hm)
  have heq : QuotientGroup.mk' U.toSubgroup (z.val * g) =
      QuotientGroup.mk' U.toSubgroup (g * z.val) := by rw [map_mul, map_mul, hg, mul_one, one_mul]
  let c : f.ker := ⟨(z.val * g)⁻¹ * (g * z.val), by
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_mul, MonoidHom.mem_ker.mp z.property,
      one_mul, mul_one, inv_mul_cancel]⟩
  have hu : c ∈ subgroupIntersection f.ker U := by
    change (z.val * g)⁻¹ * (g * z.val) ∈ U.toSubgroup
    exact QuotientGroup.eq.mp heq
  have hcv : c ∈ subgroupIntersection f.ker V := by rw [hv]; exact hu
  change QuotientGroup.mk' V.toSubgroup z.val * QuotientGroup.mk' V.toSubgroup g =
    QuotientGroup.mk' V.toSubgroup g * QuotientGroup.mk' V.toSubgroup z.val
  rw [← map_mul, ← map_mul]
  exact QuotientGroup.eq.mpr hcv

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] in
theorem groupElement_sub_one_pow [CharP R p] (j : Q) (n : ℕ) :
    (groupElement R (t j) - 1) ^ (p ^ n) = groupElement R (t (j ^ (p ^ n))) - 1 := by
  refine Subtype.ext (funext fun U => ?_)
  have : CharP (MonoidAlgebra R (GroupQuotient U)) p :=
    charP_of_injective_algebraMap (algebraMap R (MonoidAlgebra R (GroupQuotient U))).injective p
  change quotientEvaluation R U ((groupElement R (t j) - 1) ^ (p ^ n)) =
    quotientEvaluation R U (groupElement R (t (j ^ (p ^ n))) - 1)
  rw [map_pow, map_sub, map_one, map_sub, map_one, quotientEvaluation_groupElement,
    quotientEvaluation_groupElement, map_pow, map_pow]
  generalize QuotientGroup.mk' U.toSubgroup (t j) = g
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_mul, ih, sub_pow_char_of_commute (p := p) (h := Commute.one_right _),
      single_pow, one_pow, one_pow, pow_mul]

theorem exists_deriv_mul_difference_pow [CharP R p] (U : OpenNormalSubgroup G) (J : Finset X) :
    ∃ n : ℕ, ∀ V : OpenNormalSubgroup G,
      subgroupIntersection f.ker V = subgroupIntersection f.ker U →
      ∀ x ∈ J, ∀ j : Q, ∀ m : ℕ, ∀ a : A,
        let z := groupElement R (t j) - 1
        quotientEvaluation R V (D.deriv x (a * z ^ (p ^ n * m))) =
          quotientEvaluation R V (D.deriv x a * z ^ (p ^ n * m)) := by
  obtain ⟨n, hn⟩ := D.exists_deriv_mul_pow U J
  refine ⟨n, fun V hv x hx j m a => ?_⟩
  dsimp only
  rw [pow_mul, groupElement_sub_one_pow (p := p)]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc, mul_sub, mul_one, map_sub, map_sub,
      hn V hv x hx j, ih, mul_sub, mul_one, map_sub, map_mul (quotientEvaluation R V), ih,
      ← map_mul]

end FoxDerivatives

end B0188
