module

public import B0188.ProP.FoxNormalization

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open MonoidAlgebra

universe u v w z

variable {R : Type u} [Field R] {E : Type v} [AddCommGroup E] [Module R E]
  {c h : ℕ} (L : E →ₗ[R] Fin c → R)

def sectionPolynomial {B : Type*} [Ring B] [Algebra R B] (z : B) (d : Fin h → E)
    (j : Fin c) : B :=
  ∑ r, L (d r) j • z ^ r.val

theorem sectionPolynomial_succ {B : Type*} [Ring B] [Algebra R B] (z : B)
    (d : Fin (h + 1) → E) (j : Fin c) :
    sectionPolynomial L z d j = L (d 0) j • (1 : B) +
      sectionPolynomial L z (d ∘ Fin.succ) j * z := by
  unfold sectionPolynomial
  rw [Fin.sum_univ_succ, Finset.sum_mul]
  simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ, smul_mul_assoc, Function.comp_apply]

theorem exists_sectionPolynomial_factor {B : Type*} [Ring B] [Algebra R B] (z : B)
    (d : Fin h → E) (hd : d ≠ 0) :
    ∃ e k : ℕ, k + 1 + e = h ∧ ∃ w : Fin (k + 1) → E, w 0 ≠ 0 ∧
      ∀ j, sectionPolynomial L z d j = sectionPolynomial L z w j * z ^ e := by
  induction h with
  | zero => exact (hd (Subsingleton.elim _ _)).elim
  | succ h ih =>
    by_cases h0 : d 0 = 0
    · have ht : d ∘ Fin.succ ≠ 0 := by
        intro he
        apply hd
        funext i
        exact Fin.cases h0 (fun j => congrFun he j) i
      obtain ⟨e, k, hk, w, hw, he⟩ := ih _ ht
      refine ⟨e + 1, k, by omega, w, hw, fun j => ?_⟩
      rw [sectionPolynomial_succ, h0, map_zero, Pi.zero_apply, zero_smul, zero_add, he,
        pow_succ, mul_assoc]
    · exact ⟨0, h, rfl, d, h0, fun j => by rw [pow_zero, mul_one]⟩

def sectionCoefficients (H : Type w) [Group H] (g : H) (h : ℕ) :
    (Fin h → E) →ₗ[R] Fin c → H → R where
  toFun d j := (sectionPolynomial L (single g (1 : R) - 1) d j).coeff
  map_add' d e := by
    funext j q
    simp only [sectionPolynomial, Pi.add_apply, map_add, add_smul, Finset.sum_add_distrib,
      coeff_add, Finsupp.add_apply]
  map_smul' a d := by
    funext j q
    simp only [sectionPolynomial, Pi.smul_apply, map_smul, smul_eq_mul, mul_smul,
      ← Finset.smul_sum, coeff_smul_apply, RingHom.id_apply]

variable {G : Type w} [Group G] [TopologicalSpace G] {Q : Type z} [Group Q]
  {f : G →* Q} {t : Q →* G} {W : OpenNormalSubgroup G} (S : SectionQuotient f t W)
  [Fintype S.proj.range]

theorem quotientEvaluation_sectionPolynomial (l : S.proj.range → Q)
    (hl : ∀ q, QuotientGroup.mk' W.toSubgroup (t (l q)) = q.val)
    (g : S.proj.range) (j : Q) (hj : QuotientGroup.mk' W.toSubgroup (t j) = g.val)
    (d : Fin h → E) (i : Fin c) :
    quotientEvaluation R W (∑ q, sectionCoefficients L S.proj.range g h d i q •
      groupElement R (t (l q))) =
      quotientEvaluation R W (sectionPolynomial L (groupElement R (t j) - 1) d i) := by
  let ψ := mapDomainAlgHom R R S.proj.range.subtype
  let z := single g (1 : R) - 1
  trans ψ (sectionPolynomial L z d i)
  · conv_rhs => rw [eq_sum_univ_smul_single (sectionPolynomial L z d i)]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_smul, map_smul, quotientEvaluation_groupElement, hl]
    simp only [ψ, mapDomainAlgHom_apply, mapDomain_single]
    rfl
  · have he : ψ z = quotientEvaluation R W (groupElement R (t j) - 1) := by
      simp only [ψ, z, map_sub, map_one, quotientEvaluation_groupElement, hj,
        mapDomainAlgHom_apply, mapDomain_single]
      rfl
    simp only [sectionPolynomial, map_sum, map_smul, map_pow, he]

end B0188
