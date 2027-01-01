module

public import B0198.RamifiedCharacters.Defs
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.LocallyConstant.Basic

public section

namespace B0198.RamifiedCharacters

variable {K X A : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [ZeroDimensionalSpace K] [AddCommGroup A]

theorem odd_translation_sum [TopologicalSpace X] [CompactSpace X]
    (odd : oddFiniteQuotients K) (f : X → K → A)
    (hf : IsLocallyConstant (Function.uncurry f)) :
    ∃ (I : Type) (_ : Fintype I) (s : I → K), Odd (Fintype.card I) ∧
      ∀ x k, ∑ i, f x (k * s i) = ∑ i, f x (s i) := by
  classical
  let U := {p : (X × K) × K | f p.1.1 (p.1.2 * p.2) = f p.1.1 p.1.2}
  have op : IsOpen U := by
    have a := hf.comp_continuous (show Continuous
      (fun p : (X × K) × K => (p.1.1, p.1.2 * p.2)) by fun_prop)
    have b := hf.comp_continuous (continuous_fst (Y := K))
    exact (a.prodMk b) {p | p.1 = p.2}
  obtain ⟨_, V, _, ov, hu, hv, h⟩ := generalized_tube_lemma isCompact_univ
    (isCompact_singleton (x := (1 : K))) op (by
      rintro ⟨⟨x, k⟩, t⟩ ⟨_, ht⟩
      change t = 1 at ht
      change f x (k * t) = f x k
      rw [ht, mul_one])
  obtain ⟨N, sub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    ov (hv rfl)
  let Q := K ⧸ N.toSubgroup
  let q : K →* Q := QuotientGroup.mk' N.toSubgroup
  let _ : Fintype Q := Fintype.ofFinite _
  have cq : Continuous q := continuous_quotient_mk'
  have lq : IsLocallyConstant q := (IsLocallyConstant.of_discrete id).comp_continuous cq
  have sq : Function.Surjective q := QuotientGroup.mk'_surjective _
  obtain ⟨s, hs⟩ := sq.hasRightInverse
  have card := odd Q q lq sq
  rw [Nat.card_eq_fintype_card] at card
  refine ⟨Q, inferInstance, s, card, fun x k => ?_⟩
  have eq (a b : K) (e : q a = q b) : f x a = f x b := by
    have n : b⁻¹ * a ∈ N.toSubgroup := by
      apply (QuotientGroup.eq_one_iff _).mp
      change q (b⁻¹ * a) = 1
      rw [map_mul, map_inv, e, inv_mul_cancel]
    have r : f x (b * (b⁻¹ * a)) = f x b :=
      h (show ((x, b), b⁻¹ * a) ∈ _ from ⟨hu (Set.mem_univ _), sub n⟩)
    rwa [mul_inv_cancel_left] at r
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulLeft (q k)) (fun i => f x (s i)))
  exact Finset.sum_congr rfl fun i _ => eq _ _ (by rw [map_mul, hs i, hs]; rfl)

theorem odd_hom_zero (odd : oddFiniteQuotients K)
    (inj : ∀ n : ℕ, Odd n → Function.Injective (fun a : A => n • a))
    (f : K → A) (hf : IsLocallyConstant f) (add : ∀ a b, f (a * b) = f a + f b)
    (k : K) : f k = 0 := by
  obtain ⟨I, inst, s, card, eq⟩ := odd_translation_sum odd (fun _ : K => f)
    (hf.comp_continuous continuous_snd)
  have e := eq 1 k
  simp only [add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ] at e
  apply inj _ card
  simpa using add_right_cancel (e.trans (zero_add _).symm)

end B0198.RamifiedCharacters
