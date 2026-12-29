module

public import B0183.ProP.BasisEvaluation
public import B0176.Series.WeakDimension
public import Mathlib.Algebra.Group.TransferInstance
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

open B0176 B0176.Series

noncomputable section

namespace B0183

open MonoidAlgebra

universe u v w

namespace Series.NilpotentFamily

variable {R : Type u} [CommRing R] {I : Ideal R} {S : Type v} [Ring S] [Algebra R S]
  {X : Type w}

theorem term_letter (y : NilpotentFamily I S X) (x : X) (n : ℕ) :
    y.term n (letter x : Series R X) = if n = 1 then y.elem x else 0 := by
  classical
  unfold term
  by_cases hx : x ∈ y.support
  · split_ifs with hn
    · subst hn
      rw [Finset.sum_eq_single [x]]
      · simp [letter]
      · intro w _ hw
        simp [letter, hw]
      · intro h
        exact absurd (mem_words.mpr ⟨rfl, by simpa using hx⟩) h
    · refine Finset.sum_eq_zero fun w hw => ?_
      have hne : w ≠ [x] := fun h => hn (by rw [← (mem_words.mp hw).1, h]; rfl)
      simp [letter, hne]
  · rw [y.eq_zero x hx, ite_self]
    refine Finset.sum_eq_zero fun w hw => ?_
    have hne : w ≠ [x] := fun h => hx ((mem_words.mp hw).2 x (by simp [h]))
    simp [letter, hne]

theorem partialSum_letter (y : NilpotentFamily I S X) (x : X) {N : ℕ} (hN : 2 ≤ N) :
    y.partialSum N (letter x : Series R X) = y.elem x := by
  unfold partialSum
  simp only [term_letter]
  rw [Finset.sum_ite_eq' (Finset.range N) 1 (fun _ => y.elem x),
    ite_eq_left (Finset.mem_range.mpr (by omega))]

variable [IsAdicComplete I S]

theorem eval_letter (y : NilpotentFamily I S X) (x : X) :
    y.eval (letter x : Series R X) = y.elem x := by
  refine (y.eq_evalFun fun h => ⟨max (y.bound h) 2, le_max_left _ _, ?_⟩).symm
  rw [partialSum_letter y x (le_max_right _ _), sub_self]
  exact zero_mem _

end Series.NilpotentFamily

variable {G : Type v} [Group G] [TopologicalSpace G] {p : ℕ} [Fact p.Prime] {X : Type w}

theorem FreeProPBasis.existsUnique_hom (b : FreeProPBasis p G X) {P : Type u} [Group P]
    [Finite P] (hP : IsPGroup p P) (f : X → P) (hf : {i | f i ≠ 1}.Finite) :
    ∃! h : G →* P, IsOpen (h.ker : Set G) ∧ ∀ i, h (b.generators i) = f i := by
  obtain ⟨e, he⟩ := IsPGroup.iff_card.mp hP
  let σ : P ≃ Fin (Nat.card P) := Finite.equivFin P
  let _ : Group (Fin (Nat.card P)) := σ.symm.group
  let τ : Fin (Nat.card P) →* P :=
    { toFun := σ.symm
      map_one' := σ.symm_apply_apply 1
      map_mul' := fun x y => σ.symm_apply_apply _ }
  let τ' : P →* Fin (Nat.card P) :=
    { toFun := σ
      map_one' := rfl
      map_mul' := fun x y => by
        show σ (x * y) = σ (σ.symm (σ x) * σ.symm (σ y))
        rw [σ.symm_apply_apply, σ.symm_apply_apply] }
  have hτ : Function.Injective τ := σ.symm.injective
  have hτ' : Function.Injective τ' := σ.injective
  obtain ⟨h0, ⟨ho, hv⟩, hu⟩ := b.universal (Nat.card P) ⟨e, he⟩ (fun i => τ' (f i))
    (hf.subset fun i hi h => hi (by rw [h]; exact map_one τ'))
  refine ⟨τ.comp h0, ⟨?_, fun i => ?_⟩, fun φ ⟨hφo, hφv⟩ => ?_⟩
  · have hker : ((τ.comp h0).ker : Set G) = h0.ker := by
      ext g
      simp only [SetLike.mem_coe, MonoidHom.mem_ker, MonoidHom.comp_apply]
      exact ⟨fun h => hτ (by rw [h, map_one]), fun h => by rw [h, map_one]⟩
    rw [hker]
    exact ho
  · show τ (h0 _) = f i
    rw [hv]
    exact σ.symm_apply_apply (f i)
  · have hker' : ((τ'.comp φ).ker : Set G) = φ.ker := by
      ext g
      simp only [SetLike.mem_coe, MonoidHom.mem_ker, MonoidHom.comp_apply]
      exact ⟨fun h => hτ' (by rw [h, map_one]), fun h => by rw [h, map_one]⟩
    have h1 : τ'.comp φ = h0 := hu _ ⟨by rw [hker']; exact hφo, fun i => by
      rw [MonoidHom.comp_apply, hφv]⟩
    ext g
    apply hτ'
    show τ' (φ g) = τ' (τ (h0 g))
    rw [← MonoidHom.comp_apply τ' φ, h1]
    exact (σ.apply_symm_apply _).symm

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G]

theorem FreeProPBasis.mem_closure (hG : IsProPGroup p G) (b : FreeProPBasis p G X)
    (U : OpenNormalSubgroup G) (c : GroupQuotient U) :
    c ∈ Subgroup.closure
      (Set.range fun x => (QuotientGroup.mk (b.generators x) : GroupQuotient U)) := by
  set H := Subgroup.closure
    (Set.range fun x => (QuotientGroup.mk (b.generators x) : GroupQuotient U))
  have hH : IsPGroup p H := (hG.isPGroup_quotient U).to_subgroup H
  let f : X → H := fun i => ⟨QuotientGroup.mk (b.generators i), Subgroup.subset_closure ⟨i, rfl⟩⟩
  have hsub : ∀ i, (QuotientGroup.mk (b.generators i) : GroupQuotient U) ≠ 1 →
      b.generators i ∉ U := fun i hi hU => hi ((QuotientGroup.eq_one_iff _).mpr hU)
  have hf : {i | f i ≠ 1}.Finite :=
    (b.converges U).subset fun i hi => hsub i fun h => hi (Subtype.ext h)
  obtain ⟨h0, ⟨ho, hv⟩, -⟩ := b.existsUnique_hom hH f hf
  obtain ⟨φ, -, hu⟩ := b.existsUnique_hom (hG.isPGroup_quotient U)
    (fun i => (QuotientGroup.mk (b.generators i) : GroupQuotient U))
    ((b.converges U).subset fun i hi => hsub i hi)
  have e1 : H.subtype.comp h0 = φ := by
    refine hu _ ⟨?_, fun i => ?_⟩
    · have : ((H.subtype.comp h0).ker : Set G) = h0.ker := by
        ext g
        simp only [SetLike.mem_coe, MonoidHom.mem_ker, MonoidHom.comp_apply]
        exact ⟨fun h => H.subtype_injective (by rw [h, map_one]), fun h => by rw [h, map_one]⟩
      rw [this]
      exact ho
    · rw [MonoidHom.comp_apply, hv]
      rfl
  have e2 : QuotientGroup.mk' U.toSubgroup = φ := by
    refine hu _ ⟨?_, fun i => rfl⟩
    rw [QuotientGroup.ker_mk']
    exact U.isOpen
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective U.toSubgroup c
  have : QuotientGroup.mk' U.toSubgroup g = H.subtype (h0 g) := by
    rw [e2, ← e1]
    rfl
  rw [this]
  exact (h0 g).2

variable {R : Type u} [CommRing R] (I : Ideal R) [IsAdicComplete I R] (hp : (p : R) ∈ I)
  (hG : IsProPGroup p G) (b : FreeProPBasis p G X)

theorem quotientSeriesEval_letter (U : OpenNormalSubgroup G) (x : X) :
    quotientSeriesEval I hp hG b U (Series.letter x) =
      single (QuotientGroup.mk (b.generators x) : GroupQuotient U) 1 - 1 :=
  Series.NilpotentFamily.eval_letter _ x

theorem quotientSeriesEval_surjective (U : OpenNormalSubgroup G) :
    Function.Surjective (quotientSeriesEval I hp hG b U) := by
  set Φ := quotientSeriesEval I hp hG b U
  have hcard : ∀ c : GroupQuotient U, c ^ (Nat.card (GroupQuotient U) - 1) = c⁻¹ := fun c => by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_succ, Nat.sub_add_cancel Nat.card_pos]
    exact pow_card_eq_one'
  let H : Subgroup (GroupQuotient U) :=
    { carrier := {c | single c (1 : R) ∈ Φ.range}
      mul_mem' := fun {c d} hc hd => by
        show single (c * d) (1 : R) ∈ Φ.range
        rw [← mul_one (1 : R), ← single_mul_single]
        exact Φ.range.mul_mem hc hd
      one_mem' := by
        show single 1 (1 : R) ∈ Φ.range
        rw [← one_def]
        exact Φ.range.one_mem
      inv_mem' := fun {c} hc => by
        show single c⁻¹ (1 : R) ∈ Φ.range
        have h1 := Φ.range.pow_mem hc (Nat.card (GroupQuotient U) - 1)
        rwa [single_pow, one_pow, hcard] at h1 }
  have hH : ∀ c : GroupQuotient U, c ∈ H := by
    intro c
    refine (Subgroup.closure_le H).mpr ?_ (b.mem_closure hG U c)
    rintro _ ⟨x, rfl⟩
    refine ⟨1 + Series.letter x, ?_⟩
    rw [map_add, map_one, quotientSeriesEval_letter, add_sub_cancel]
  have hsmul : ∀ (r : R) (z : MonoidAlgebra R (GroupQuotient U)), z ∈ Φ.range →
      r • z ∈ Φ.range := by
    rintro r _ ⟨s, rfl⟩
    exact ⟨Series.C r * s, by rw [map_mul, quotientSeriesEval_C, ← Algebra.smul_def]⟩
  intro z
  have hz : z ∈ Φ.range := by
    rw [eq_sum_smul_single z]
    exact Φ.range.sum_mem fun c _ => hsmul _ _ (hH c)
  exact hz

end B0183
