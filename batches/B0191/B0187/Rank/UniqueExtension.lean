module

public import B0187.Rank.Intermediate
public import B0187.Rank.Embedding
public import B0187.Envelope.Realization

@[expose] public section

namespace B0187

noncomputable section

open Statements

variable {A B D : Type*} [Ring A] [Ring B] [Ring D] {r : RankFunction B}

theorem unique_extension_of_homeomorphism (hr : r.IsUnique) (f : B →+* D)
    (h : IsRankHomeomorphism f) :
    ∃ t : RankFunction D, t.IsUnique ∧ t.comap f = r := by
  obtain ⟨e, he, _⟩ := h
  let t := e.symm ⟨r, hr.1⟩
  have ht : e t = ⟨r, hr.1⟩ := e.apply_symm_apply _
  refine ⟨t.val, ⟨t.property, fun s hs => ?_⟩, (he t).symm.trans (congrArg Subtype.val ht)⟩
  have hst : (⟨s, hs⟩ : SylvesterRankSpace D) = t := by
    apply e.injective
    rw [ht]
    exact Subtype.ext (hr.2 _ (e ⟨s, hs⟩).property)
  exact congrArg Subtype.val hst

theorem faithful_comap_of_injective (hr : r.IsFaithful) (f : A →+* B)
    (hf : Function.Injective f) : (r.comap f).IsFaithful := by
  intro a ha
  have he : r 1 1 (Matrix.of fun _ _ => f a) = 0 := ha
  exact hf ((hr _ he).trans (map_zero f).symm)

theorem exists_unique_rank_subring (hv : IsVonNeumannRegular B)
    (hr : IsSylvesterRank r) (hf : r.IsFaithful) (hc : StrictRankComparison r)
    (f : A →+* B) (ha : Countable A) :
    ∃ S : Subring B, Countable S ∧ Set.range f ⊆ S ∧ IsVonNeumannRegular S ∧
      IsSimpleRing S ∧ (r.comap S.subtype).IsUnique ∧ (r.comap S.subtype).IsFaithful ∧
      StrictRankComparison (r.comap S.subtype) ∧
      ∀ x : S, x ∈ Set.center S → (x : B) ∈ Set.center B := by
  obtain ⟨S, hS, hsub, hreg, hcomp, hcent⟩ := exists_comparison_subring hv hc _
    (Set.countable_range f)
  have ht := isSylvesterRank_comap S.subtype hr
  have htf := faithful_comap_of_injective hf S.subtype Subtype.val_injective
  exact ⟨S, hS, hsub, hreg, isSimpleRing_of_strictRankComparison ht hcomp htf,
    isUnique_of_strictRankComparison ht hcomp, htf, hcomp, hcent⟩

variable {k : Type*} [Field k]

theorem isMatrixRealizable_of_isAlgebraRealizable [Algebra k B] (h : IsAlgebraRealizable k r) :
    IsMatrixRealizable k r := by
  obtain ⟨ω, n, θ, hn, ha, hm, _, h1, ht⟩ := h
  exact ⟨ω, n, θ, hn, ha, hm, h1, ht⟩

@[instance_reducible]
def algebraOfRange [Algebra k A] [Algebra k B] (f : A →ₐ[k] B) (S : Subring B)
    (hS : Set.range f ⊆ S) : Algebra k S :=
  RingHom.toAlgebra' ((algebraMap k B).codRestrict S
    fun c => hS ⟨algebraMap k A c, f.commutes c⟩)
    fun c x => Subtype.ext (Algebra.commutes c (x : B))

theorem exists_countable_dimension (k : Type*) [Field k] [Algebra k B] (h : Countable B) :
    HasCountableDimension k B := by
  obtain ⟨s, hs⟩ := exists_surjective_nat B
  exact ⟨s, by rw [Set.range_eq_univ.mpr hs, Submodule.span_univ]⟩

end

end B0187
