module

public import B0192.CrossedProduct.GroupExtension
public import B0192.CrossedProduct.Lewin
public import Mathlib.GroupTheory.QuotientGroup.Basic

public section

namespace B0192

universe u

variable {G H : Type u} [Group G] [Group H] {N : Subgroup G} [N.Normal]

theorem isHughesFreeEmbeddable_of_quotient (hn : IsHughesFreeEmbeddable N)
    (hq : IsHughesFreeEmbeddable (G ⧸ N)) : IsHughesFreeEmbeddable G := by
  refine ⟨isLocallyIndicable_of_quotient hn.1 hq.1, fun K _ X => ?_⟩
  exact hasHughesFree_of_quotient X (X.hasHughesFree_of_restrict N (hn.2 _ _)) hq

theorem isHughesFreeEmbeddable_of_injective (f : H →* G) (hf : Function.Injective f)
    (hg : IsHereditarilyHughesFreeEmbeddable G) : IsHughesFreeEmbeddable H :=
  isHughesFreeEmbeddable_of_mulEquiv (MonoidHom.ofInjective hf).symm (hg f.range)

theorem isHereditarilyHughesFreeEmbeddable_of_injective (f : H →* G)
    (hf : Function.Injective f) (hg : IsHereditarilyHughesFreeEmbeddable G) :
    IsHereditarilyHughesFreeEmbeddable H := fun L =>
  isHughesFreeEmbeddable_of_injective (f.comp L.subtype) (hf.comp L.subtype_injective) hg

theorem isHereditarilyHughesFreeEmbeddable_of_ker (f : G →* H)
    (hn : IsHereditarilyHughesFreeEmbeddable f.ker)
    (hh : IsHereditarilyHughesFreeEmbeddable H) : IsHereditarilyHughesFreeEmbeddable G := by
  intro L
  let p := f.comp L.subtype
  let t : p.ker →* f.ker := (L.subtype.comp p.ker.subtype).codRestrict f.ker fun x => x.2
  have ht : Function.Injective t := fun a b h =>
    Subtype.ext (Subtype.ext (congrArg (fun x : f.ker => (x : G)) h))
  exact isHughesFreeEmbeddable_of_quotient (isHughesFreeEmbeddable_of_injective t ht hn)
    (isHughesFreeEmbeddable_of_mulEquiv (QuotientGroup.quotientKerEquivRange p).symm (hh _))

theorem extensionClosure : ExtensionClosure.{u} := by
  intro G _ N _
  refine ⟨isHughesFreeEmbeddable_of_quotient, fun hn hq => ?_⟩
  exact isHereditarilyHughesFreeEmbeddable_of_ker (QuotientGroup.mk' N)
    (by rwa [QuotientGroup.ker_mk']) hq

theorem directedUnionClosure : DirectedUnionClosure.{u} := by
  intro G ι _ _ H hd ht
  have hs (s : Set G) (hf : s.Finite) : ∃ i, s ⊆ H i := by
    induction s, hf using Set.Finite.induction_on with
    | empty => exact ⟨Classical.arbitrary ι, Set.empty_subset _⟩
    | @insert x s _ _ ih =>
      obtain ⟨i, hi⟩ := ih
      obtain ⟨j, hj⟩ := (Subgroup.mem_iSup_of_directed hd).mp
        (show x ∈ ⨆ i, H i by rw [ht]; exact Subgroup.mem_top _)
      obtain ⟨k, hk, hk'⟩ := hd i j
      exact ⟨k, Set.insert_subset (hk' hj) (fun _ hx => hk (hi hx))⟩
  have hm (M : Subgroup G) (hf : M.FG) : ∃ i, M ≤ H i := by
    obtain ⟨s, rfl, h⟩ := (Subgroup.fg_iff M).mp hf
    obtain ⟨i, hi⟩ := hs s h
    exact ⟨i, (Subgroup.closure_le _).mpr hi⟩
  constructor
  · intro h
    apply isHughesFreeEmbeddable_of_cofinal
    intro M hf
    obtain ⟨i, hi⟩ := hm M hf
    exact ⟨_, hi, h i⟩
  · intro h
    apply isHereditarilyHughesFreeEmbeddable_of_cofinal
    intro M hf
    obtain ⟨i, hi⟩ := hm M hf
    exact ⟨_, hi, h i⟩

end B0192
