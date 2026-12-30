module

public import B0194.Rank.IntegralPreimages

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace PPSubspace

universe u

variable {F G : Type u} [Group F] [Group G]

namespace FreePermutationExtension

theorem separates_inclusion (i : F →* G) (x : Extension i.range)
    (hx : x ∉ ((sectionHom i.range).comp i).range) :
    ∃ ψ : Extension i.range →* Extension i.range, Function.Injective ψ ∧
      ψ.comp ((sectionHom i.range).comp i) = (sectionHom i.range).comp i ∧
      (∀ y, (ψ y).right = y.right) ∧ x ∉ ψ.range := by
  have hm : x.left ≠ 1 ∨ x.right ∉ i.range := by
    by_cases h : x.left = 1
    · right
      rintro ⟨g, hg⟩
      exact hx ⟨g, SemidirectProduct.ext h.symm hg⟩
    exact Or.inl h
  obtain ⟨ψ, hp, hf, he, hn⟩ := separates i.range x hm
  exact ⟨ψ, hp, MonoidHom.ext fun g => hf _ ⟨g, rfl⟩, he, hn⟩

end FreePermutationExtension

open FreePermutationExtension

theorem IntegralPreimageRanks.selection (h : IntegralPreimageRanks G) :
    SelectionInduction G := by
  intro F _ i hi ι _ W t
  let j := sectionHom i.range
  have hj : Function.Injective j := SemidirectProduct.inr_injective
  let a := j.comp i
  have hm := (h.comap (integralPreimages i.range)) _ _ (GroupDouble.integralPreimages a)
  refine selection_induced_of_extension hi hj ?_ ?_ W t
  · intro x hx
    obtain ⟨ψ, hp, hf, _, hn⟩ := separates_inclusion i x hx
    exact ⟨ψ, hp, hf, hn⟩
  exact fun X => (ppClosure_of_maximal_double (i := a) (hj.comp hi) hm.2.1 X).mp

theorem IntegralPreimageRanks.preservesTwistedSelection (h : IntegralPreimageRanks G)
    {d : ℕ} (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ) :
    PreservesTwistedSelection π ⊥ := by
  intro F _ i hi _ ht hiπ ι _ W t
  let j := sectionHom i.range
  let p := projection i.range
  have hj : Function.Injective j := SemidirectProduct.inr_injective
  have hv := h.comap (integralPreimages i.range)
  have ht' := hv.self_of_id.2.2 d (π.comp p)
  have hs : ∀ x ∉ (j.comp i).range, ∃ ψ : Extension i.range →* Extension i.range,
      Function.Injective ψ ∧ ψ.comp (j.comp i) = j.comp i ∧
        (π.comp p).comp ψ = π.comp p ∧ x ∉ ψ.range := by
    intro x hx
    obtain ⟨ψ, hp, hf, he, hn⟩ := separates_inclusion i x hx
    exact ⟨ψ, hp, hf, MonoidHom.ext fun y => congrArg π (he y), hn⟩
  obtain ⟨X, he⟩ := exists_induced_twistedSelection (i := j.comp i) (hj.comp hi) ht' W t hs
    hv.selection
  have hx := twistedSelection_of_induced (i := j.comp i) (hj.comp hi) ht' hiπ W t X he
  erw [hx]
  refine congrArg Subtype.val
    (twistedSelection_of_induced hj ht' ht (induced hi W) t
      ⟨induced hi X.1, X.2.induce hi⟩ ?_)
  change induced hj (induced hi X.1) = _
  rw [induced_induced, induced_induced]
  exact he

theorem integralPreimageRanks_treeClosed :
    TreeClosed.{u} (fun G _ => IntegralPreimageRanks G) := by
  intro G _ T h F _ p hp
  let U := T.comap p
  have hv (v : U.V) : IntegralPreimageRanks (U.stab v) :=
    (h v).comap (hp.restrict (T.stab v))
  have hs : ∀ x y, U.graph.Adj x y →
      SelectionPreserved ((U.stab y).subgroupOf (U.stab x)) := by
    intro x _ _ H _ i hi _
    exact (hv x).selection H i hi
  have hr := rankDenominator_of_selection U (d := 1) zero_lt_one
    (fun v => (hv v).self_of_id.1.denominator) (fun v => (hv v).selection)
  refine ⟨fun m n A => by simpa using hr m n A,
    TreeAction.maximal_vnRank_of_selection (T := U) hs (fun v => (hv v).self_of_id.2.1), ?_⟩
  intro d π
  refine TreeAction.twists_of_relative (T := U) (K := ⊥) π (fun _ => bot_le)
    (fun v => (hv v).self_of_id.2.2 d _) ?_ hs
  intro v F _ i hi _ ht hiπ
  exact (hv v).preservesTwistedSelection (π.comp (U.stab v).subtype)
    F i hi bot_le ht hiπ

end B0194
