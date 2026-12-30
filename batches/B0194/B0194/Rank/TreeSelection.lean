module

public import B0194.Rank.SelectedMinimum
public import B0194.Rank.SelectionDescent

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace PPSubspace

universe u

variable {G : Type u} [Group G] {d : ℕ}

def SelectionInduction (G : Type u) [Group G] : Prop :=
  ∀ (H : Type u) [Group H] (i : H →* G) (hi : Function.Injective i)
    (ι : Type u) [Fintype ι] (W : InvariantSubspace ι H) (t : ℝ),
    PPSubspace.selection (induced hi W) t = induced hi (PPSubspace.selection W t)

theorem SelectionInduction.reflects (h : SelectionInduction G)
    {H : Type u} [Group H] {i : H →* G} (hi : Function.Injective i) {ι : Type u}
    [Fintype ι] (W : InvariantSubspace ι H) (hw : PPClosure (induced hi W)) :
    PPClosure W := by
  have he := h H i hi ι W 1
  rw [selection_self_one hw] at he
  rw [induced_injective hi he]
  exact selection_mem _ _

theorem selectionInduction_of_stackedRank
    (h : ∀ (H : Type u) [Group H] (i : H →* G) (hi : Function.Injective i)
      (ι : Type u) [Fintype ι],
      ∃ (K D : Type u) (_ : Group K) (_ : Group D) (j : G →* K) (hj : Function.Injective j)
        (f g : K →* D), Function.Injective f ∧ Function.Injective g ∧
        f.comp (j.comp i) = g.comp (j.comp i) ∧
        ApproximatesStackedRank (i := j.comp i) (hj.comp hi) f g ι ∧
        ∀ k ∉ (j.comp i).range, ∃ ψ : K →* K, Function.Injective ψ ∧
          ψ.comp (j.comp i) = j.comp i ∧ k ∉ ψ.range) :
    SelectionInduction G := by
  intro H _ i hi ι _ W t
  obtain ⟨K, D, _, _, j, hj, f, g, hf, hg, he, ha, hs⟩ := h H i hi ι
  exact selection_induced_of_extension hi hj hs
    (fun X => (ppClosure_induced_iff (i := j.comp i) (hj.comp hi) hf hg he ha X).mp) W t

theorem rankDenominator_of_selection (T : TreeAction G) (hp : 0 < d)
    (hd : ∀ v, RankDenominator (T.stab v) d) (hs : ∀ v, SelectionInduction (T.stab v)) :
    RankDenominator G d := by
  apply (rankDenominator_iff_incidence T).mpr
  intro ρ ε κ _ _ _ row loc edge M h
  let C := OrbitCoordinates.ofLabel G (T.position loc edge)
  let R := OrbitCoordinates.ofLabel G row
  have hc : ∀ a, RankDenominator (C.H a) d := by
    intro a
    obtain ⟨i, hi⟩ := OrbitCoordinates.ofLabel_representative (G := G) (T.position loc edge) a
    unfold OrbitCoordinates.H
    rw [show C.r a = _ from hi]
    exact h.position_denominator hd i
  have hr : ∀ b, RankDenominator (R.H b) d := fun b => hd (R.r b)
  have he : C.CommutesWithSelection R := by
    intro a b u hu X t
    exact hs (R.r b) (C.H a) _ (C.inclusion_injective a u hu) (C.J a) X t
  have hm := h.isIncidenceOperator
  exact C.rank_denominator R M hp hc hr he hm.respectsStabilizers (hm.attainsMinimum C R)

theorem strongAtiyahClassT_of_selection
    (h : ∀ (V : Type u) [Group V], ClassT V → ∀ e : ℕ, 0 < e → RankDenominator V e →
      SelectionInduction V) :
    Statements.StrongAtiyahClassT.{u} := by
  apply strongAtiyahClassT_iff_treeClosed.mpr
  intro e K _ T ht
  refine ⟨classT_treeClosed K T (fun v => (ht v).1), fun hk => ?_⟩
  have hd := fun v => (ht v).2 (hk.comap (T.stab v).subtype (T.stab v).subtype_injective)
  exact rankDenominator_of_selection T hk.1 hd (fun v => h _ (ht v).1 e hk.1 (hd v))

end B0194
