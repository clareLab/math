module

public import B0192.Tree.StabilizerPresentation

public section

namespace B0192.TreeAction

open MulAction

universe u

variable {H : Type u} [Group H] (T : TreeAction H)

theorem exists_stabilizer_extension
    (hg : Subgroup.closure {g : H | ∃ v : T.V, g • v = v} = ⊤)
    (ht : ∀ x y, T.graph.Adj x y → ∀ g : H, g • x = x → g • y = y → g = 1) :
    ∃ R : Set T.V, T.IsPartialTransversal R ∧
      (∀ v, ∃ g : H, ∃ r ∈ R, v = g • r) ∧
      ∀ (K : Type u) [Group K] (φ : ∀ r : R, stabilizer H r.val →* K),
        ∃ f : H →* K, ∀ r : R, ∀ x : stabilizer H r.val, f x.val = φ r x := by
  obtain ⟨R, hr, hc, hp⟩ := T.exists_stabilizer_presentation hg ht
  refine ⟨R, hr, hc, fun K _ φ => ?_⟩
  let a (r : R) := (stabilizer H r.val).subtype.prod (φ r)
  let W := Subgroup.closure {z : H × K | ∃ r : R, z ∈ (a r).range}
  let l (r : R) := (a r).codRestrict W fun x =>
    Subgroup.subset_closure (show ∃ s : R, a r x ∈ (a s).range from ⟨r, x, rfl⟩)
  let p := (MonoidHom.fst H K).comp W.subtype
  have he (r : R) : (l r).range.map p = stabilizer H r.val := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact y.2
    exact fun h => ⟨_, ⟨⟨x, h⟩, rfl⟩, rfl⟩
  have hi (r : R) (g : W) (h : g ∈ (l r).range) (heq : p g = 1) : g = 1 := by
    obtain ⟨x, rfl⟩ := h
    have hx : x = 1 := Subtype.ext heq
    rw [hx, map_one]
  let V := Subgroup.closure {g : W | ∃ r : R, g ∈ (l r).range}
  have hw : W ≤ V.map W.subtype := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨r, x, rfl⟩
    exact ⟨l r x, Subgroup.subset_closure ⟨r, x, rfl⟩, rfl⟩
  have hv : V = ⊤ := by
    refine eq_top_iff.mpr fun g _ => ?_
    obtain ⟨y, hy, heq⟩ := hw g.2
    exact (show y = g from Subtype.ext heq) ▸ hy
  let e := MulEquiv.ofBijective p (hp W p (fun r => (l r).range) he hi hv)
  let f := (MonoidHom.snd H K).comp (W.subtype.comp e.symm.toMonoidHom)
  refine ⟨f, fun r x => ?_⟩
  have hh : e.symm x.val = l r x := e.symm_apply_eq.mpr rfl
  change (e.symm x.val).val.2 = _
  rw [hh]
  rfl

end B0192.TreeAction
