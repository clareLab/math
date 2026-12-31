module

public import B0190.Statements.Pictures
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Fintype.Card

@[expose] public section

namespace B0190.Statements

noncomputable section

variable {α : Type*} {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a b c : List α} {g : Geometry}

theorem Geometry.Rearranges.symm (h : g.Rearranges a b) : g.Rearranges b a := by
  cases g with
  | braided => exact List.Perm.symm h
  | planar => exact Eq.symm h
  | annular =>
    obtain ⟨k, hk⟩ := h
    obtain ⟨l, hl⟩ := List.IsRotated.symm (show List.IsRotated a b from ⟨k, hk.symm⟩)
    exact ⟨l, hl.symm⟩

theorem ReachableWord.trans (h : ReachableWord P g a b) (h' : ReachableWord P g b c) :
    ReachableWord P g a c := by
  induction h' with
  | refl => exact h
  | step x y r _ ih => exact ReachableWord.step x y r ih
  | rearrange _ h' ih => exact ReachableWord.rearrange ih h'

theorem ReachableWord.symm (h : ReachableWord P g a b) : ReachableWord P g b a := by
  induction h with
  | refl => exact .refl _
  | step x y r _ ih =>
    refine ReachableWord.trans ?_ ih
    rcases r with ⟨r, _ | _⟩
    · exact .step x y (r, true) (.refl _)
    · exact .step x y (r, false) (.refl _)
  | rearrange _ h' ih => exact (ReachableWord.rearrange (.refl _) h'.symm).trans ih

def boundarySiteEquiv {f : Option (Fin 0) → List α} : Fin (f none).length ≃ Site f where
  toFun i := ⟨(none, i), i.isLt⟩
  invFun s := ⟨s.val.2, by
    obtain ⟨⟨_ | i, n⟩, hn⟩ := s
    · exact hn
    · exact i.elim0⟩
  left_inv _ := rfl
  right_inv s := by
    obtain ⟨⟨_ | i, n⟩, hn⟩ := s
    · rfl
    · exact i.elim0

theorem perm_of_index_equiv (e : Fin a.length ≃ Fin b.length) (h : ∀ i, b.get (e i) = a.get i) :
    a.Perm b := by
  have he : a.length = b.length := by simpa using Fintype.card_congr e
  let σ : Equiv.Perm (Fin b.length) := (finCongr he.symm).trans e
  have hh : List.ofFn (b.get ∘ σ) = a := by
    apply List.ext_getElem
    · simp [he]
    intro i hi hi'
    rw [List.getElem_ofFn, Function.comp_apply]
    exact h ⟨i, hi'⟩
  simpa only [hh, List.ofFn_get] using σ.ofFn_comp_perm b.get

omit [∀ x, Group (G x)] in
theorem Diagram.rearranges_of_isPermutation (Δ : Diagram P G a b) (σ : ℕ → ℕ)
    (h : Δ.IsPermutation σ) (hg : g.Allows a.length σ) : g.Rearranges a b := by
  obtain ⟨m, rule, w, lab, hw, hl, ht⟩ := Δ
  obtain ⟨hm, hσ⟩ := h
  change m = 0 at hm
  subst m
  let e : Fin a.length ≃ Fin b.length :=
    boundarySiteEquiv.trans (w.trans boundarySiteEquiv.symm)
  have he (i : Fin a.length) : b.get (e i) = a.get i := by
    have hh := hw (boundarySiteEquiv i)
    generalize hy : w (boundarySiteEquiv i) = y at hh
    change b.get (boundarySiteEquiv.symm (w (boundarySiteEquiv i))) = a.get i
    rw [hy]
    obtain ⟨⟨_ | j, k⟩, hk⟩ := y
    · exact hh
    · exact j.elim0
  have hs (i : Fin a.length) : (e i).val = σ i :=
    congrArg Prod.snd (hσ (boundarySiteEquiv i))
  have hl' : a.length = b.length := by simpa using Fintype.card_congr e
  cases g with
  | braided => exact perm_of_index_equiv e he
  | planar =>
    apply List.ext_getElem
    · exact hl'.symm
    intro i hi hi'
    have h : e ⟨i, hi'⟩ = ⟨i, hi⟩ := Fin.ext ((hs _).trans (hg i hi'))
    simpa only [h, List.get_eq_getElem] using he ⟨i, hi'⟩
  | annular =>
    obtain ⟨k, hk⟩ := hg
    apply Geometry.Rearranges.symm
    refine ⟨k, ?_⟩
    apply List.ext_getElem
    · simpa using hl'
    intro i hi hi'
    rw [List.getElem_rotate]
    have h : (e ⟨i, hi⟩).val = (i + k) % b.length := by rw [hs, hk i hi, hl']
    exact (he ⟨i, hi⟩).symm.trans (congrArg b.get (Fin.ext h))

theorem Diagram.Readable.reachable {Δ : Diagram P G a b} (h : Δ.Readable g) :
    ReachableWord P g a b := by
  induction h with
  | permutation Δ σ h hσ => exact .rearrange (.refl _) (Δ.rearranges_of_isPermutation σ h hσ)
  | elementary Δ h =>
    obtain ⟨x, y, r, rfl, rfl, _⟩ := h
    exact .step x y r (.refl _)
  | composite _ _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

end

end B0190.Statements
