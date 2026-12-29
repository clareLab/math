module

public import B0190.Pictures.Identity

@[expose] public section

namespace B0190.Statements

noncomputable section

namespace Diagram

variable {α : Type*} {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a b c d : List α}

variable (P G) (x y : List α) (r : P.Name × Bool)

theorem incidence_elementary {u v : Fin 1 → Colours G} {s t : Colours G}
    (h : (elementary x y P G r).Incidence u v s t) :
    (∀ i < x.length, s i = t i) ∧
    (∀ i < (P.input r).length, s (x.length + i) = v 0 i) ∧
    (∀ i < (P.output r).length, u 0 i = t (x.length + i)) ∧
    (∀ i < y.length, s (x.length + (P.input r).length + i) =
      t (x.length + (P.output r).length + i)) := by
  let Δ := elementary x y P G r
  have he (i : ℕ) (hi : i < x.length + (P.input r).length + y.length) :
      s i = siteValues v t
        (elementaryEdge x (P.input r) (P.output r) y
          ⟨(none, i), by simpa only [List.length_append, siteWord]⟩).val.1
        (elementaryEdge x (P.input r) (P.output r) y
          ⟨(none, i), by simpa only [List.length_append, siteWord]⟩).val.2 := by
    let p : Site (P.sourceWord (x ++ P.input r ++ y) Δ.rule) :=
      Site.boundary _ ⟨i, by simpa only [List.length_append, Presentation.sourceWord]⟩
    exact (h p).trans (act_one (Δ.label p) rfl _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    simpa [elementaryEdge, hi, siteValues] using he i (by omega)
  · intro i hi
    have hl : ¬ x.length + i < x.length := by omega
    simpa [elementaryEdge, hl, hi, siteValues] using he (x.length + i) (by omega)
  · intro i hi
    let p : Site (P.sourceWord (x ++ P.input r ++ y) Δ.rule) := ⟨(some (0 : Fin 1), i), hi⟩
    exact (h p).trans (act_one (Δ.label p) rfl _)
  · intro i hi
    let n := x.length + (P.input r).length + i
    have h₁ : ¬ n < x.length := by unfold n; omega
    have h₂ : ¬ n < x.length + (P.input r).length := by unfold n; omega
    have h₃ : n - (P.input r).length + (P.output r).length =
        x.length + (P.output r).length + i := by unfold n; omega
    simpa [elementaryEdge, h₁, h₂, h₃, siteValues] using he n (by unfold n; omega)

theorem elementary_cancellation (q : P.Name × Bool) (hq : q = (r.1, !r.2))
    (h₁ : P.input q = P.output r) (h₂ : P.output q = P.input r)
    (Γ : Diagram P G (x ++ P.output r ++ y) (x ++ P.input r ++ y))
    (hc : Γ.cells = 1) (hr : ∀ i, Γ.rule i = q)
    (hg : ∀ u v s t, Γ.Incidence u v s t → ∀ j,
      (∀ i < x.length, s i = t i) ∧
      (∀ i < (P.input q).length, s (x.length + i) = v j i) ∧
      (∀ i < (P.output q).length, u j i = t (x.length + i)) ∧
      (∀ i < y.length, s (x.length + (P.input q).length + i) =
        t (x.length + (P.output q).length + i))) :
    ((elementary x y P G r).comp Γ).Contracts (identity P G (x ++ P.input r ++ y)) := by
  obtain ⟨e, el, er, ew⟩ := ((elementary x y P G r).isComposite_comp Γ).incidence
  let j : Fin Γ.cells := ⟨0, by omega⟩
  refine ⟨e (.inl (0 : Fin 1)), e (.inr j), Fin.elim0, ?_,
    fun i => Fin.elim0 i, ?_, fun i => Fin.elim0 i, ?_⟩
  · erw [el, er, hr]
    exact hq
  · intro c
    obtain ⟨i | i, rfl⟩ := e.surjective c
    · have h : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      subst i
      exact iff_of_false (fun h => h.1 rfl) (fun ⟨i, _⟩ => Fin.elim0 i)
    · have h : i = j := Fin.ext (by have := i.isLt; simp [j]; omega)
      subst i
      exact iff_of_false (fun h => h.2 rfl) (fun ⟨i, _⟩ => Fin.elim0 i)
  intro u v s t h
  obtain ⟨z, hl, ht⟩ := (ew _ _ _ _).mp h
  obtain ⟨a₁, a₂, a₃, a₄⟩ := incidence_elementary P G x y r hl
  obtain ⟨b₁, b₂, b₃, b₄⟩ := hg _ _ _ _ ht j
  rw [h₁] at b₂
  rw [h₂] at b₃
  rw [h₁, h₂] at b₄
  erw [el]
  refine ⟨fun i hi => (a₃ i hi).trans (b₂ i hi), ?_⟩
  intro hj
  apply (incidence_identity _ _ _ _).mpr
  intro i
  have hi := i.isLt
  simp only [List.length_append] at hi
  by_cases h : i.val < x.length
  · exact (a₁ _ h).trans (b₁ _ h)
  by_cases k : i.val < x.length + (P.input r).length
  · let m := i.val - x.length
    have hm : m < (P.input r).length := by unfold m; omega
    have he : i.val = x.length + m := by unfold m; omega
    rw [he]
    exact (a₂ m hm).trans ((hj m hm).symm.trans (b₃ m hm))
  · let m := i.val - (x.length + (P.input r).length)
    have hm : m < y.length := by unfold m; omega
    have he : i.val = x.length + (P.input r).length + m := by unfold m; omega
    rw [he]
    exact (a₄ m hm).trans (b₄ m hm)

end Diagram

end

end B0190.Statements
