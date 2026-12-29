module

public import B0190.Pictures.CompositeOrders
public import B0190.Pictures.Transitions

@[expose] public section

namespace B0190.Statements.Diagram

noncomputable section

variable {α : Type*} {V : Type} {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a : List α} {Δ Γ Θ : Diagram P G a a} {N : ℕ}

def applyLabel (p : ((x : α) × G x) → Equiv.Perm V) (w : (x : α) × G x) :
    Equiv.Perm (V × Fin N) :=
  Equiv.prodCongr (p w) (Equiv.refl _)

namespace CompositeSites

variable (e : CompositeSites Δ Γ Θ) (p : ((x : α) × G x) → Equiv.Perm V)
  (u : Δ.EdgeValues (V × Fin N)) (v : Γ.EdgeValues (V × Fin N))

theorem first_input (i : Fin Δ.cells) (j : Fin (P.input (Δ.rule i)).length)
    (k : Fin (P.input (Θ.rule (e.first i))).length) (h : j.val = k.val) :
    labelledInput p Δ i u j = labelledInput p Θ (e.first i) (e.join u v) k := by
  let s := Δ.edge.symm ⟨(some i, j), j.isLt⟩
  have hh := e.internal s ⟨i, j⟩ (Equiv.apply_symm_apply _ _)
  have he : Θ.edge.symm ⟨(some (e.first i), k), k.isLt⟩ = e.source (.inl s) := by
    apply Θ.edge.symm_apply_eq.mpr
    apply Subtype.ext
    rw [hh.1]
    exact Prod.ext rfl h.symm
  unfold labelledInput
  dsimp only
  rw [he, hh.2, e.join_upper]

def RespectsSeam (m : Fin a.length → V × Fin N) : Prop :=
  ∀ j, let s := (Δ.endEquiv j).val
       let w := (Γ.startEquiv j).val
       p (Θ.label (e.source (.inl s))) ((p (Δ.label s)).symm (m j).1) =
         p (Γ.label w) (m j).1

variable {u v} {m : Fin a.length → V × Fin N}

theorem lower_input (hs : e.RespectsSeam p m)
    (hu : ∀ j, m j = applyLabel p (Δ.label (Δ.endEquiv j).val) (u (Δ.endEquiv j).val))
    (hv : ∀ j, m j = v (Γ.startEquiv j).val)
    (s : Site (P.sourceWord a Γ.rule)) (t : Site (P.sourceWord a Θ.rule))
    (ht : (Θ.edge t).val = ((Γ.edge s).val.1.map e.second, (Γ.edge s).val.2)) :
    applyLabel p (Γ.label s) (v s) = applyLabel p (Θ.label t) (e.join u v t) := by
  rcases s.cases_boundary_cell with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · let w := (Δ.endEquiv j).val
    have hh := (e.seam w j (Equiv.apply_symm_apply _ _)).1
    have he : t = e.source (.inl w) := Θ.edge.injective (Subtype.ext (ht.trans hh.symm))
    rw [he, e.join_upper]
    change applyLabel p (Γ.label (Γ.startEquiv j).val) (v (Γ.startEquiv j).val) = _
    rw [← hv j]
    have h₁ := hs j
    dsimp only at h₁
    have h₂ : (p (Δ.label w)).symm (m j).1 = (u w).1 := by
      rw [hu j]
      exact Equiv.symm_apply_apply _ _
    rw [h₂] at h₁
    have h₃ := congrArg Prod.snd (hu j)
    exact Prod.ext h₁.symm h₃
  · have he : t = e.source (.inr j) :=
      Θ.edge.injective (Subtype.ext (ht.trans (e.external j).1.symm))
    rw [he, e.join_lower, (e.external j).2]

theorem second_input (hs : e.RespectsSeam p m)
    (hu : ∀ j, m j = applyLabel p (Δ.label (Δ.endEquiv j).val) (u (Δ.endEquiv j).val))
    (hv : ∀ j, m j = v (Γ.startEquiv j).val)
    (i : Fin Γ.cells) (j : Fin (P.input (Γ.rule i)).length)
    (k : Fin (P.input (Θ.rule (e.second i))).length) (h : j.val = k.val) :
    labelledInput p Γ i v j = labelledInput p Θ (e.second i) (e.join u v) k := by
  apply e.lower_input p hs hu hv (Γ.edge.symm ⟨(some i, j), j.isLt⟩)
    (Θ.edge.symm ⟨(some (e.second i), k), k.isLt⟩)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact Prod.ext rfl h.symm

theorem bottom (hs : e.RespectsSeam p m)
    (hu : ∀ j, m j = applyLabel p (Δ.label (Δ.endEquiv j).val) (u (Δ.endEquiv j).val))
    (hv : ∀ j, m j = v (Γ.startEquiv j).val) (j : Fin a.length) :
    applyLabel p (Γ.label (Γ.endEquiv j).val) (v (Γ.endEquiv j).val) =
      applyLabel p (Θ.label (Θ.endEquiv j).val) (e.join u v (Θ.endEquiv j).val) := by
  apply e.lower_input p hs hu hv
  simp [endEquiv]

end CompositeSites

end

end B0190.Statements.Diagram
