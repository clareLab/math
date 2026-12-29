module

public import B0190.Pictures.MatchedSteps

@[expose] public section

namespace B0190.Statements.Diagram

noncomputable section

open scoped Classical
open CutStep

variable {α V k : Type*} [Field k] [Fintype V] [DecidableEq V]
  {P : Presentation α} {G : α → Type*} {a : List α}
  {Δ Γ : Diagram P G a a} {S T : Finset (Fin Δ.cells)} {U W : Finset (Fin Γ.cells)}
  {i : Fin Δ.cells} {j : Fin Γ.cells} (h : Δ.CutStep S i T) (g : Γ.CutStep U j W)
  {e : Δ.Frontier S ≃ Γ.Frontier U} {b : Δ.Frontier S → GL V k}
  {H : Δ.Edge → Γ.Edge → GL V k → Prop} {δ : ℝ} {ρ : ((x : α) × G x) → GL V k}

def LabelAgreement (ρ : ((x : α) × G x) → GL V k) (δ : ℝ) (s : Δ.Edge) (t : Γ.Edge)
    (X : GL V k) : Prop :=
  (((X * ρ (Γ.label t)).val - (ρ (Δ.label s)).val).rank : ℝ) ≤ δ * Fintype.card V

structure MatchesCell (H : Δ.Edge → Γ.Edge → GL V k → Prop) (ρ : ((x : α) × G x) → GL V k)
    (δ : ℝ) (i : Fin Δ.cells) (j : Fin Γ.cells) : Prop where
  rule : Δ.rule i = Γ.rule j
  incoming : ∀ s t X, H s t X → (Γ.edge t).val.1 = some j →
    (Δ.edge s).val = (some i, (Γ.edge t).val.2) ∧ LabelAgreement ρ δ s t X
  outgoing : ∀ (s : Δ.Edge) (t : Γ.Edge), s.val = (some i, t.val.2) →
    t.val.1 = some j → H s t 1

variable (hm : Matched e b H) (hc : MatchesCell H ρ δ i j)

include hm hc in
theorem Matched.input {u : Fin (P.input (Δ.rule i)).length}
    {v : Fin (P.input (Γ.rule j)).length} (hu : u.val = v.val) :
    e (h.inputs h.ready (.inl u)) = g.inputs g.ready (.inl v) := by
  let t := g.inputs g.ready (.inl v)
  obtain ⟨s, hs⟩ := e.surjective t
  have ht : Γ.edge (e s).val = ⟨(some j, v), v.isLt⟩ := by
    rw [hs]
    exact Γ.edge.apply_symm_apply _
  have hx := (hc.incoming _ _ _ (hm s) (by rw [ht])).1
  rw [ht] at hx
  have hy : (h.inputs h.ready (.inl u)).val = s.val := by
    apply Δ.edge.symm_apply_eq.mpr
    apply Subtype.ext
    rw [hx]
    exact Prod.ext rfl hu
  rw [Subtype.ext hy]
  exact hs

include hm hc in
include h g in
theorem Matched.incident (s : Δ.Frontier S) :
    (Δ.edge s.val).val.1 = some i ↔ (Γ.edge (e s).val).val.1 = some j := by
  constructor
  · intro hs
    have hh := (Δ.edge s.val).property
    rw [hs] at hh
    let u : Fin (P.input (Δ.rule i)).length := ⟨_, hh⟩
    let v : Fin (P.input (Γ.rule j)).length :=
      ⟨u, by rw [← hc.rule]; exact u.isLt⟩
    have he : s = h.inputs h.ready (.inl u) := by
      apply Subtype.ext
      exact Δ.edge.eq_symm_apply.mpr (Subtype.ext (Prod.ext hs rfl))
    rw [he, Matched.input h g hm hc (u := u) (v := v) rfl]
    exact congrArg (fun w => w.val.1) (Γ.edge.apply_symm_apply ⟨(some j, v), v.isLt⟩)
  · intro hs
    exact congrArg Prod.fst (hc.incoming _ _ _ (hm s) hs).1

include hm hc in
theorem Matched.next (r : Δ.Crossing S T ≃ Γ.Crossing U W)
    (hr : ∀ w, e (h.remaining w) = g.remaining (r w)) :
    Matched (h.nextEquiv g hc.rule r) (h.nextFamily b) H := by
  intro s
  obtain ⟨t | t, rfl⟩ := (h.outputs h).surjective s
  · rw [h.nextFamily_new b _ rfl]
    unfold nextEquiv
    rw [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.trans_apply,
      Equiv.sumCongr_apply, Sum.map_inl]
    exact hc.outgoing _ _ rfl rfl
  · change H (h.retained t).val (h.nextEquiv g hc.rule r (h.retained t)).val
      (h.nextFamily b (h.retained t))
    rw [nextEquiv_old, nextFamily_old]
    have hh := hm (h.remaining t)
    rw [hr] at hh
    exact hh

end

end B0190.Statements.Diagram
