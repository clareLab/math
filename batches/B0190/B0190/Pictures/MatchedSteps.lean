module

public import B0190.Pictures.MatrixSquares

@[expose] public section

namespace B0190.Statements.Diagram

noncomputable section

open scoped Classical
open CutStep

variable {α V k : Type*} [Field k] [Fintype V] [DecidableEq V]
  {P : Presentation α} {G : α → Type*} {a : List α}
  {Δ Γ : Diagram P G a a} {S T : Finset (Fin Δ.cells)} {U W : Finset (Fin Γ.cells)}
  {i : Fin Δ.cells} {j : Fin Γ.cells} (h : Δ.CutStep S i T) (g : Γ.CutStep U j W)
  (e : Δ.Frontier S ≃ Γ.Frontier U) (b : Δ.Frontier S → GL V k)

def Matched (H : Δ.Edge → Γ.Edge → GL V k → Prop) : Prop :=
  ∀ s, H s.val (e s).val (b s)

namespace CutStep

def remaining (s : Δ.Crossing S T) : Δ.Frontier S := h.inputs h.ready (.inr s)
def retained (s : Δ.Crossing S T) : Δ.Frontier T := h.outputs h (.inr s)

theorem remaining_iff (s : Δ.Frontier S) :
    (Δ.edge s.val).val.1 ≠ some i ↔ ∃ w, h.remaining w = s := by
  constructor
  · intro hn
    obtain ⟨t | t, rfl⟩ := (h.inputs h.ready).surjective s
    · exact (hn (congrArg (fun w => w.val.1)
        (Δ.edge.apply_symm_apply ⟨(some i, t), t.isLt⟩))).elim
    · exact ⟨t, rfl⟩
  · rintro ⟨w, rfl⟩ he
    exact w.property.2 i he (by rw [h.eq]; simp)

theorem remaining_injective : Function.Injective h.remaining :=
  fun _ _ he => Sum.inr.inj ((h.inputs h.ready).injective he)

theorem retained_injective : Function.Injective h.retained :=
  fun _ _ he => Sum.inr.inj ((h.outputs h).injective he)

theorem exists_equiv_remaining
    (he : ∀ s : Δ.Frontier S, (Δ.edge s.val).val.1 = some i ↔
      (Γ.edge (e s).val).val.1 = some j) :
    ∃ r : Δ.Crossing S T ≃ Γ.Crossing U W, ∀ w, e (h.remaining w) = g.remaining (r w) := by
  have aux (w : Δ.Crossing S T) : ∃ t, g.remaining t = e (h.remaining w) :=
    (g.remaining_iff _).mp ((not_congr (he _)).mp
      ((h.remaining_iff _).mpr ⟨w, rfl⟩))
  choose f hf using aux
  have hb : Function.Bijective f := by
    constructor
    · intro w z hw
      apply h.remaining_injective
      apply e.injective
      rw [← hf, ← hf, hw]
    · intro z
      obtain ⟨s, hs⟩ := e.surjective (g.remaining z)
      have hh := (g.remaining_iff (e s)).mpr ⟨z, hs.symm⟩
      obtain ⟨w, rfl⟩ := (h.remaining_iff _).mp ((not_congr (he s)).mpr hh)
      exact ⟨w, g.remaining_injective ((hf w).trans hs)⟩
  exact ⟨Equiv.ofBijective f hb, fun w => (hf w).symm⟩

def nextEquiv (he : Δ.rule i = Γ.rule j) (r : Δ.Crossing S T ≃ Γ.Crossing U W) :
    Δ.Frontier T ≃ Γ.Frontier W :=
  (h.outputs h).symm.trans ((Equiv.sumCongr
    (finCongr (congrArg (fun s => (P.output s).length) he)) r).trans (g.outputs g))

def nextFamily (w : Δ.Frontier T) : GL V k :=
  Sum.elim (fun _ => 1) (fun u => b (h.remaining u)) ((h.outputs h).symm w)

theorem nextFamily_new (s : Δ.Frontier T) (hs : s.val.val.1 = some i) :
    h.nextFamily b s = 1 := by
  obtain ⟨t | t, rfl⟩ := (h.outputs h).surjective s
  · simp [nextFamily]
  · exact (h.ready.1 (t.property.1 i hs)).elim

theorem nextFamily_old (w : Δ.Crossing S T) :
    h.nextFamily b (h.retained w) = b (h.remaining w) := by
  simp [nextFamily, retained]

theorem nextEquiv_old (he : Δ.rule i = Γ.rule j) (r : Δ.Crossing S T ≃ Γ.Crossing U W)
    (w : Δ.Crossing S T) :
    h.nextEquiv g he r (h.retained w) = g.retained (r w) := by
  simp [nextEquiv, retained]

end CutStep

end

end B0190.Statements.Diagram
