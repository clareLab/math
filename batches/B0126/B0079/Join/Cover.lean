module

public import B0079.Join.Network
public import B0079.Graph.Cover
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Data.Fintype.Pi

@[expose] public section

namespace B0079

open B0073

noncomputable section

namespace Gluing

variable {n : ℕ} {N : Fin n → Network}

def gluingEnds (W : Gluing N) (p : W.L × Fin n) :
    (W.L ⊕ Σ t, W.R t) × (W.L ⊕ Σ t, W.R t) :=
  (.inl p.1, .inr ⟨p.2, (W.equiv p.2 p.1).1⟩)

abbrev Assignment (N : Fin n → Network) : Type := ∀ t, (N t).S

variable (Q : Type) [Group Q] [Fintype Q] [DecidableEq Q]
  (φ : FreeGroup (Assignment N × Fin n) →* Q)

def coverEquiv (t : Fin n) :
    Assignment N × Q ≃ ((∀ j : {j // j ≠ t}, (N j).S) × Q) × (N t).S where
  toFun p := (((Equiv.piSplitAt t _ p.1).2, p.2 * φ (FreeGroup.of (p.1, t))),
    (Equiv.piSplitAt t _ p.1).1)
  invFun q := ((Equiv.piSplitAt t _).symm (q.2, q.1.1),
    q.1.2 * (φ (FreeGroup.of ((Equiv.piSplitAt t _).symm (q.2, q.1.1), t)))⁻¹)
  left_inv p := by
    obtain ⟨x, h⟩ := p
    simp only [Prod.mk.eta, Equiv.symm_apply_apply, mul_inv_cancel_right]
  right_inv q := by
    obtain ⟨⟨y, h⟩, j⟩ := q
    simp

def cover : Gluing N where
  L := Assignment N × Q
  R t := (∀ j : {j // j ≠ t}, (N j).S) × Q
  equiv := coverEquiv Q φ

variable {Q φ}

def label : (cover Q φ).L ⊕ (Σ t, (cover Q φ).R t) → Q :=
  Sum.elim (fun u => u.2) (fun s => s.2.2)

theorem label_right (p : (cover Q φ).L × Fin n) :
    label ((cover Q φ).gluingEnds p).2 = p.1.2 * φ (FreeGroup.mk [((p.1.1, p.2), true)]) :=
  rfl

theorem eq_of_right (p q : (cover Q φ).L × Fin n) (h1 : p.1.1 = q.1.1) (h2 : p.2 = q.2)
    (h : ((cover Q φ).gluingEnds p).2 = ((cover Q φ).gluingEnds q).2) : p = q := by
  obtain ⟨⟨x, a⟩, t⟩ := p
  obtain ⟨⟨x', a'⟩, t'⟩ := q
  dsimp only at h1 h2
  subst h1 h2
  have h3 := congrArg label h
  rw [label_right, label_right] at h3
  have h4 : a = a' := mul_right_cancel h3
  rw [h4]

theorem cover_cycle {g m : ℕ}
    (hφ : ∀ w : List ((Assignment N × Fin n) × Bool), w ≠ [] → FreeGroup.IsReduced w →
      w.length < g → φ (FreeGroup.mk w) ≠ 1)
    {c : Fin (m + 1) → (cover Q φ).L × Fin n}
    {v : Fin (m + 1) → (cover Q φ).L ⊕ (Σ t, (cover Q φ).R t)}
    (hc : IsCycle (cover Q φ).gluingEnds c v) : g ≤ m + 1 :=
  le_length_of_isCycle (ends := (cover Q φ).gluingEnds) (fun p => (p.1.1, p.2)) label φ
    (fun p => label_right p)
    (fun _ _ h1 h2 => Prod.ext (Sum.inl_injective h2) (Prod.ext_iff.mp h1).2)
    (fun p q h1 h2 => eq_of_right p q (Prod.ext_iff.mp h1).1 (Prod.ext_iff.mp h1).2 h2) hφ hc

end Gluing

end

end B0079
