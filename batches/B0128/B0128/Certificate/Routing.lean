module

public import B0128.Statements.Main
public import B0082.Certificate.Circulation
public import B0128.Flow.Decomposition

@[expose] public section

namespace B0128

open B0082 hiding Network
open B0073 hiding Network
open B0082.Network B0073.Network

section Walks

variable {α V : Type*} {tail head : α → V}

theorem IsArcWalk.ne_nil {s t : V} {L : List α} (h : IsArcWalk tail head s t L) (hst : s ≠ t) :
    L ≠ [] := by
  rintro rfl
  exact hst h

theorem IsArcWalk.tail_first {s t : V} {L : List α} (h : IsArcWalk tail head s t L)
    (h0 : 0 < L.length) : tail L[0] = s := by
  cases L with
  | nil => simp at h0
  | cons a L => exact h.1

theorem IsArcWalk.head_eq_tail :
    ∀ {s t : V} {L : List α}, IsArcWalk tail head s t L → ∀ (p : ℕ) (hp : p + 1 < L.length),
      head L[p] = tail L[p + 1]
  | _, _, [], _, p, hp => by simp at hp
  | _, _, [a], _, p, hp => by simp at hp
  | s, t, a :: b :: L, h, p, hp => by
    rcases p with _ | p
    · exact h.2.1.symm
    · exact IsArcWalk.head_eq_tail h.2 p (by simp at hp ⊢; omega)

theorem IsArcWalk.head_last :
    ∀ {s t : V} {L : List α}, IsArcWalk tail head s t L → ∀ (h0 : 0 < L.length),
      head L[L.length - 1] = t
  | _, _, [], _, h0 => by simp at h0
  | _, _, [a], h, _ => h.2
  | s, t, a :: b :: L, h, _ => by
    have := IsArcWalk.head_last h.2 (by simp)
    simpa using this

end Walks

namespace Network

variable (N : Network)

def arcTail (a : N.E × Bool) : N.V := if a.2 then (N.ends a.1).1 else (N.ends a.1).2

def arcHead (a : N.E × Bool) : N.V := if a.2 then (N.ends a.1).2 else (N.ends a.1).1

variable {N}

theorem arcTail_incident (a : N.E × Bool) :
    (N.ends a.1).1 = N.arcTail a ∨ (N.ends a.1).2 = N.arcTail a := by
  unfold arcTail
  split_ifs <;> simp

theorem arcHead_incident (a : N.E × Bool) :
    (N.ends a.1).1 = N.arcHead a ∨ (N.ends a.1).2 = N.arcHead a := by
  unfold arcHead
  split_ifs <;> simp

variable {K : Type*} [Field K] {k n : ℕ}

section Routing

variable (W : N.S × Fin k → List (N.E × Bool))

abbrev RouteUnit : Type := Σ j : N.S × Fin k, Fin (W j).length

def unitEdge (u : RouteUnit W) : N.E := ((W u.1).get u.2).1

variable {W}

theorem certifiesRate_of_routes
    (hW : ∀ j, N.src j.1 ≠ N.snk j.1 →
      IsArcWalk N.arcTail N.arcHead (N.src j.1) (N.snk j.1) (W j))
    (hload : ∀ e, Fintype.card {u : RouteUnit W // unitEdge W u = e} ≤ N.cap e * n) :
    N.CertifiesRate K k n := by
  classical
  have hemb : ∀ e, Nonempty ({u : RouteUnit W // unitEdge W u = e} ↪ Fin (N.cap e * n)) :=
    fun e => Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact hload e)
  let τ : ∀ e, {u : RouteUnit W // unitEdge W u = e} ↪ Fin (N.cap e * n) := fun e =>
    Classical.choice (hemb e)
  let slot : RouteUnit W → N.Slot n := fun u => ⟨unitEdge W u, τ (unitEdge W u) ⟨u, rfl⟩⟩
  have key : ∀ (u u' : RouteUnit W) (e₁ e₂ : N.E) (h₁ : unitEdge W u = e₁)
      (h₂ : unitEdge W u' = e₂),
      (⟨e₁, τ e₁ ⟨u, h₁⟩⟩ : N.Slot n) = ⟨e₂, τ e₂ ⟨u', h₂⟩⟩ → u = u' := by
    intro u u' e₁ e₂ h₁ h₂ h
    obtain ⟨rfl, h3⟩ := Sigma.mk.inj_iff.1 h
    exact congrArg Subtype.val ((τ e₁).injective (eq_of_heq h3))
  have hslot : Function.Injective slot := fun u u' h => key u u' _ _ rfl rfl h
  have hslotv : ∀ (u : RouteUnit W) (v : N.V), N.arcTail ((W u.1).get u.2) = v ∨
      N.arcHead ((W u.1).get u.2) = v →
      (N.ends (slot u).1).1 = v ∨ (N.ends (slot u).1).2 = v := by
    intro u v hv
    rcases hv with hv | hv
    · rcases arcTail_incident ((W u.1).get u.2) with h | h
      · exact Or.inl (h.trans hv)
      · exact Or.inr (h.trans hv)
    · rcases arcHead_incident ((W u.1).get u.2) with h | h
      · exact Or.inl (h.trans hv)
      · exact Or.inr (h.trans hv)
  let check : (v : N.V) → Submodule K (N.View k n v → K) := fun v =>
    { carrier := {z |
        (∀ (j : N.S × Fin k) (p : ℕ) (hp : p + 1 < (W j).length)
          (h1 : N.arcHead ((W j).get ⟨p, by omega⟩) = v)
          (h2 : N.arcTail ((W j).get ⟨p + 1, hp⟩) = v),
          z (.inl ⟨slot ⟨j, ⟨p, by omega⟩⟩, hslotv _ v (Or.inr h1)⟩) =
            z (.inl ⟨slot ⟨j, ⟨p + 1, hp⟩⟩, hslotv _ v (Or.inl h2)⟩)) ∧
        (∀ (j : N.S × Fin k) (h0 : 0 < (W j).length) (hs : N.src j.1 = v)
          (h1 : N.arcTail ((W j).get ⟨0, h0⟩) = v),
          z (.inr (.inl ⟨j, hs⟩)) = z (.inl ⟨slot ⟨j, ⟨0, h0⟩⟩, hslotv _ v (Or.inl h1)⟩)) ∧
        (∀ (j : N.S × Fin k) (h0 : 0 < (W j).length) (hs : N.snk j.1 = v)
          (h1 : N.arcHead ((W j).get ⟨(W j).length - 1, by omega⟩) = v),
          z (.inr (.inr ⟨j, hs⟩)) =
            z (.inl ⟨slot ⟨j, ⟨(W j).length - 1, by omega⟩⟩, hslotv _ v (Or.inr h1)⟩)) ∧
        (∀ (j : N.S × Fin k) (hs : N.src j.1 = v) (ht : N.snk j.1 = v),
          z (.inr (.inr ⟨j, ht⟩)) = z (.inr (.inl ⟨j, hs⟩)))}
      add_mem' := by
        rintro z z' ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩
        refine ⟨fun j p hp h1 h2 => ?_, fun j h0 hs h1 => ?_, fun j h0 hs h1 => ?_,
          fun j hs ht => ?_⟩
        · exact congrArg₂ (· + ·) (a1 j p hp h1 h2) (b1 j p hp h1 h2)
        · exact congrArg₂ (· + ·) (a2 j h0 hs h1) (b2 j h0 hs h1)
        · exact congrArg₂ (· + ·) (a3 j h0 hs h1) (b3 j h0 hs h1)
        · exact congrArg₂ (· + ·) (a4 j hs ht) (b4 j hs ht)
      zero_mem' := ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl,
        fun _ _ _ => rfl⟩
      smul_mem' := by
        rintro c z ⟨a1, a2, a3, a4⟩
        refine ⟨fun j p hp h1 h2 => ?_, fun j h0 hs h1 => ?_, fun j h0 hs h1 => ?_,
          fun j hs ht => ?_⟩
        · exact congrArg (c • ·) (a1 j p hp h1 h2)
        · exact congrArg (c • ·) (a2 j h0 hs h1)
        · exact congrArg (c • ·) (a3 j h0 hs h1)
        · exact congrArg (c • ·) (a4 j hs ht) }
  refine ⟨⟨check, fun a => ?_, fun x a c hacc => ?_⟩⟩
  · let x : N.Slot n → K := fun s => if h : ∃ u, slot u = s then a h.choose.1 else 0
    have hx : ∀ u, x (slot u) = a u.1 := by
      intro u
      have h : ∃ u', slot u' = slot u := ⟨u, rfl⟩
      show (if h : ∃ u', slot u' = slot u then a h.choose.1 else 0) = a u.1
      rw [dite_eq_left h, hslot h.choose_spec]
    refine ⟨x, fun v => ⟨fun j p hp _ _ => ?_, fun j h0 _ _ => ?_, fun j h0 _ _ => ?_,
      fun _ _ _ => rfl⟩⟩
    · show x (slot _) = x (slot _)
      rw [hx, hx]
    · show a j = x (slot _)
      rw [hx]
    · show a j = x (slot _)
      rw [hx]
  · funext j
    by_cases hst : N.src j.1 = N.snk j.1
    · exact (hacc (N.src j.1)).2.2.2 j rfl hst.symm
    · have hw := hW j hst
      have hne := hw.ne_nil hst
      have h0 : 0 < (W j).length := List.length_pos_iff.2 hne
      have hall : ∀ p (hp : p < (W j).length), x (slot ⟨j, ⟨p, hp⟩⟩) = a j := by
        intro p
        induction p with
        | zero =>
          intro hp
          have := (hacc (N.src j.1)).2.1 j h0 rfl (hw.tail_first h0)
          exact this.symm
        | succ p ih =>
          intro hp
          have hht := hw.head_eq_tail p hp
          have := (hacc (N.arcHead ((W j).get ⟨p, by omega⟩))).1 j p hp rfl
            (by simpa using hht.symm)
          rw [← ih (by omega)]
          exact this.symm
      have hc := (hacc (N.snk j.1)).2.2.1 j h0 rfl (by simpa using hw.head_last h0)
      rw [show c j = x (slot ⟨j, ⟨(W j).length - 1, by omega⟩⟩) from hc, hall]

end Routing

end Network

end B0128
