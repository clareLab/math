module

public import B0192.GraphRing.MaximalPath

@[expose] public section

namespace B0192.InvolutiveGraph

universe u

variable {Γ : InvolutiveGraph.{u}} {E : Γ.A → Type u} {D : Γ.V → Type u}
  [∀ a, Ring (E a)] [∀ x, Ring (D x)] {f : ∀ a, E a →+* D (Γ.src a)}
  (l : ∀ a, LeftBasis (f a)) (o : Γ.V)

open Classical in
noncomputable def pathCoefficient {x : Γ.V} (v : PathSpace l o x)
    (m : List (Γ.Letter (fun i => (l i).B))) : D x :=
  if h : Γ.IsReduced (fun i => (l i).B) o x m then v ⟨m, h⟩ else 0

variable [Fintype Γ.A] {κ : Γ.A → Type*} [∀ a, Fintype (κ a)]
  {M : Type*} [AddCommGroup M]

theorem eq_zero_of_independent_columns
    (e : ∀ a, E a ≃+* E (Γ.rev a)) (X : ∀ a, κ a → PathSpace l o (Γ.src a))
    (hs : ∀ a j, ∃ k, pathShift l o (rfl : Γ.rev a = Γ.rev a) (e a) (X a j) =
      X (Γ.rev a) k) (P : ∀ a, (κ a → D (Γ.src a)) →+ M)
    (hi : ∀ a (c : κ a → E a), P a (fun j => f a (c j)) = 0 → c = 0)
    (hz : ∀ m : List (Γ.Letter (fun i => (l i).B)), m ≠ [] →
      ∑ a, P a (fun j => pathCoefficient l o (X a j) m) = 0) :
    ∀ a j, X a j = 0 := by
  classical
  by_contra! hn
  obtain ⟨a, p, c, hp, hc, he, hq⟩ := exists_incoming_edge l o e X hs hn
  have hh (b : Γ.A) (hb : b ≠ a) :
      (fun j => pathCoefficient l o (X b j) p.val) = 0 := by
    funext j
    rw [pathCoefficient, Pi.zero_apply]
    split
    · next h => exact hq b hb j ⟨p.val, h⟩ rfl
    · rfl
  have ha : (fun j => pathCoefficient l o (X a j) p.val) = fun j => f a (c j) := by
    funext j
    rw [pathCoefficient, dite_eq_left p.2]
    exact he j
  have h := hz _ hp
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)
    (fun b _ hb => by rw [hh b hb, map_zero]), ha] at h
  exact hc (hi a c h)

end B0192.InvolutiveGraph
