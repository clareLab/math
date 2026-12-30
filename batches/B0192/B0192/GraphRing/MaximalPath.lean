module

public import B0192.GraphRing.PathShift
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Union

public section

namespace B0192.InvolutiveGraph

open Finsupp

universe u

variable {Γ : InvolutiveGraph.{u}} {E : Γ.A → Type u} {D : Γ.V → Type u}
  [∀ a, Ring (E a)] [∀ x, Ring (D x)] {f : ∀ a, E a →+* D (Γ.src a)}
  (l : ∀ a, LeftBasis (f a)) (o : Γ.V) [Fintype Γ.A]
  {κ : Γ.A → Type*} [∀ a, Fintype (κ a)]

theorem exists_maximal_path
    (X : ∀ a, κ a → PathSpace l o (Γ.src a)) (hn : ∃ a j, X a j ≠ 0) :
    ∃ (a : Γ.A) (j : κ a) (p : Γ.ReducedPath (fun i => (l i).B) o (Γ.src a)),
      X a j p ≠ 0 ∧ ∀ (b : Γ.A) (k : κ b)
        (q : Γ.ReducedPath (fun i => (l i).B) o (Γ.src b)),
          p.val.length < q.val.length → X b k q = 0 := by
  classical
  let S := Finset.univ.biUnion fun a =>
    Finset.univ.biUnion fun j => (X a j).support.image (fun p => p.val.length)
  have he (n : ℕ) : n ∈ S ↔ ∃ (a : Γ.A) (j : κ a)
      (p : Γ.ReducedPath (fun i => (l i).B) o (Γ.src a)), X a j p ≠ 0 ∧ p.val.length = n := by
    simp [S]
  have hs : S.Nonempty := by
    obtain ⟨a, j, h⟩ := hn
    obtain ⟨p, hp⟩ := support_nonempty_iff.mpr h
    exact ⟨_, (he _).mpr ⟨a, j, p, mem_support_iff.mp hp, rfl⟩⟩
  obtain ⟨a, j, p, hp, heq⟩ := (he _).mp (Finset.max'_mem S hs)
  refine ⟨a, j, p, hp, fun b k q h => ?_⟩
  by_contra hq
  rw [heq] at h
  exact h.not_ge (Finset.le_max' S _ ((he _).mpr ⟨b, k, q, hq, rfl⟩))

theorem exists_incoming_edge
    (e : ∀ a, E a ≃+* E (Γ.rev a)) (X : ∀ a, κ a → PathSpace l o (Γ.src a))
    (hs : ∀ a j, ∃ k, pathShift l o (rfl : Γ.rev a = Γ.rev a) (e a) (X a j) =
      X (Γ.rev a) k) (hn : ∃ a j, X a j ≠ 0) :
    ∃ (a : Γ.A) (p : Γ.ReducedPath (fun i => (l i).B) o (Γ.src a)) (c : κ a → E a),
      p.val ≠ [] ∧ c ≠ 0 ∧ (∀ j, X a j p = f a (c j)) ∧
        ∀ (b : Γ.A), b ≠ a → ∀ (k : κ b)
          (q : Γ.ReducedPath (fun i => (l i).B) o (Γ.src b)),
          q.val = p.val → X b k q = 0 := by
  obtain ⟨a, j, p, hp, hm⟩ := exists_maximal_path l o X hn
  have hh (b : Γ.A) (k : κ b) (q : Γ.ReducedPath (fun i => (l i).B) o (Γ.src b))
      (he : q.val = p.val) :
      (∃ c, X b k q = f b c) ∧ ((∀ t m, q.val ≠ ⟨Γ.rev b, t⟩ :: m) → X b k q = 0) := by
    apply pathShift_maximal l o rfl (e b)
    obtain ⟨k', hk⟩ := hs b k
    rw [hk, he]
    exact hm _ k'
  choose c hc using fun k => (hh a k p rfl).1
  have h : ∃ t m, p.val = ⟨Γ.rev a, t⟩ :: m := by
    by_contra! h
    exact hp ((hh a j p rfl).2 h)
  obtain ⟨t, m, ht⟩ := h
  refine ⟨a, p, c, by rw [ht]; exact List.cons_ne_nil _ _, ?_, hc, ?_⟩
  · intro h
    exact hp (by rw [hc, h, Pi.zero_apply, map_zero])
  · intro b hba k q he
    apply (hh b k q he).2
    intro t' m' h'
    have hrev : Γ.rev b = Γ.rev a :=
      congrArg Sigma.fst (List.cons.inj (h'.symm.trans (he.trans ht))).1
    exact hba (Γ.rev_rev.injective hrev)

end B0192.InvolutiveGraph
