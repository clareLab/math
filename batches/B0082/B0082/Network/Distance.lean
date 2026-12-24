module

public import B0082.Statements.Main
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Paths

@[expose] public section

namespace B0082

open B0073 B0073.Network

namespace Network

variable (N : Network)

theorem exists_edge_of_adj {u w : N.V} (h : N.underlyingGraph.Adj u w) :
    ∃ e, N.ends e = (u, w) ∨ N.ends e = (w, u) := by
  rw [underlyingGraph, SimpleGraph.fromRel_adj] at h
  rcases h.2 with ⟨e, he⟩ | ⟨e, he⟩
  · exact ⟨e, Or.inl he⟩
  · exact ⟨e, Or.inr he⟩

theorem adj_of_ends {e : N.E} (he : (N.ends e).1 ≠ (N.ends e).2) :
    N.underlyingGraph.Adj (N.ends e).1 (N.ends e).2 := by
  rw [underlyingGraph, SimpleGraph.fromRel_adj]
  exact ⟨he, Or.inl ⟨e, rfl⟩⟩

theorem girth_le_length_of_closing {g : ℕ}
    (hg : ∀ (m : ℕ) (c : Fin (m + 1) → N.E ⊕ N.S) (v : Fin (m + 1) → N.V),
      IsCycle N.augmentedEnds c v → g ≤ m + 1)
    {x y : N.V} (p : N.underlyingGraph.Walk x y) (hp : p.IsPath) (z : N.E ⊕ N.S)
    (hz : N.augmentedEnds z = (y, x) ∨ N.augmentedEnds z = (x, y))
    (hzp : ∀ e, z = .inl e → ∀ k < p.length, N.ends e ≠ (p.getVert k, p.getVert (k + 1)) ∧
      N.ends e ≠ (p.getVert (k + 1), p.getVert k)) :
    g ≤ p.length + 1 := by
  classical
  set L := p.length
  have hedge : ∀ k : ℕ, k < L → ∃ e, N.ends e = (p.getVert k, p.getVert (k + 1)) ∨
      N.ends e = (p.getVert (k + 1), p.getVert k) := fun k hk =>
    N.exists_edge_of_adj (p.adj_getVert_succ hk)
  choose edgeAt hedgeAt using hedge
  let v : Fin (L + 1) → N.V := fun k => p.getVert k
  let c : Fin (L + 1) → N.E ⊕ N.S := fun k =>
    if hk : (k : ℕ) < L then .inl (edgeAt k hk) else z
  have hinj : ∀ a b : ℕ, a ≤ L → b ≤ L → p.getVert a = p.getVert b → a = b :=
    fun a b ha hb hab => hp.getVert_injOn ha hb hab
  refine hg L c v ⟨fun a b hab => ?_, fun a b hab => Fin.ext (hinj a b (by omega) (by omega) hab),
    fun k => ?_⟩
  · simp only [c] at hab
    by_cases ha : (a : ℕ) < L <;> by_cases hb : (b : ℕ) < L
    · rw [dite_eq_left ha, dite_eq_left hb] at hab
      have he := Sum.inl.inj hab
      have h1 := hedgeAt a ha
      have h2 := hedgeAt b hb
      rw [he] at h1
      refine Fin.ext ?_
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1] at h2 <;>
        simp only [Prod.mk.injEq] at h2
      · exact hinj a b (by omega) (by omega) h2.1
      · have := hinj a (b + 1) (by omega) (by omega) h2.1
        have := hinj (a + 1) b (by omega) (by omega) h2.2
        omega
      · have := hinj (a + 1) b (by omega) (by omega) h2.1
        have := hinj a (b + 1) (by omega) (by omega) h2.2
        omega
      · exact hinj a b (by omega) (by omega) h2.2
    · rw [dite_eq_left ha, dite_eq_right hb] at hab
      have h := hzp _ hab.symm a ha
      rcases hedgeAt a ha with h' | h'
      · exact absurd h' h.1
      · exact absurd h' h.2
    · rw [dite_eq_right ha, dite_eq_left hb] at hab
      have h := hzp _ hab b hb
      rcases hedgeAt b hb with h' | h'
      · exact absurd h' h.1
      · exact absurd h' h.2
    · exact Fin.ext (by omega)
  · by_cases hk : (k : ℕ) < L
    · have hk1 : ((k + 1 : Fin (L + 1)) : ℕ) = k + 1 := by
        rw [Fin.val_add_one_of_lt (by
          rw [Fin.lt_last_iff_ne_last]; intro h; rw [h] at hk; simp at hk)]
      simp only [c, v, dite_eq_left hk, augmentedEnds, hk1]
      exact hedgeAt k hk
    · have hkL : k = Fin.last L := Fin.ext (by have := k.2; simp; omega)
      subst hkL
      have hc : c (Fin.last L) = z := dite_eq_right (by simp)
      have hv1 : v (Fin.last L) = y := p.getVert_length
      have hv0 : v (Fin.last L + 1) = x := by
        simp only [v, Fin.last_add_one, Fin.val_zero, SimpleGraph.Walk.getVert_zero]
      rw [hc, hv1, hv0]
      exact hz

theorem girth_le_length_add_one {g : ℕ}
    (hg : ∀ (m : ℕ) (c : Fin (m + 1) → N.E ⊕ N.S) (v : Fin (m + 1) → N.V),
      IsCycle N.augmentedEnds c v → g ≤ m + 1)
    (i : N.S) (p : N.underlyingGraph.Walk (N.src i) (N.snk i)) (hp : p.IsPath) :
    g ≤ p.length + 1 :=
  N.girth_le_length_of_closing hg p hp (.inr i) (Or.inr rfl) fun _ h => nomatch h

theorem girth_le_dist_add_one (hconn : N.underlyingGraph.Connected) {g : ℕ}
    (hg : ∀ (m : ℕ) (c : Fin (m + 1) → N.E ⊕ N.S) (v : Fin (m + 1) → N.V),
      IsCycle N.augmentedEnds c v → g ≤ m + 1) (i : N.S) :
    g ≤ N.underlyingGraph.dist (N.src i) (N.snk i) + 1 := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist (N.src i) (N.snk i)
  have := N.girth_le_length_add_one hg i p (p.isPath_of_length_eq_dist hp)
  omega

theorem girth_le_card (hconn : N.underlyingGraph.Connected) {g : ℕ}
    (hg : ∀ (m : ℕ) (c : Fin (m + 1) → N.E ⊕ N.S) (v : Fin (m + 1) → N.V),
      IsCycle N.augmentedEnds c v → g ≤ m + 1) (i : N.S) : g ≤ Fintype.card N.V := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist (N.src i) (N.snk i)
  have hpath := p.isPath_of_length_eq_dist hp
  have h1 := N.girth_le_length_add_one hg i p hpath
  have h2 := hpath.length_lt
  omega

end Network

end B0082
