module

public import B0126.Flow.Walk
public import B0126.Code.Load
public import B0079.Code.Valid

@[expose] public section

namespace B0126

open B0073 B0073.Network

namespace Network

variable {N : B0073.Network}

def forwardingBlock (F : Type*) [Field F] {J : Type*} [DecidableEq J] (W : List (N.E × Bool))
    (j : J) : List (N.Transmission F J) :=
  W.map fun d => ⟨d.1, d.2, Pi.single j 1⟩

variable {F J : Type*} [Field F] [DecidableEq J]

theorem validAfter_forwardingBlock {owner : J → N.S} (j : J) :
    ∀ (W : List (N.E × Bool)) (s t : N.V) (l : List (N.Transmission F J)),
    IsWalk N s W t → Pi.single j 1 ∈ N.knowledge owner l s →
    B0079.Network.ValidAfter N owner l (forwardingBlock F W j) ∧
      Pi.single j 1 ∈ N.knowledge owner (l ++ forwardingBlock F W j) t
  | [], s, t, l, hW, hj => by
    rw [isWalk_nil] at hW
    subst hW
    exact ⟨B0079.Network.ValidAfter.nil l, by simpa [forwardingBlock] using hj⟩
  | d :: W, s, t, l, hW, hj => by
    rw [isWalk_cons] at hW
    have hmem : Pi.single j 1 ∈
        N.knowledge owner (l ++ [⟨d.1, d.2, Pi.single j 1⟩]) (head N d) :=
      B0079.Network.codingVector_mem_knowledge (t := ⟨d.1, d.2, Pi.single j 1⟩)
        (List.mem_append_right _ (List.mem_singleton_self _))
    obtain ⟨h1, h2⟩ := validAfter_forwardingBlock j W (head N d) t _ hW.2 hmem
    have hcons : forwardingBlock F (d :: W) j =
        [⟨d.1, d.2, Pi.single j 1⟩] ++ forwardingBlock F W j := rfl
    rw [hcons]
    refine ⟨B0079.Network.ValidAfter.append (B0079.Network.ValidAfter.of_forall ?_) h1, ?_⟩
    · intro x hx
      rw [List.mem_singleton.mp hx]
      show Pi.single j 1 ∈ N.knowledge owner l (tail N d)
      rw [hW.1]
      exact hj
    · rw [← List.append_assoc]
      exact h2

theorem load_forwardingBlock (W : List (N.E × Bool)) (j : J) (e : N.E) :
    N.load (forwardingBlock F W j) e = W.count (e, true) + W.count (e, false) := by
  induction W with
  | nil => simp [forwardingBlock, load]
  | cons d W ih =>
    obtain ⟨e', b'⟩ := d
    have h : forwardingBlock F ((e', b') :: W) j =
        ⟨e', b', Pi.single j 1⟩ :: forwardingBlock F W j := rfl
    rw [h, load_cons, ih, List.count_cons, List.count_cons]
    by_cases he : e' = e
    · subst he
      cases b' <;> simp <;> omega
    · simp [he]

theorem achievesRate_of_walks {k n : ℕ} (walk : N.S × Fin k → List (N.E × Bool))
    (hwalk : ∀ j, IsWalk N (N.src j.1) (walk j) (N.snk j.1))
    (hload : ∀ e, ∑ j, ((walk j).count (e, true) + (walk j).count (e, false)) ≤ N.cap e * n) :
    N.AchievesRate F k n := by
  let f : N.S × Fin k → List (N.Transmission F (N.S × Fin k)) :=
    fun j => forwardingBlock F (walk j) j
  refine ⟨(Finset.univ : Finset (N.S × Fin k)).toList.flatMap f,
    B0079.Network.isLinearCode_of_validAfter ?_ fun j => ?_, fun e => ?_⟩
  · refine B0079.Network.ValidAfter.flatMap f _ [] fun A x B _ => ?_
    exact (validAfter_forwardingBlock (F := F) x (walk x) _ _ _ (hwalk x)
      (B0079.Network.single_mem_knowledge _ x)).1
  · have h := (validAfter_forwardingBlock (F := F) j (walk j) _ _ [] (hwalk j)
      (B0079.Network.single_mem_knowledge (owner := Prod.fst) [] j)).2
    refine B0079.Network.knowledge_mono (fun x hx => ?_) _ h
    rw [List.nil_append] at hx
    exact List.mem_flatMap.mpr ⟨j, Finset.mem_toList.mpr (Finset.mem_univ j), hx⟩
  · rw [load_flatMap, Finset.sum_map_toList]
    simp only [f, load_forwardingBlock]
    exact hload e

end Network

end B0126
