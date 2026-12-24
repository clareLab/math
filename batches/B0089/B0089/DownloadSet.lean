module

public import B0089.Sequence

@[expose] public section

namespace B0089

open B0009 B0009.Statements B0009.Resolution B0009.Pebbling B0009.Pebbling.XorPebbling
  B0009.Pebbling.Repeated B0009.Pebbling.Repeated.Downloads Finset

def Preserves (p : Shape) (k : Nat) (D E : Family) (X : Finset Nat) : Prop :=
  ∀ y, realized p k D y → y p.graph.target = false →
    (∀ v ∈ X, Sat idSubst y (axiomAt p.graph v)) → realized p k E y

variable {p : Shape} {k s a b : Nat}
  {T : Statements.Refutation (problem p.graph k) k s Semantic}

structure DownloadSet (T : Statements.Refutation (problem p.graph k) k s Semantic)
    (a b : Nat) (X : Finset Nat) : Prop where
  ordered : a ≤ b
  le_last : b ≤ T.last
  subset : X ⊆ p.vertices
  card_le : X.card ≤ T.downloads b - T.downloads a
  preserves : ∀ i, a ≤ i → i < b → Preserves p k (T.config i) (T.config (i + 1)) X

theorem exists_downloadSet (T : Statements.Refutation (problem p.graph k) k s Semantic)
    (ab : a ≤ b) (stop : b ≤ T.last) : ∃ X, DownloadSet T a b X := by
  induction b, ab using Nat.le_induction with
  | base => exact ⟨∅, le_rfl, stop, empty_subset _, by simp, fun _ _ _ => by omega⟩
  | succ b ab ih =>
    obtain ⟨X, seg⟩ := ih (by omega)
    obtain ⟨d, l, move, downloads_step, _⟩ := T.step b stop
    obtain ⟨Y, sub, cost, step⟩ := Reach.one move
    refine ⟨X ∪ Y, by omega, stop, union_subset seg.subset sub, ?_, ?_⟩
    · have h := (card_union_le ..).trans (Nat.add_le_add seg.card_le cost)
      have := T.mono ab seg.le_last
      omega
    · intro i ai ib y hreal no ok
      by_cases last : i = b
      · subst i
        exact step _ hreal no (fun v hv => ok v (mem_union_right _ hv))
      exact seg.preserves i ai (by omega) y hreal no (fun v hv => ok v (mem_union_left _ hv))

theorem DownloadSet.preserves_of_le {X : Finset Nat} (h : DownloadSet T a b X) {i j : Nat}
    (ai : a ≤ i) (ij : i ≤ j) (jb : j ≤ b) :
    Preserves p k (T.config i) (T.config j) X := by
  intro y before no ok
  induction j, ij using Nat.le_induction with
  | base => exact before
  | succ j ij ih =>
    exact h.preserves j (ai.trans ij) jb y (ih (by omega)) no ok

theorem mem_vertices_of_mem_boundary {D : Family} {v : Nat} (h : v ∈ boundary p k D) :
    v ∈ p.vertices := by
  have name : v ∈ names p := projected_blocks h
  obtain ⟨C, hC, mem⟩ := mem_biUnion.mp name
  obtain ⟨l, hl, rfl⟩ := mem_image.mp mem
  rcases mem_insert.mp hC with rfl | ax
  · obtain rfl := mem_singleton.mp hl
    exact p.graph.goal
  obtain ⟨u, hu, rfl⟩ := mem_image.mp ax
  rcases mem_insert.mp hl with rfl | parent
  · exact hu
  obtain ⟨w, hw, rfl⟩ := mem_image.mp parent
  exact p.graph.closed u hu hw

theorem boundary_card_le (T : Statements.Refutation (problem p.graph k) k s Semantic)
    (hk : 0 < k) {i : Nat} (hi : i ≤ T.last) :
    (boundary p k (T.config i)).card ≤ supportBound k (k+1) s := by
  have ok := T.within i hi
  exact (boundary_bound hk ok.2).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ok.1 _))

end B0089
