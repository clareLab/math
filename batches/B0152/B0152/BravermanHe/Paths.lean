module

public import B0152.BravermanHe.Check
public import B0152.Network.Walk

@[expose] public section

namespace B0152.BravermanHe

open B0073 B0073.BravermanHe

def toEdge (q : ℕ) : network.E :=
  if h : q < 910 ∧ q ∉ deleted then ⟨⟨q, h.1⟩, h.2⟩ else ⟨⟨0, by decide⟩, by decide⟩

def toSession (q : ℕ) : network.S :=
  if h : q < 910 ∧ q ∈ deleted ∧ q ∉ nonSessions then ⟨⟨q, h.1⟩, h.2⟩
  else ⟨⟨7, by decide⟩, by decide⟩

theorem toEdge_val {q : ℕ} (h : q < 910 ∧ q ∉ deleted) : (toEdge q).val.val = q := by
  simp [toEdge, h]

theorem ends_toEdge {q : ℕ} (h : q < 910 ∧ q ∉ deleted) :
    network.ends (toEdge q) = endpointsOf incidenceTable q := by
  rw [← endpoints_eq]
  exact congrArg endpoints (toEdge_val h)

theorem src_eq (s : network.S) : network.src s = (endpointsOf incidenceTable s.val.val).1 := by
  rw [← endpoints_eq]
  rfl

theorem snk_eq (s : network.S) : network.snk s = (endpointsOf incidenceTable s.val.val).2 := by
  rw [← endpoints_eq]
  rfl

theorem eq_toSession_iff {q : ℕ} (hq : q ∈ sessionList) (s : network.S) :
    q = s.val.val ↔ s = toSession q := by
  have hq' := (sessionList_spec q (sessionList_lt q hq)).2 hq
  have hv : (toSession q).val.val = q := by
    simp [toSession, sessionList_lt q hq, hq']
  constructor
  · intro h
    apply Subtype.ext
    apply Fin.ext
    rw [hv, h]
  · rintro rfl
    exact hv.symm

theorem countP_map_toEdge {l : List ℕ} (hl : ∀ q ∈ l, q < 910 ∧ q ∉ deleted) (e : network.E) :
    ((l.map toEdge).countP fun f => f = e) = l.countP fun r => r == e.val.val := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    rw [List.map_cons, List.countP_cons, List.countP_cons,
      ih fun r hr => hl r (List.mem_cons_of_mem _ hr)]
    have hq := hl q List.mem_cons_self
    have : toEdge q = e ↔ q = e.val.val := by
      constructor
      · rintro rfl
        exact (toEdge_val hq).symm
      · intro h
        apply Subtype.ext
        apply Fin.ext
        rw [toEdge_val hq, h]
    by_cases h : q = e.val.val
    · have h' : toEdge q = e := this.2 h
      subst h
      simp [h']
    · have h' : ¬ toEdge q = e := fun c => h (this.1 c)
      simp [h, h']

theorem walkCheck_spec (l : List ℕ) (u t : Fin 182) (h : walkCheck u.val l t.val = true) :
    IsEdgeWalk network u (l.map toEdge) t ∧ ∀ q ∈ l, q < 910 ∧ q ∉ deleted := by
  induction l generalizing u with
  | nil =>
    have : u = t := Fin.ext (by simpa [walkCheck] using h)
    subst this
    exact ⟨IsEdgeWalk.nil _, by simp⟩
  | cons q l ih =>
    simp only [walkCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hq, hd⟩, h⟩ := h
    have hd' : q ∉ deleted := by simpa using hd
    have hends := ends_toEdge ⟨hq, hd'⟩
    rw [List.map_cons]
    split_ifs at h with h1
    · have h1' : (network.ends (toEdge q)).1 = u := by
        rw [hends]
        exact Fin.ext (by simpa using h1)
      obtain ⟨hw, hl⟩ := ih (endpointsOf incidenceTable q).2 h
      refine ⟨IsEdgeWalk.forward h1' (by rw [hends]; exact hw), fun r hr => ?_⟩
      rcases List.mem_cons.1 hr with rfl | hr
      · exact ⟨hq, hd'⟩
      · exact hl r hr
    · simp only [Bool.and_eq_true] at h
      obtain ⟨h2, h⟩ := h
      have h1' : (network.ends (toEdge q)).1 ≠ u := by
        rw [hends]
        intro c
        exact h1 (by simp [c])
      have h2' : (network.ends (toEdge q)).2 = u := by
        rw [hends]
        exact Fin.ext (by simpa using h2)
      obtain ⟨hw, hl⟩ := ih (endpointsOf incidenceTable q).1 h
      refine ⟨IsEdgeWalk.backward h1' h2' (by rw [hends]; exact hw), fun r hr => ?_⟩
      rcases List.mem_cons.1 hr with rfl | hr
      · exact ⟨hq, hd'⟩
      · exact hl r hr

theorem entry_spec {x : WeightedPath} (hx : x ∈ pathTable) :
    x.session ∈ sessionList ∧ (∀ q ∈ x.edges, q < 910 ∧ q ∉ deleted) ∧
      ∀ s : network.S, x.session = s.val.val →
        IsEdgeWalk network (network.src s) (x.edges.map toEdge) (network.snk s) := by
  have h := entryCheck_all x hx
  simp only [entryCheck, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have hw := walkCheck_spec x.edges _ _ h2
  refine ⟨List.contains_iff_mem.1 h1, hw.2, fun s hs => ?_⟩
  rw [src_eq, snk_eq, ← hs]
  exact hw.1

end B0152.BravermanHe
