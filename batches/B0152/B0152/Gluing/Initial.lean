module

public import B0152.Gluing.Defs
public import B0152.Multigraph.Girth

@[expose] public section

namespace B0152

open B0073

namespace GluingData

variable {G : GluingData}

def edgeCopy : G.Edge → Σ i, Fin (G.copies i)
  | .inl ⟨i, x, _⟩ => ⟨i, x⟩
  | .inr ⟨i, _, x, _, _⟩ => ⟨i, x⟩

def vertexCopy : G.Vertex → Option (Σ i, Fin (G.copies i))
  | .inr (.inl ⟨i, x, _⟩) => some ⟨i, x⟩
  | _ => none

def emptyStage : G.Stage := fun _ _ => none

theorem vertexCopy_of_eq_copy {z : G.Vertex} {i : G.I} {x : Fin (G.copies i)}
    {w : (G.layer i).V} (h : z = copy i x w) (hz : z ≠ .inl ()) :
    vertexCopy z = some ⟨i, x⟩ := by
  have hw : w ≠ G.hub i := fun e => hz (by rw [h, e, copy_hub])
  rw [h, copy_of_ne x hw]
  rfl

theorem vertexCopy_of_joins {i : G.I} {x : Fin (G.copies i)} {a : (G.layer i).E ⊕ (G.layer i).S}
    {z z' : G.Vertex} (h : Joins edgeEnds (.inl ⟨i, x, a⟩ : G.Edge) z z') (hz : z ≠ .inl ()) :
    vertexCopy z = some ⟨i, x⟩ := by
  rcases h with h | h <;> simp only [edgeEnds, Prod.mk.injEq] at h
  · exact vertexCopy_of_eq_copy h.1.symm hz
  · exact vertexCopy_of_eq_copy h.2.symm hz

theorem isLayerEdge_of_mem_present_empty {s : G.Edge} (h : s ∈ present (emptyStage (G := G))) :
    ∃ i x a, s = .inl ⟨i, x, a⟩ := by
  rcases s with ⟨i, x, a⟩ | ⟨i, m, x, d, b⟩
  · exact ⟨i, x, a, rfl⟩
  · exact absurd h (by simp [present, IsPresent, emptyStage])

theorem edgeCopy_eq_of_joins {s s' : G.Edge} {z z' z'' : G.Vertex}
    (hs : ∃ i x a, s = .inl ⟨i, x, a⟩) (hs' : ∃ i x a, s' = .inl ⟨i, x, a⟩)
    (h : Joins edgeEnds s z' z) (h' : Joins edgeEnds s' z z'') (hz : z ≠ .inl ()) :
    edgeCopy s = edgeCopy s' := by
  obtain ⟨i, x, a, rfl⟩ := hs
  obtain ⟨i', x', a', rfl⟩ := hs'
  have e1 := vertexCopy_of_joins h.symm hz
  have e2 := vertexCopy_of_joins h' hz
  rw [e1] at e2
  exact Option.some_injective _ e2

theorem cycleBound_emptyStage {g : ℕ}
    (hL : ∀ i, CycleBound (G.layer i).augmentedEnds Set.univ g) :
    CycleBound edgeEnds (present (emptyStage (G := G))) g := by
  intro n c v hc hm
  have hlayer : ∀ j, ∃ i x a, c j = .inl ⟨i, x, a⟩ := fun j =>
    isLayerEdge_of_mem_present_empty (hm j)
  have hstep : ∀ t, edgeCopy (cyclicEdge c t) ≠ edgeCopy (cyclicEdge c (t + 1)) →
      cyclicVertex v (t + 1) = .inl () := by
    intro t hne
    by_contra hz
    exact hne (edgeCopy_eq_of_joins (hlayer _) (hlayer _) (joins_cyclicEdge hc t)
      (joins_cyclicEdge hc (t + 1)) hz)
  have hper : ∀ t, cyclicEdge c (t + (n + 1)) = cyclicEdge c t := fun t => by
    unfold cyclicEdge
    simp only [Nat.add_mod_right]
  have hconst : ∀ t, edgeCopy (cyclicEdge c t) = edgeCopy (cyclicEdge c (t + 1)) := by
    intro t₀
    by_contra hne
    have hz := hstep t₀ hne
    have hall : ∀ j, j ≤ n →
        edgeCopy (cyclicEdge c (t₀ + 1 + j)) = edgeCopy (cyclicEdge c (t₀ + 1)) := by
      intro j hj
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [← ih (by omega)]
        by_contra hne'
        have hz' := hstep (t₀ + 1 + j) (Ne.symm hne')
        exact cyclicVertex_ne hc (s := t₀ + 1) (t := t₀ + 1 + j + 1) (by omega) (by omega)
          (hz.trans hz'.symm)
    have := hall n le_rfl
    rw [show t₀ + 1 + n = t₀ + (n + 1) by omega, hper] at this
    exact hne this
  have hzero : ∀ t, edgeCopy (cyclicEdge c t) = edgeCopy (cyclicEdge c 0) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [← hconst t, ih]
  have hfin : ∀ j : Fin (n + 1), cyclicEdge c j.val = c j := fun j => by
    unfold cyclicEdge
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt j.isLt)
  rcases hix : edgeCopy (cyclicEdge c 0) with ⟨i, x⟩
  have hsame : ∀ j, ∃ a, c j = .inl ⟨i, x, a⟩ := by
    intro j
    obtain ⟨i', x', a', hj⟩ := hlayer j
    have e := hzero j.val
    rw [hfin j, hj, hix] at e
    simp only [edgeCopy, Sigma.mk.inj_iff] at e
    obtain ⟨rfl, e⟩ := e
    cases e
    exact ⟨a', hj⟩
  choose a ha using hsame
  have hvert : ∀ j, ∃ w, v j = copy i x w := by
    intro j
    have e := hc.2.2 j
    rw [ha j] at e
    rcases e with e | e <;> simp only [edgeEnds, Prod.mk.injEq] at e
    · exact ⟨_, e.1.symm⟩
    · exact ⟨_, e.2.symm⟩
  choose w hw using hvert
  have hcyc : IsCycle (G.layer i).augmentedEnds a w := by
    refine ⟨fun j j' e => hc.1 (by rw [ha j, ha j', e]), fun j j' e => hc.2.1
      (by rw [hw j, hw j', e]), fun j => ?_⟩
    have e := hc.2.2 j
    rw [ha j, hw j, hw (j + 1)] at e
    rcases e with e | e <;> simp only [edgeEnds, Prod.mk.injEq] at e
    · exact Or.inl (Prod.ext (copy_injective i x e.1) (copy_injective i x e.2))
    · exact Or.inr (Prod.ext (copy_injective i x e.1) (copy_injective i x e.2))
  exact hL i n a w hcyc fun _ => Set.mem_univ _

end GluingData

end B0152
