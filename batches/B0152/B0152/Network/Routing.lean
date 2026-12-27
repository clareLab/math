module

public import B0152.Network.Walk

@[expose] public section

namespace B0152

open B0073 Finset

variable (N : Network) {F J : Type*} [Field F] [DecidableEq J]

def routingBlock (u : N.V) (l : List N.E) (x : J → F) : List (N.Transmission F J) :=
  (orient N u l).map fun a => ⟨a.1, a.2, x⟩

def routingCode (owner : J → N.S) (path : J → List N.E) (msgs : List J) :
    List (N.Transmission F J) :=
  msgs.flatMap fun j => routingBlock N (N.src (owner j)) (path j) (Pi.single j 1)

def IsCausalAfter (owner : J → N.S) (A C : List (N.Transmission F J)) : Prop :=
  ∀ l₁ t l₂, C = l₁ ++ t :: l₂ → t.codingVector ∈ N.knowledge owner (A ++ l₁) (N.sender t)

variable {N}

theorem knowledge_mono (owner : J → N.S) {l l' : List (N.Transmission F J)}
    (h : ∀ t ∈ l, t ∈ l') (v : N.V) : N.knowledge owner l v ≤ N.knowledge owner l' v := by
  unfold Network.knowledge
  refine Submodule.span_mono (Set.union_subset_union le_rfl ?_)
  rintro x ⟨t, ht, hv, rfl⟩
  exact ⟨t, h t ht, hv, rfl⟩

theorem mem_knowledge_of_mem (owner : J → N.S) {l : List (N.Transmission F J)}
    {t : N.Transmission F J} (ht : t ∈ l) :
    t.codingVector ∈ N.knowledge owner l (N.receiver t) :=
  Submodule.subset_span (Or.inr ⟨t, ht, rfl, rfl⟩)

theorem single_mem_knowledge (owner : J → N.S) (l : List (N.Transmission F J)) (j : J) :
    Pi.single j 1 ∈ N.knowledge owner l (N.src (owner j)) :=
  Submodule.subset_span (Or.inl ⟨j, rfl, rfl⟩)

omit [Field F] [DecidableEq J] in
theorem routingBlock_split {u w : N.V} {l : List N.E} (h : IsEdgeWalk N u l w) (x : J → F) :
    ∀ l₁ t l₂, routingBlock N u l x = l₁ ++ t :: l₂ → t.codingVector = x ∧
      (N.sender t = u ∨ ∃ t' ∈ l₁, N.receiver t' = N.sender t ∧ t'.codingVector = x) := by
  induction h with
  | nil u =>
    intro l₁ t l₂ h
    simp [routingBlock, orient_nil] at h
  | @forward u w e l h1 _ ih =>
    intro l₁ t l₂ h
    rw [routingBlock, orient_cons_of_eq N l h1, List.map_cons] at h
    rcases l₁ with _ | ⟨t₀, l₁⟩
    · simp only [List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨rfl, Or.inl (by simp [Network.sender, h1])⟩
    · simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨hx, h'⟩ := ih l₁ t l₂ h
      refine ⟨hx, Or.inr ?_⟩
      rcases h' with h' | ⟨t', ht', h''⟩
      · exact ⟨_, List.mem_cons_self, by simp [Network.receiver, h'], rfl⟩
      · exact ⟨t', List.mem_cons_of_mem _ ht', h''⟩
  | @backward u w e l h1 h2 _ ih =>
    intro l₁ t l₂ h
    rw [routingBlock, orient_cons_of_ne N l h1, List.map_cons] at h
    rcases l₁ with _ | ⟨t₀, l₁⟩
    · simp only [List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨rfl, Or.inl (by simp [Network.sender, h2])⟩
    · simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨hx, h'⟩ := ih l₁ t l₂ h
      refine ⟨hx, Or.inr ?_⟩
      rcases h' with h' | ⟨t', ht', h''⟩
      · exact ⟨_, List.mem_cons_self, by simp [Network.receiver, h'], rfl⟩
      · exact ⟨t', List.mem_cons_of_mem _ ht', h''⟩

omit [Field F] [DecidableEq J] in
theorem routingBlock_last {u w : N.V} {l : List N.E} (h : IsEdgeWalk N u l w) (x : J → F) :
    w = u ∨ ∃ t ∈ routingBlock N u l x, N.receiver t = w ∧ t.codingVector = x := by
  induction h with
  | nil u => exact Or.inl rfl
  | @forward u w e l h1 _ ih =>
    right
    rw [routingBlock, orient_cons_of_eq N l h1, List.map_cons]
    rcases ih with h | ⟨t, ht, h'⟩
    · exact ⟨_, List.mem_cons_self, by simp [Network.receiver, h], rfl⟩
    · exact ⟨t, List.mem_cons_of_mem _ ht, h'⟩
  | @backward u w e l h1 h2 _ ih =>
    right
    rw [routingBlock, orient_cons_of_ne N l h1, List.map_cons]
    rcases ih with h | ⟨t, ht, h'⟩
    · exact ⟨_, List.mem_cons_self, by simp [Network.receiver, h], rfl⟩
    · exact ⟨t, List.mem_cons_of_mem _ ht, h'⟩

theorem isCausalAfter_routingBlock (owner : J → N.S) (A : List (N.Transmission F J)) (j : J)
    {l : List N.E} {w : N.V} (h : IsEdgeWalk N (N.src (owner j)) l w) :
    IsCausalAfter N owner A (routingBlock N (N.src (owner j)) l (Pi.single j 1)) := by
  intro l₁ t l₂ hb
  obtain ⟨hx, hs | ⟨t', ht', hr, hx'⟩⟩ := routingBlock_split h _ l₁ t l₂ hb
  · rw [hx, hs]
    exact single_mem_knowledge owner _ j
  · rw [hx, ← hr, ← hx']
    exact mem_knowledge_of_mem owner (List.mem_append_right A ht')

theorem isCausalAfter_append (owner : J → N.S) {A C₁ C₂ : List (N.Transmission F J)}
    (h₁ : IsCausalAfter N owner A C₁) (h₂ : IsCausalAfter N owner (A ++ C₁) C₂) :
    IsCausalAfter N owner A (C₁ ++ C₂) := by
  intro l₁ t l₂ h
  rcases List.append_eq_append_iff.1 h with ⟨a', rfl, h'⟩ | ⟨c', hc, h'⟩
  · have := h₂ a' t l₂ h'
    rwa [List.append_assoc] at this
  · rcases c' with _ | ⟨t₀, c'⟩
    · simp only [List.append_nil] at hc
      subst hc
      have := h₂ [] t l₂ (by simpa using h'.symm)
      simpa using this
    · simp only [List.cons_append, List.cons.injEq] at h'
      obtain ⟨rfl, -⟩ := h'
      exact h₁ l₁ _ c' hc

theorem isCausalAfter_routingCode (owner : J → N.S) (path : J → List N.E)
    (hpath : ∀ j, IsEdgeWalk N (N.src (owner j)) (path j) (N.snk (owner j))) (msgs : List J) :
    ∀ A, IsCausalAfter N owner A (routingCode N owner path msgs : List (N.Transmission F J)) := by
  induction msgs with
  | nil =>
    intro A l₁ t l₂ h
    simp [routingCode] at h
  | cons j msgs ih =>
    intro A
    rw [routingCode, List.flatMap_cons]
    exact isCausalAfter_append owner (isCausalAfter_routingBlock owner A j (hpath j)) (ih _)

theorem isLinearCode_routingCode (owner : J → N.S) (path : J → List N.E)
    (hpath : ∀ j, IsEdgeWalk N (N.src (owner j)) (path j) (N.snk (owner j))) (msgs : List J)
    (hmsgs : ∀ j, j ∈ msgs) :
    N.IsLinearCode owner (routingCode N owner path msgs : List (N.Transmission F J)) := by
  refine ⟨fun l₁ t l₂ h => ?_, fun j => ?_⟩
  · simpa using isCausalAfter_routingCode owner path hpath msgs [] l₁ t l₂ h
  · rcases routingBlock_last (hpath j) (Pi.single j (1 : F)) with h | ⟨t, ht, hr, hx⟩
    · rw [h]
      exact single_mem_knowledge owner _ j
    · rw [← hr, ← hx]
      refine mem_knowledge_of_mem owner ?_
      exact List.mem_flatMap.2 ⟨j, hmsgs j, ht⟩

theorem load_routingCode (owner : J → N.S) (path : J → List N.E) (msgs : List J) (e : N.E) :
    N.load (routingCode N owner path msgs : List (N.Transmission F J)) e =
      (msgs.map fun j => (path j).countP fun f => f = e).sum := by
  induction msgs with
  | nil => rfl
  | cons j msgs ih =>
    rw [Network.load] at ih ⊢
    rw [routingCode, List.flatMap_cons, List.countP_append, ← routingCode, ih, List.map_cons,
      List.sum_cons]
    congr 1
    rw [routingBlock, List.countP_map]
    conv_rhs => rw [← map_fst_orient N (N.src (owner j)) (path j), List.countP_map]
    rfl

end B0152
