module

public import B0073.Statements.Main

@[expose] public section

namespace B0079

open B0073 B0073.Network

namespace Network

variable {N N' : Network} {F J J' : Type*} [Field F] [DecidableEq J] [DecidableEq J']
  {owner : J → N.S} {owner' : J' → N'.S}

def ValidAfter (N : Network) (owner : J → N.S) (l l' : List (N.Transmission F J)) : Prop :=
  ∀ l₁ t l₂, l' = l₁ ++ t :: l₂ → t.codingVector ∈ N.knowledge owner (l ++ l₁) (N.sender t)

theorem knowledge_mono {l l' : List (N.Transmission F J)} (h : ∀ t ∈ l, t ∈ l') (v : N.V) :
    N.knowledge owner l v ≤ N.knowledge owner l' v := by
  refine Submodule.span_mono ?_
  rintro x (hx | ⟨t, ht, htv, rfl⟩)
  · exact Or.inl hx
  · exact Or.inr ⟨t, h t ht, htv, rfl⟩

theorem single_mem_knowledge (l : List (N.Transmission F J)) (j : J) :
    Pi.single j 1 ∈ N.knowledge owner l (N.src (owner j)) :=
  Submodule.subset_span (Or.inl ⟨j, rfl, rfl⟩)

theorem codingVector_mem_knowledge {l : List (N.Transmission F J)} {t : N.Transmission F J}
    (ht : t ∈ l) : t.codingVector ∈ N.knowledge owner l (N.receiver t) :=
  Submodule.subset_span (Or.inr ⟨t, ht, rfl, rfl⟩)

omit [DecidableEq J'] in
theorem map_mem_knowledge (Φ : (J → F) →ₗ[F] (J' → F)) {l : List (N.Transmission F J)}
    {v : N.V} {K : Submodule F (J' → F)}
    (hown : ∀ j, N.src (owner j) = v → Φ (Pi.single j 1) ∈ K)
    (hrec : ∀ t ∈ l, N.receiver t = v → Φ t.codingVector ∈ K) {x : J → F}
    (hx : x ∈ N.knowledge owner l v) : Φ x ∈ K := by
  have h : N.knowledge owner l v ≤ K.comap Φ := by
    refine Submodule.span_le.2 ?_
    rintro y (⟨j, hj, rfl⟩ | ⟨t, ht, htv, rfl⟩)
    · exact hown j hj
    · exact hrec t ht htv
  exact h hx

theorem ValidAfter.nil (l : List (N.Transmission F J)) : ValidAfter N owner l [] := by
  intro l₁ t l₂ h
  simp at h

theorem ValidAfter.append {l l' l'' : List (N.Transmission F J)} (h₁ : ValidAfter N owner l l')
    (h₂ : ValidAfter N owner (l ++ l') l'') : ValidAfter N owner l (l' ++ l'') := by
  intro l₁ t l₂ h
  rcases List.append_eq_append_iff.1 h with ⟨a, rfl, ha⟩ | ⟨c, hc, hc'⟩
  · have := h₂ a t l₂ ha
    rwa [List.append_assoc] at this
  · cases c with
    | nil =>
      simp only [List.append_nil] at hc
      simp only [List.nil_append] at hc'
      have := h₂ [] t l₂ hc'.symm
      rwa [List.append_nil, hc] at this
    | cons s c =>
      simp only [List.cons_append, List.cons.injEq] at hc'
      obtain ⟨rfl, -⟩ := hc'
      exact h₁ l₁ t c hc

theorem ValidAfter.of_forall {l l' : List (N.Transmission F J)}
    (h : ∀ t ∈ l', t.codingVector ∈ N.knowledge owner l (N.sender t)) :
    ValidAfter N owner l l' := by
  intro l₁ t l₂ hl
  refine knowledge_mono (fun s hs => List.mem_append_left _ hs) _ (h t ?_)
  rw [hl]
  exact List.mem_append_right _ List.mem_cons_self

theorem ValidAfter.mono_left {l l₀ l' : List (N.Transmission F J)} (h : ∀ t ∈ l, t ∈ l₀)
    (hv : ValidAfter N owner l l') : ValidAfter N owner l₀ l' := by
  intro l₁ t l₂ hl
  refine knowledge_mono (fun s hs => ?_) _ (hv l₁ t l₂ hl)
  rcases List.mem_append.1 hs with hs | hs
  · exact List.mem_append_left _ (h s hs)
  · exact List.mem_append_right _ hs

theorem ValidAfter.flatMap {α : Type*} (f : α → List (N.Transmission F J)) :
    ∀ (xs : List α) (l : List (N.Transmission F J)),
      (∀ A x B, xs = A ++ x :: B → ValidAfter N owner (l ++ A.flatMap f) (f x)) →
        ValidAfter N owner l (xs.flatMap f)
  | [], l, _ => ValidAfter.nil l
  | x :: xs, l, h => by
    rw [List.flatMap_cons]
    refine ValidAfter.append (by simpa using h [] x xs rfl) ?_
    refine ValidAfter.flatMap f xs (l ++ f x) fun A y B hA => ?_
    have := h (x :: A) y B (by rw [hA]; rfl)
    rwa [List.flatMap_cons, ← List.append_assoc] at this

omit [DecidableEq J] in
theorem ValidAfter.map {α : Type*} {C : List α} {l : List (N'.Transmission F J')}
    (Ψ : α → N'.Transmission F J')
    (h : ∀ l₁ t l₂, C = l₁ ++ t :: l₂ →
      (Ψ t).codingVector ∈ N'.knowledge owner' (l ++ l₁.map Ψ) (N'.sender (Ψ t))) :
    ValidAfter N' owner' l (C.map Ψ) := by
  intro l₁ t l₂ hl
  obtain ⟨a, b, rfl, ha, hb⟩ := List.map_eq_append_iff.1 hl
  obtain ⟨t', b', rfl, ht', hb'⟩ := List.map_eq_cons_iff.1 hb
  rw [← ha, ← ht']
  exact h a t' b' rfl

theorem isLinearCode_of_validAfter {C : List (N.Transmission F J)}
    (hv : ValidAfter N owner [] C)
    (hd : ∀ j, Pi.single j 1 ∈ N.knowledge owner C (N.snk (owner j))) :
    N.IsLinearCode owner C :=
  ⟨fun l₁ t l₂ h => by simpa using hv l₁ t l₂ h, hd⟩

omit [Field F] [DecidableEq J] in
theorem load_le_one_of_nodup {C : List (N.Transmission F J)}
    (h : (C.map Transmission.edge).Nodup)
    (e : N.E) : N.load C e ≤ 1 := by
  have : N.load C e = (C.map Transmission.edge).count e := by
    simp only [load, List.count, List.countP_map]
    congr 1
  rw [this]
  exact List.nodup_iff_count_le_one.1 h e

end Network

end B0079
