module

public import B0010.Procedure

@[expose] public section

namespace B0010

open B0010.Statements

variable {n n' : ℕ}

def Forces (S : Family n) (x : Fin n) (b : Bool) : Prop :=
  ∀ U s, S U s → ∀ hx : x ∈ U, s ⟨x, hx⟩ = b

theorem Forces.mono {S T : Family n} (h : Subfamily T S) {x : Fin n} {b : Bool}
    (hS : Forces S x b) : Forces T x b :=
  fun U s hs hx => hS U s (h U s hs) hx

theorem exists_extension_aux {w : ℕ} {S : Family n} (hS : Forth w S) {U : Finset (Fin n)}
    {s : Partial U} (hs : S U s) (D : Finset (Fin n)) :
    ∀ (W : Finset (Fin n)) (h : U ⊆ W), U ∪ D = W → W.card ≤ w →
      ∃ s' : Partial W, S W s' ∧ restrict h s' = s := by
  refine Finset.induction_on D ?_ ?_
  · intro W h hW _
    rw [Finset.union_empty] at hW
    subst hW
    exact ⟨s, hs, rfl⟩
  · intro a D _ ih W h hW hc
    have hsub : U ∪ D ⊆ W := by
      rw [← hW]
      exact Finset.union_subset_union (Finset.Subset.refl U) (Finset.subset_insert a D)
    obtain ⟨s0, hs0, hr0⟩ :=
      ih (U ∪ D) Finset.subset_union_left rfl ((Finset.card_le_card hsub).trans hc)
    by_cases haD : a ∈ U ∪ D
    · have hWe : W = U ∪ D := by
        rw [← hW]
        ext x
        simp only [Finset.mem_union, Finset.mem_insert] at haD ⊢
        constructor
        · rintro (hx | rfl | hx)
          · exact Or.inl hx
          · exact haD
          · exact Or.inr hx
        · rintro (hx | hx)
          · exact Or.inl hx
          · exact Or.inr (Or.inr hx)
      subst hWe
      exact ⟨s0, hs0, hr0⟩
    · have hWe : W = insert a (U ∪ D) := by
        rw [← hW]
        ext x
        simp only [Finset.mem_union, Finset.mem_insert]
        tauto
      subst hWe
      have hlt : (U ∪ D).card < w := by
        rw [Finset.card_insert_of_notMem haD] at hc
        omega
      obtain ⟨s1, hs1, hr1⟩ := hS (U ∪ D) s0 hs0 hlt a
      refine ⟨s1, hs1, ?_⟩
      rw [← hr0, ← hr1]
      rfl

theorem exists_extension {w : ℕ} {S : Family n} (hS : Forth w S) {U W : Finset (Fin n)}
    (h : U ⊆ W) (hW : W.card ≤ w) {s : Partial U} (hs : S U s) :
    ∃ s' : Partial W, S W s' ∧ restrict h s' = s :=
  exists_extension_aux hS hs W W h (Finset.union_eq_right.2 h) hW

theorem forces_of_clause {w : ℕ} {F : CNF n} {S : Family n} (hS : Consistent w S)
    (hF : ∀ U s, S U s → PartialSatisfies F U s) {c : Clause n} (hc : c ∈ F) {y : Fin n}
    (hcard : (insert y (c.map Prod.fst).toFinset).card ≤ w)
    (hl : ∀ l ∈ c, l = (y, true) ∨ Forces S l.1 (!l.2)) : Forces S y true := by
  intro U s hs hy
  have h1 : ({y} : Finset (Fin n)) ⊆ U := Finset.singleton_subset_iff.2 hy
  have hs1 := hS.1 {y} U h1 s hs
  have h2 : ({y} : Finset (Fin n)) ⊆ insert y (c.map Prod.fst).toFinset :=
    Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)
  obtain ⟨s', hs', hr⟩ := exists_extension hS.2 h2 hcard hs1
  have hmem : ∀ l ∈ c, l.1 ∈ insert y (c.map Prod.fst).toFinset := by
    intro l hl
    exact Finset.mem_insert_of_mem (List.mem_toFinset.2 (List.mem_map_of_mem hl))
  obtain ⟨l, hlc, hsl⟩ := hF _ s' hs' c hc hmem
  have hval : s ⟨y, hy⟩ = s' ⟨y, Finset.mem_insert_self _ _⟩ := by
    have e := congrFun hr ⟨y, Finset.mem_singleton_self y⟩
    exact e.symm
  rw [hval]
  rcases hl l hlc with rfl | hfl
  · exact hsl
  · have e := hfl _ s' hs' (hmem l hlc)
    rw [e] at hsl
    cases h : l.2 <;> simp [h] at hsl

def relative (S : Family n) (P : Finset (Fin n)) (α : Partial P) : Family n :=
  fun U s => ∃ ρ : Partial (P ∪ U), S (P ∪ U) ρ ∧
    restrict Finset.subset_union_left ρ = α ∧ restrict Finset.subset_union_right ρ = s

theorem relative_sub {S : Family n} (hS : DownwardClosed S) (P : Finset (Fin n))
    (α : Partial P) : Subfamily (relative S P α) S := by
  rintro U s ⟨ρ, hρ, -, rfl⟩
  exact hS U (P ∪ U) Finset.subset_union_right ρ hρ

theorem relative_consistent {k w : ℕ} {S : Family n} (hS : Consistent k S)
    {P : Finset (Fin n)} (α : Partial P) (hw : P.card + w ≤ k) :
    Consistent w (relative S P α) := by
  refine ⟨?_, ?_⟩
  · rintro U W h s ⟨ρ, hρ, hα, rfl⟩
    have hPU : P ∪ U ⊆ P ∪ W := Finset.union_subset_union (Finset.Subset.refl P) h
    refine ⟨restrict hPU ρ, hS.1 _ _ hPU ρ hρ, ?_, rfl⟩
    rw [← hα]
    rfl
  · rintro U s ⟨ρ, hρ, hα, rfl⟩ hU x
    have hPU : P ∪ U ⊆ P ∪ insert x U :=
      Finset.union_subset_union (Finset.Subset.refl P) (Finset.subset_insert x U)
    have hc : (P ∪ insert x U).card ≤ k := by
      have e1 := Finset.card_union_le P (insert x U)
      have e2 := Finset.card_insert_le x U
      omega
    obtain ⟨ρ', hρ', hr⟩ := exists_extension hS.2 hPU hc hρ
    refine ⟨restrict Finset.subset_union_right ρ', ⟨ρ', hρ', ?_, rfl⟩, ?_⟩
    · rw [← hα, ← hr]
      rfl
    · rw [← hr]
      rfl

theorem relative_forces {S : Family n} {P : Finset (Fin n)} (α : Partial P) {y : Fin n}
    (hy : y ∈ P) : Forces (relative S P α) y (α ⟨y, hy⟩) := by
  rintro U s ⟨ρ, -, hα, rfl⟩ hyU
  rw [← hα]
  rfl

theorem condition_supported_relative {S : Family n} {r : System n} (hs : Supported S r)
    (P : Finset (Fin n)) (α : Partial P) : Supported (relative S P α) (condition r P α) := by
  intro U s h
  obtain ⟨ρ, h1, h2, h3⟩ := condition_supported hs U s h
  exact ⟨ρ, h3, h1, h2⟩

def push {α β : Type*} [Fintype α] [DecidableEq β] (φ : α → β) (f : α → ℤ) (b : β) : ℤ :=
  ∑ a, if φ a = b then f a else 0

theorem push_push {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq β] [DecidableEq γ]
    (φ : α → β) (ψ : β → γ) (f : α → ℤ) :
    push ψ (push φ f) = push (fun a => ψ (φ a)) f := by
  funext c
  unfold push
  have e : ∀ b, (if ψ b = c then ∑ a, (if φ a = b then f a else 0) else 0) =
      ∑ a, if φ a = b then (if ψ (φ a) = c then f a else 0) else 0 := by
    intro b
    by_cases hb : ψ b = c
    · rw [ite_eq_left hb]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : φ a = b
      · rw [ite_eq_left ha, ite_eq_left ha, ite_eq_left (by rw [ha]; exact hb)]
      · rw [ite_eq_right ha, ite_eq_right ha]
    · rw [ite_eq_right hb]
      symm
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases ha : φ a = b
      · rw [ite_eq_left ha, ite_eq_right (by rw [ha]; exact hb)]
      · rw [ite_eq_right ha]
  rw [Finset.sum_congr rfl fun b _ => e b, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_ite_eq]
  simp

theorem sum_push {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (φ : α → β)
    (f : α → ℤ) : ∑ b, push φ f b = ∑ a, f a := by
  unfold push
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_ite_eq]
  simp

theorem marginal_eq_push {U W : Finset (Fin n)} (h : U ⊆ W) (f : Partial W → ℤ) :
    marginal h f = push (restrict h) f := rfl

def pull (e : Fin n ↪ Fin n') (U : Finset (Fin n)) (s : Partial (U.map e)) : Partial U :=
  fun x => s ⟨e x.1, Finset.mem_map_of_mem e x.2⟩

def pullback (e : Fin n ↪ Fin n') (S : Family n') : Family n :=
  fun U s => ∃ s' : Partial (U.map e), S (U.map e) s' ∧ pull e U s' = s

def pullSystem (e : Fin n ↪ Fin n') (r : System n') : System n :=
  fun U => push (pull e U) (r (U.map e))

theorem pull_restrict (e : Fin n ↪ Fin n') {U W : Finset (Fin n)} (h : U ⊆ W)
    (s : Partial (W.map e)) :
    pull e U (restrict (Finset.map_subset_map.2 h) s) = restrict h (pull e W s) := rfl

theorem pullback_mono (e : Fin n ↪ Fin n') {S T : Family n'} (h : Subfamily S T) :
    Subfamily (pullback e S) (pullback e T) := by
  rintro U s ⟨s', hs', rfl⟩
  exact ⟨s', h _ s' hs', rfl⟩

theorem pullback_consistent (e : Fin n ↪ Fin n') {w : ℕ} {S : Family n'}
    (hS : Consistent w S) : Consistent w (pullback e S) := by
  refine ⟨?_, ?_⟩
  · rintro U W h s ⟨s', hs', rfl⟩
    exact ⟨_, hS.1 _ _ (Finset.map_subset_map.2 h) s' hs', pull_restrict e h s'⟩
  · rintro U s ⟨s', hs', rfl⟩ hU x
    have hm : U.map e ⊆ (insert x U).map e :=
      Finset.map_subset_map.2 (Finset.subset_insert x U)
    have hc : ((insert x U).map e).card ≤ w := by
      rw [Finset.card_map]
      have := Finset.card_insert_le x U
      omega
    obtain ⟨s'', hs'', hr⟩ := exists_extension hS.2 hm hc hs'
    refine ⟨pull e (insert x U) s'', ⟨s'', hs'', rfl⟩, ?_⟩
    rw [← hr]
    rfl

theorem pullback_localHom (e : Fin n ↪ Fin n') {F : CNF n} {F' : CNF n'} {k : ℕ}
    (hF : ∀ c ∈ F, c.map (fun l => (e l.1, l.2)) ∈ F') :
    Subfamily (pullback e (localHom F' k)) (localHom F k) := by
  rintro U s ⟨s', ⟨hk, hsat⟩, rfl⟩
  refine ⟨by rw [Finset.card_map] at hk; exact hk, ?_⟩
  intro c hc hcU
  have hc' : ∀ l ∈ c.map (fun l => (e l.1, l.2)), l.1 ∈ U.map e := by
    intro l hl
    obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl
    exact Finset.mem_map_of_mem e (hcU l0 hl0)
  obtain ⟨l, hl, hsl⟩ := hsat _ (hF c hc) hc'
  obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl
  exact ⟨l0, hl0, hsl⟩

theorem pullback_rounds (e : Fin n ↪ Fin n') {F : CNF n} {F' : CNF n'} {k : ℕ}
    (hF : ∀ c ∈ F, c.map (fun l => (e l.1, l.2)) ∈ F') :
    Subfamily (pullback e (rounds F' k 0)) (rounds F k 0) := by
  refine sub_rounds_zero ?_ (pullback_consistent e (rounds_consistent F' k 0))
  intro U s hs
  exact pullback_localHom e hF U s (pullback_mono e (rounds_sub_localHom F' k 0) U s hs)

theorem forces_pullback (e : Fin n ↪ Fin n') {S : Family n'} {x : Fin n} {b : Bool}
    (h : Forces S (e x) b) : Forces (pullback e S) x b := by
  rintro U s ⟨s', hs', rfl⟩ hx
  exact h _ s' hs' (Finset.mem_map_of_mem e hx)

theorem forces_of_pullback (e : Fin n ↪ Fin n') {S : Family n'} (hS : DownwardClosed S)
    {x : Fin n} {b : Bool} (h : Forces (pullback e S) x b) : Forces S (e x) b := by
  intro U s hs hx
  have hsub : ({x} : Finset (Fin n)).map e ⊆ U := by
    rw [Finset.map_singleton]
    exact Finset.singleton_subset_iff.2 hx
  have e1 := h {x} (pull e {x} (restrict hsub s)) ⟨_, hS _ _ hsub s hs, rfl⟩
    (Finset.mem_singleton_self x)
  exact e1

theorem pullSystem_compatible (e : Fin n ↪ Fin n') {w : ℕ} {r : System n'}
    (hr : Compatible w r) : Compatible w (pullSystem e r) := by
  intro U W h hW
  have hm : U.map e ⊆ W.map e := Finset.map_subset_map.2 h
  have hWm : (W.map e).card ≤ w := by
    rw [Finset.card_map]
    exact hW
  unfold pullSystem
  rw [marginal_eq_push, push_push, ← hr (U.map e) (W.map e) hm hWm, marginal_eq_push,
    push_push]
  rfl

theorem pullSystem_normalized (e : Fin n ↪ Fin n') {r : System n'} (hr : Normalized r) :
    Normalized (pullSystem e r) := by
  unfold Normalized mass pullSystem
  rw [sum_push]
  have e1 : mass r ((∅ : Finset (Fin n)).map e) = 1 := by
    rw [Finset.map_empty]
    exact hr
  exact e1

theorem pullSystem_supported (e : Fin n ↪ Fin n') {S : Family n'} {r : System n'}
    (hr : Supported S r) : Supported (pullback e S) (pullSystem e r) := by
  intro U s h
  obtain ⟨s', -, hs'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  by_cases e1 : pull e U s' = s
  · rw [ite_eq_left e1] at hs'
    exact ⟨s', hr _ s' hs', e1⟩
  · rw [ite_eq_right e1] at hs'
    exact absurd rfl hs'

end B0010
