module

public import B0053.Systems

@[expose] public section

namespace B0053

variable {n n' : ℕ}

def Forces (S : Family n) (x : Fin n) (b : Bool) : Prop :=
  ∀ U s, S U s → ∀ hx : x ∈ U, s ⟨x, hx⟩ = b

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

theorem sum_push_mul {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (φ : α → β)
    (f : α → ℤ) (g : β → ℤ) : ∑ b, push φ f b * g b = ∑ a, f a * g (φ a) := by
  unfold push
  simp only [Finset.sum_mul, ite_mul, zero_mul]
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

theorem pullback_partialSolutions (e : Fin n ↪ Fin n') {F : CNF n} {F' : CNF n'} {k : ℕ}
    (hF : ∀ c ∈ F, c.map (fun l => (e l.1, l.2)) ∈ F') :
    Subfamily (pullback e (partialSolutions F' k)) (partialSolutions F k) := by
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
  have h := sum_push_mul (pull e ∅) (r ((∅ : Finset (Fin n)).map e)) fun _ => 1
  simp only [mul_one] at h
  rw [h]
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

end B0053
