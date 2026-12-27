module

public import B0152.Multigraph.Walk

@[expose] public section

namespace B0152

open B0073

variable {V A : Type*} {ends : A → V × V}

def CycleBound (ends : A → V × V) (S : Set A) (g : ℕ) : Prop :=
  ∀ (n : ℕ) (c : Fin (n + 1) → A) (v : Fin (n + 1) → V), IsCycle ends c v → (∀ i, c i ∈ S) →
    g ≤ n + 1

def WalkBound (ends : A → V × V) (S : Set A) (x y : V) (r : ℕ) : Prop :=
  ∀ s : List (A × V), IsWalk ends x s y → (∀ q ∈ s, q.1 ∈ S) → r ≤ s.length

variable {S T : Set A} {g r : ℕ}

theorem CycleBound.mono (h : CycleBound ends T g) (hST : S ⊆ T) : CycleBound ends S g :=
  fun n c v hc hm => h n c v hc fun i => hST (hm i)

theorem WalkBound.mono {x y : V} (h : WalkBound ends T x y r) (hST : S ⊆ T) :
    WalkBound ends S x y r :=
  fun s hs hm => h s hs fun q hq => hST (hm q hq)

theorem WalkBound.symm {x y : V} (h : WalkBound ends S x y r) : WalkBound ends S y x r := by
  intro s hs hm
  obtain ⟨t, ht, -, he⟩ := IsWalk.exists_reverse hs
  have hlen : t.length = s.length := by
    have := congrArg List.length he
    simpa using this
  rw [← hlen]
  refine h t ht fun q hq => ?_
  have hq' : q.1 ∈ t.map Prod.fst := List.mem_map.2 ⟨q, hq, rfl⟩
  rw [he, List.mem_reverse, List.mem_map] at hq'
  obtain ⟨q', hq'', e⟩ := hq'
  rw [← e]
  exact hm q' hq''

theorem WalkBound.of_path {x y : V}
    (h : ∀ s : List (A × V), IsWalk ends x s y → (walkVertices x s).Nodup →
      (∀ q ∈ s, q.1 ∈ S) → r ≤ s.length) :
    WalkBound ends S x y r := by
  intro s hs hm
  obtain ⟨t, ht, hnd, hlen, hmem⟩ := IsWalk.exists_path hs
  exact (h t ht hnd fun q hq => hm q (hmem q hq)).trans hlen

theorem CycleBound.walkBound {η : A} {u w : V} (h : CycleBound ends S g) (hη : η ∈ S)
    (he : ends η = (u, w)) : WalkBound ends (S \ {η}) w u (g - 1) := by
  classical
  refine WalkBound.of_path fun s hs hnd hm => ?_
  obtain ⟨l, hl1, hl2⟩ : ∃ l : A → ℝ, (∀ a, a ∈ S → l a = 1) ∧
      ∀ a, a ∉ S → l a = s.length + 2 :=
    ⟨fun a => if a ∈ S then 1 else s.length + 2, fun a ha => ite_eq_left ha,
      fun a ha => ite_eq_right ha⟩
  have hpos : ∀ a, 0 ≤ l a := fun a => by
    by_cases ha : a ∈ S
    · rw [hl1 a ha]
      norm_num
    · rw [hl2 a ha]
      positivity
  have hne : ∀ p ∈ s, p.1 ≠ η := fun p hp => (hm p hp).2
  obtain ⟨n, c, v, hc, -, hsum⟩ := exists_cycle_of_walk l he hs hnd hne
  have hws : walkLength l s = s.length := by
    unfold walkLength
    rw [List.map_congr_left (g := fun _ => (1 : ℝ)) fun p hp => hl1 p.1 (hm p hp).1]
    simp
  rw [hws, hl1 η hη] at hsum
  have hall : ∀ i, c i ∈ S := by
    intro i
    by_contra hi
    have h1 : l (c i) ≤ ∑ k, l (c k) :=
      Finset.single_le_sum (fun k _ => hpos (c k)) (Finset.mem_univ i)
    rw [hl2 _ hi, hsum] at h1
    linarith
  have hcount : ∑ k, l (c k) = n + 1 := by
    rw [Finset.sum_congr rfl fun k _ => hl1 (c k) (hall k)]
    simp
  rw [hcount] at hsum
  have := h n c v hc hall
  have hn : (n : ℝ) = s.length := by linarith
  have hn' : n = s.length := by exact_mod_cast hn
  omega

theorem CycleBound.insert_of_walkBound {α : A} {x y : V} (h : CycleBound ends S g)
    (hα : ends α = (x, y))
    (hw : WalkBound ends S y x (g - 1)) : CycleBound ends (insert α S) g := by
  intro n c v hc hm
  by_cases hex : ∃ i, c i = α
  · obtain ⟨i, hi⟩ := hex
    obtain ⟨s, hs, -, hlen, hmem⟩ := exists_walk_of_isCycle hc i
    have hS : ∀ q ∈ s, q.1 ∈ S := by
      intro q hq
      obtain ⟨j, hj, hqj⟩ := hmem q hq
      rcases Set.mem_insert_iff.1 (hm j) with h' | h'
      · exact absurd (hc.1 (h'.trans hi.symm)) hj
      · rw [hqj]
        exact h'
    have hj := hc.2.2 i
    rw [hi, hα] at hj
    rcases hj with hj | hj <;> simp only [Prod.mk.injEq] at hj <;> obtain ⟨rfl, rfl⟩ := hj
    · have := hw s hs hS
      omega
    · have := hw.symm s hs hS
      omega
  · push Not at hex
    exact h n c v hc fun i => (Set.mem_insert_iff.1 (hm i)).resolve_left (hex i)

theorem CycleBound.reroute {η α β : A} {a b u w : V} (h : CycleBound ends S g)
    (hη : η ∈ S) (hηe : ends η = (u, w) ∨ ends η = (w, u)) (hαe : ends α = (a, u))
    (hβe : ends β = (b, w)) (hab : a ≠ b) (hwa : w ≠ a)
    (h₁ : WalkBound ends S a u (g - 1)) (h₂ : WalkBound ends S b w (g - 1))
    (h₃ : WalkBound ends S b u (g - 2)) :
    CycleBound ends (insert β (insert α (S \ {η}))) g := by
  have hS0 : CycleBound ends (S \ {η}) g := h.mono Set.sdiff_subset
  have hwu : WalkBound ends (S \ {η}) w u (g - 1) := by
    rcases hηe with he | he
    · exact h.walkBound hη he
    · exact (h.walkBound hη he).symm
  have hS1 : CycleBound ends (insert α (S \ {η})) g :=
    hS0.insert_of_walkBound hαe (h₁.mono Set.sdiff_subset).symm
  refine hS1.insert_of_walkBound hβe (WalkBound.of_path fun s hs hnd hm => ?_)
  by_cases hex : ∃ q ∈ s, q.1 = α
  · obtain ⟨q, hq, hqα⟩ := hex
    obtain ⟨s₁, s₂, rfl⟩ := List.append_of_mem hq
    obtain ⟨hn₁, hn₂⟩ := IsWalk.not_mem_of_nodup hs hnd
    obtain ⟨z, hz₁, hz₂⟩ := IsWalk.of_append hs
    have hm₁ : ∀ r ∈ s₁, r.1 ∈ S \ {η} := fun r hr =>
      (Set.mem_insert_iff.1 (hm r (List.mem_append_left _ hr))).resolve_left
        fun he => hn₁ r hr (he.trans hqα.symm)
    have hm₂ : ∀ r ∈ s₂, r.1 ∈ S \ {η} := fun r hr =>
      (Set.mem_insert_iff.1
        (hm r (List.mem_append_right _ (List.mem_cons_of_mem _ hr)))).resolve_left
        fun he => hn₂ r hr (he.trans hqα.symm)
    obtain ⟨a', z'⟩ := q
    simp only at hqα
    subst hqα
    simp only [List.length_append, List.length_cons]
    cases hz₂ with
    | cons ha' hs₂ =>
      rcases ha' with ha' | ha' <;> rw [hαe] at ha' <;> simp only [Prod.mk.injEq] at ha' <;>
        obtain ⟨rfl, rfl⟩ := ha'
      · have e1 := IsWalk.length_pos hz₁ hwa
        have e2 := (h₃.mono Set.sdiff_subset).symm s₂ hs₂ hm₂
        omega
      · have e1 := hwu s₁ hz₁ hm₁
        have e2 := IsWalk.length_pos hs₂ hab
        omega
  · push Not at hex
    have hm' : ∀ q ∈ s, q.1 ∈ S := fun q hq =>
      ((Set.mem_insert_iff.1 (hm q hq)).resolve_left (hex q hq)).1
    exact h₂.symm s hs hm'

end B0152
