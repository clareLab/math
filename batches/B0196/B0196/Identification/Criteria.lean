module

public import B0196.Identification.Words

@[expose] public section

namespace B0196

open B0190.Statements B0190.Statements.Diagram Statements

noncomputable section

namespace Identification

variable {α : Type*}

theorem eq_of_append_cons_eq {c d s t : List α} {q : α} (hc : q ∉ c) (hd : q ∉ d)
    (h : c ++ q :: s = d ++ q :: t) : c = d ∧ s = t := by
  induction c generalizing d with
  | nil =>
    cases d with
    | nil => simpa using h
    | cons b d =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (h.1 ▸ List.mem_cons_self) hd
  | cons a c ih =>
    cases d with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (h.1 ▸ List.mem_cons_self) hc
    | cons b d =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨rfl, rfl⟩ := ih (fun hm => hc (List.mem_cons_of_mem _ hm))
        (fun hm => hd (List.mem_cons_of_mem _ hm)) h
      exact ⟨rfl, rfl⟩

theorem eq_of_append_cons_eq_last {c d s t : List α} {p : α} (hs : p ∉ s) (ht : p ∉ t)
    (h : c ++ p :: s = d ++ p :: t) : c = d ∧ s = t := by
  have h' : s.reverse ++ p :: c.reverse = t.reverse ++ p :: d.reverse := by
    have := congrArg List.reverse h
    simpa using this
  obtain ⟨h1, h2⟩ := eq_of_append_cons_eq (by simpa using hs) (by simpa using ht) h'
  exact ⟨List.reverse_injective h2, List.reverse_injective h1⟩

variable {Q : Presentation α} {v : List α}

theorem split_of_blocks {q : α} (hblock : ∀ C : Block Q v, ∃ c, C.1 = c ++ [q] ∧ q ∉ c)
    {ℓ : List α} (hℓ : ℓ ≠ []) (hq : q ∉ ℓ ∨ ∃ ℓ', ℓ = ℓ' ++ [q] ∧ q ∉ ℓ') :
    ∀ (B : List (Block Q v)) (s s' : List α), blockWord Q v B = s ++ ℓ ++ s' →
      ∃ L C M s₀ s₀', B = L ++ C :: M ∧ C.1 = s₀ ++ ℓ ++ s₀' ∧
        s = blockWord Q v L ++ s₀ ∧ s' = s₀' ++ blockWord Q v M := by
  intro B
  induction B with
  | nil =>
    intro s s' h
    have : ℓ = [] := by
      have := congrArg List.length h
      simp [blockWord] at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    exact absurd this hℓ
  | cons C M ih =>
    intro s s' h
    change C.1 ++ blockWord Q v M = s ++ ℓ ++ s' at h
    rw [List.append_assoc] at h
    rcases List.append_eq_append_iff.mp h with ⟨a', hs, hM⟩ | ⟨c', hC, hrest⟩
    · obtain ⟨L, C', M', s₀, s₀', rfl, hC', hs₀, hs₀'⟩ := ih a' s'
        (by rw [hM, List.append_assoc])
      refine ⟨C :: L, C', M', s₀, s₀', rfl, hC', ?_, hs₀'⟩
      rw [hs, hs₀]
      simp [blockWord]
    · by_cases hc' : c' = []
      · subst hc'
        rw [List.append_nil] at hC
        obtain ⟨L, C', M', s₀, s₀', rfl, hC', hs₀, hs₀'⟩ := ih [] s'
          (by rw [List.nil_append, hrest, List.nil_append])
        refine ⟨C :: L, C', M', s₀, s₀', rfl, hC', ?_, hs₀'⟩
        have e : blockWord Q v (C :: L) ++ s₀ = C.1 ++ (blockWord Q v L ++ s₀) := by
          simp [blockWord]
        rw [e, ← hs₀, List.append_nil, hC]
      · obtain ⟨c₀, hc₀, hqc₀⟩ := hblock C
        obtain ⟨c₁, t, rfl⟩ := List.eq_nil_or_concat c' |>.resolve_left hc'
        have htq : t = q := by
          have h2 : (s ++ c₁) ++ [t] = c₀ ++ [q] := by
            rw [← hc₀, hC]
            simp [List.concat_eq_append]
          have := (List.append_inj' h2 rfl).2
          simpa using this
        rw [htq] at hC hrest
        rcases List.append_eq_append_iff.mp hrest with ⟨a'', hc'', hs'⟩ | ⟨c'', hℓ', hbM⟩
        · exact ⟨[], C, M, s, a'', rfl, by rw [hC, hc'']; simp, by simp [blockWord], hs'⟩
        · by_cases hc''0 : c'' = []
          · subst hc''0
            refine ⟨[], C, M, s, [], rfl, ?_, by simp [blockWord], ?_⟩
            · rw [hC, hℓ']
              simp
            · rw [List.nil_append] at hbM
              rw [hbM, List.nil_append]
          · exfalso
            have hqℓ : q ∈ ℓ := by
              rw [hℓ']
              simp [List.concat_eq_append]
            rcases hq with hq | ⟨ℓ', rfl, hqℓ'⟩
            · exact hq hqℓ
            · obtain ⟨d, r, rfl⟩ := List.eq_nil_or_concat c'' |>.resolve_left hc''0
              have h3 : ((c₁ ++ [q]) ++ d) ++ [r] = ℓ' ++ [q] := by
                rw [hℓ']
                simp [List.concat_eq_append]
              have := (List.append_inj' h3 rfl).1
              exact hqℓ' (by rw [← this]; simp)

theorem prefix_of_blocks {p q : α}
    (hblock : ∀ C : Block Q v, ∃ c, C.1 = p :: c ++ [q] ∧ p ∉ c ∧ q ∉ c) :
    ∀ (B : List (Block Q v)) (s : List α), blockWord Q v B = v ++ s →
      ∃ C M, B = C :: M ∧ C.1 = v := by
  obtain ⟨cv, hv, -, hqv⟩ := hblock (baseBlock Q v)
  change v = _ at hv
  intro B s h
  cases B with
  | nil =>
    have := congrArg List.length h
    rw [hv] at this
    simp [blockWord] at this
  | cons C M =>
    refine ⟨C, M, rfl, ?_⟩
    obtain ⟨c, hc, -, hqc⟩ := hblock C
    change C.1 ++ blockWord Q v M = v ++ s at h
    have h' : c ++ q :: blockWord Q v M = cv ++ q :: s := by
      have k : (p :: c ++ [q]) ++ blockWord Q v M = (p :: cv ++ [q]) ++ s := by
        rw [← hc, ← hv]
        exact h
      simpa using k
    obtain ⟨rfl, -⟩ := eq_of_append_cons_eq hqc hqv h'
    exact hc.trans hv.symm

theorem suffix_of_blocks {p q : α} (hpq : p ≠ q)
    (hblock : ∀ C : Block Q v, ∃ c, C.1 = p :: c ++ [q] ∧ p ∉ c ∧ q ∉ c) :
    ∀ (B : List (Block Q v)) (s : List α), blockWord Q v B = s ++ v →
      ∃ L C, B = L ++ [C] ∧ C.1 = v := by
  obtain ⟨cv, hv, hpv, -⟩ := hblock (baseBlock Q v)
  change v = _ at hv
  intro B s h
  rcases List.eq_nil_or_concat B with rfl | ⟨L, C, rfl⟩
  · have := congrArg List.length h
    rw [hv] at this
    simp [blockWord] at this
  · refine ⟨L, C, by simp [List.concat_eq_append], ?_⟩
    obtain ⟨c, hc, hpc, -⟩ := hblock C
    have e : blockWord Q v (L.concat C) = blockWord Q v L ++ C.1 := by
      simp [List.concat_eq_append, blockWord]
    have h1 : blockWord Q v L ++ p :: (c ++ [q]) = s ++ p :: (cv ++ [q]) := by
      calc blockWord Q v L ++ p :: (c ++ [q]) = blockWord Q v L ++ C.1 := by rw [hc]; rfl
        _ = s ++ v := e.symm.trans h
        _ = s ++ p :: (cv ++ [q]) := by rw [hv]; rfl
    obtain ⟨-, h2⟩ := eq_of_append_cons_eq_last (by simp [hpc, hpq]) (by simp [hpv, hpq]) h1
    obtain rfl : c = cv := List.append_cancel_right h2
    exact hc.trans hv.symm

end Identification

end

end B0196
