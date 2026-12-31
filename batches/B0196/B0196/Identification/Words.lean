module

public import B0196.Identification.Paths

@[expose] public section

namespace B0196

open B0190.Statements B0190.Statements.Diagram Statements

noncomputable section

namespace Identification

variable {α : Type*}

theorem eq_nil_of_append_cons {p s t : List α} {c : α} (h : p ++ c :: s = c :: t)
    (hc : c ∉ t) : p = [] ∧ s = t := by
  cases p with
  | nil => simpa using h
  | cons d p =>
    simp only [List.cons_append, List.cons.injEq] at h
    exact absurd (h.2 ▸ List.mem_append_right p List.mem_cons_self) hc

theorem eq_of_append_cons_singleton {p s t : List α} {c : α} (h : p ++ c :: s = t ++ [c])
    (hc : c ∉ t) : p = t ∧ s = [] := by
  induction t generalizing p with
  | nil =>
    cases p with
    | nil => simpa using h
    | cons d p => simp at h
  | cons d t ih =>
    cases p with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (h.1 ▸ List.mem_cons_self) hc
    | cons e p =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨rfl, rfl⟩ := ih h (fun hm => hc (List.mem_cons_of_mem _ hm))
      exact ⟨rfl, rfl⟩

theorem eq_of_append_eq_concat {a b c : List α} {y : α} (h : a ++ b = c ++ [y]) (hb : b ≠ [])
    (hy : y ∉ b) : False := by
  obtain ⟨b', e, rfl⟩ := List.eq_nil_or_concat b |>.resolve_left hb
  have h' : (a ++ b') ++ [e] = c ++ [y] := by simpa [List.concat_eq_append] using h
  obtain ⟨-, he⟩ := List.append_inj' h' rfl
  have hey : e = y := by simpa using he
  subst hey
  exact hy (by simp [List.concat_eq_append])

theorem eq_of_side {p s ℓ t : List α} {x z : α} (h : p ++ ℓ ++ s = x :: (t ++ [z]))
    (hℓ : ℓ ≠ []) (hx : x ∉ ℓ) (hz : z ∉ ℓ) :
    ∃ p' s', p = x :: p' ∧ s = s' ++ [z] ∧ p' ++ ℓ ++ s' = t := by
  cases p with
  | nil =>
    obtain ⟨a, ℓ', rfl⟩ := List.exists_cons_of_ne_nil hℓ
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self) hx
  | cons c p' =>
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    rcases List.eq_nil_or_concat s with rfl | ⟨s', d, rfl⟩
    · rw [List.append_nil] at h
      exact (eq_of_append_eq_concat h hℓ hz).elim
    · have h' : (p' ++ ℓ ++ s') ++ [d] = t ++ [z] := by
        simpa [List.concat_eq_append] using h
      obtain ⟨k1, k2⟩ := List.append_inj' h' rfl
      have hdz : d = z := by simpa using k2
      subst hdz
      exact ⟨p', s', rfl, by simp [List.concat_eq_append], k1⟩

variable (Q : Presentation α) (x z : α) (v : List α)

structure Rigid : Prop where
  nonempty_sides : ∀ r, Q.lhs r ≠ [] ∧ Q.rhs r ≠ []
  ne_nil : v ≠ []
  x_ne_z : x ≠ z
  x_not_mem : x ∉ v
  z_not_mem : z ∉ v
  x_not_mem_side : ∀ r, x ∉ Q.lhs r ∧ x ∉ Q.rhs r
  z_not_mem_side : ∀ r, z ∉ Q.lhs r ∧ z ∉ Q.rhs r
  split : ∀ (B : List (Block Q v)) (r : Q.Name × Bool) (s s' : List α),
    blockWord Q v B = s ++ Q.input r ++ s' →
      ∃ L C M s₀ s₀', B = L ++ C :: M ∧ C.1 = s₀ ++ Q.input r ++ s₀' ∧
        s = blockWord Q v L ++ s₀ ∧ s' = s₀' ++ blockWord Q v M
  prefix_eq : ∀ (B : List (Block Q v)) (s : List α), blockWord Q v B = v ++ s →
    ∃ C M, B = C :: M ∧ C.1 = v
  suffix_eq : ∀ (B : List (Block Q v)) (s : List α), blockWord Q v B = s ++ v →
    ∃ L C, B = L ++ [C] ∧ C.1 = v

variable {Q x z v}

theorem not_mem_input {y : α} (hs : ∀ r, y ∉ Q.lhs r ∧ y ∉ Q.rhs r) (r : Q.Name × Bool) :
    y ∉ Q.input r ∧ y ∉ Q.output r := by
  obtain ⟨r, _ | _⟩ := r
  · exact ⟨(hs r).2, (hs r).1⟩
  · exact ⟨(hs r).1, (hs r).2⟩

theorem not_mem_of_reachable {y : α} {C : List α} (h : ReachableWord Q .planar v C)
    (hv : y ∉ v) (hs : ∀ r, y ∉ Q.lhs r ∧ y ∉ Q.rhs r) : y ∉ C := by
  induction h with
  | refl => exact hv
  | step p s r _ ih =>
    simp only [List.mem_append, not_or] at ih ⊢
    exact ⟨⟨ih.1.1, (not_mem_input hs r).2⟩, ih.2⟩
  | rearrange _ hc ih =>
    rw [show _ = _ from hc]
    exact ih

theorem not_mem_blockWord {y : α} (hv : y ∉ v) (hs : ∀ r, y ∉ Q.lhs r ∧ y ∉ Q.rhs r)
    (B : List (Block Q v)) : y ∉ blockWord Q v B := by
  induction B with
  | nil => simp [blockWord]
  | cons C B ih =>
    change y ∉ C.1 ++ blockWord Q v B
    simp only [List.mem_append, not_or]
    exact ⟨not_mem_of_reachable C.2 hv hs, ih⟩

theorem ne_nil_of_reachable {C : List α} (h : ReachableWord Q .planar v C) (hv : v ≠ [])
    (hQ : ∀ r, Q.lhs r ≠ [] ∧ Q.rhs r ≠ []) : C ≠ [] := by
  induction h with
  | refl => exact hv
  | step p s r _ _ =>
    have : Q.output r ≠ [] := by
      obtain ⟨r, _ | _⟩ := r
      · exact (hQ r).1
      · exact (hQ r).2
    simp [this]
  | rearrange _ hc ih =>
    rw [show _ = _ from hc]
    exact ih

theorem eq_nil_of_blockWord_eq_nil (hR : Rigid Q x z v) {B : List (Block Q v)}
    (h : blockWord Q v B = []) : B = [] := by
  cases B with
  | nil => rfl
  | cons C B =>
    change C.1 ++ blockWord Q v B = [] at h
    exact absurd (List.append_eq_nil_iff.mp h).1
      (ne_nil_of_reachable C.2 hR.ne_nil hR.nonempty_sides)

theorem step_cases (hR : Rigid Q x z v) {B : List (Block Q v)} {p s : List α}
    {r : (wreathPresentation Q x z v).Name × Bool}
    (h : p ++ (wreathPresentation Q x z v).input r ++ s = word Q x z v B) :
    (∃ (q : Q.Name × Bool) (L : List (Block Q v)) (C : Block Q v) (M : List (Block Q v))
        (s₀ s₀' : List α), r = innerRule q ∧ B = L ++ C :: M ∧
        C.1 = s₀ ++ Q.input q ++ s₀' ∧ p = x :: (blockWord Q v L ++ s₀) ∧
        s = s₀' ++ (blockWord Q v M ++ [z])) ∨
    (r = (.left, true) ∧ p = [] ∧ s = blockWord Q v B ++ [z]) ∨
    (∃ M, r = (.left, false) ∧ B = baseBlock Q v :: M ∧ p = [] ∧
        s = blockWord Q v M ++ [z]) ∨
    (r = (.right, true) ∧ p = x :: blockWord Q v B ∧ s = []) ∨
    (∃ L, r = (.right, false) ∧ B = L ++ [baseBlock Q v] ∧ p = x :: blockWord Q v L ∧
        s = []) := by
  have hxB := not_mem_blockWord hR.x_not_mem hR.x_not_mem_side B
  have hzB := not_mem_blockWord hR.z_not_mem hR.z_not_mem_side B
  obtain ⟨r, d⟩ := r
  cases r with
  | inner q =>
    left
    have hne : Q.input (q, d) ≠ [] := by
      cases d
      · exact (hR.nonempty_sides q).2
      · exact (hR.nonempty_sides q).1
    obtain ⟨p', s', rfl, rfl, h'⟩ := eq_of_side (ℓ := Q.input (q, d)) h hne
      (not_mem_input hR.x_not_mem_side (q, d)).1 (not_mem_input hR.z_not_mem_side (q, d)).1
    obtain ⟨L, C, M, s₀, s₀', rfl, hC, rfl, rfl⟩ := hR.split B (q, d) p' s' h'.symm
    exact ⟨(q, d), L, C, M, s₀, s₀', rfl, rfl, hC, rfl, by simp⟩
  | left =>
    cases d with
    | true =>
      right; left
      have h' : p ++ x :: s = x :: (blockWord Q v B ++ [z]) := by
        simpa [Presentation.input, wreathPresentation, word] using h
      obtain ⟨rfl, rfl⟩ := eq_nil_of_append_cons h'
        (by simp [hxB, hR.x_ne_z])
      exact ⟨rfl, rfl, rfl⟩
    | false =>
      right; right; left
      have h' : p ++ x :: (v ++ s) = x :: (blockWord Q v B ++ [z]) := by
        simpa [Presentation.input, wreathPresentation, word] using h
      obtain ⟨rfl, hs⟩ := eq_nil_of_append_cons h' (by simp [hxB, hR.x_ne_z])
      rcases List.eq_nil_or_concat s with rfl | ⟨s', e, rfl⟩
      · rw [List.append_nil] at hs
        exact (hR.z_not_mem (by rw [hs]; simp)).elim
      · have h'' : (v ++ s') ++ [e] = blockWord Q v B ++ [z] := by
          simpa [List.concat_eq_append] using hs
        obtain ⟨hv, he⟩ := List.append_inj' h'' rfl
        have hez : e = z := by simpa using he
        subst hez
        obtain ⟨C, M, rfl, hC⟩ := hR.prefix_eq B s' hv.symm
        have hCb : C = baseBlock Q v := Subtype.ext hC
        subst hCb
        refine ⟨M, rfl, rfl, rfl, ?_⟩
        have : v ++ s' = v ++ blockWord Q v M := hv
        rw [List.append_cancel_left this, List.concat_eq_append]
  | right =>
    cases d with
    | true =>
      right; right; right; left
      have h' : p ++ z :: s = (x :: blockWord Q v B) ++ [z] := by
        simpa [Presentation.input, wreathPresentation, word] using h
      obtain ⟨rfl, rfl⟩ := eq_of_append_cons_singleton h'
        (by simp [hzB, Ne.symm hR.x_ne_z])
      exact ⟨rfl, rfl, rfl⟩
    | false =>
      right; right; right; right
      have h' : (p ++ v) ++ z :: s = (x :: blockWord Q v B) ++ [z] := by
        simpa [Presentation.input, wreathPresentation, word] using h
      obtain ⟨hp, rfl⟩ := eq_of_append_cons_singleton h' (by simp [hzB, Ne.symm hR.x_ne_z])
      cases p with
      | nil =>
        simp only [List.nil_append] at hp
        exact absurd (hp ▸ List.mem_cons_self) hR.x_not_mem
      | cons c p' =>
        simp only [List.cons_append, List.cons.injEq] at hp
        obtain ⟨rfl, hp⟩ := hp
        obtain ⟨L, C, rfl, hC⟩ := hR.suffix_eq B p' hp.symm
        have hCb : C = baseBlock Q v := Subtype.ext hC
        subst hCb
        refine ⟨L, rfl, rfl, ?_, rfl⟩
        have : p' ++ v = blockWord Q v L ++ v := by
          simp [hp, blockWord, baseBlock]
        rw [List.append_cancel_right this]

theorem reachable_word (hR : Rigid Q x z v) {w : List α}
    (h : ReachableWord (wreathPresentation Q x z v) .planar [x, z] w) :
    ∃ B, w = word Q x z v B := by
  induction h with
  | refl => exact ⟨[], rfl⟩
  | step p s r _ ih =>
    obtain ⟨B, hB⟩ := ih
    rcases step_cases hR hB with ⟨q, L, C, M, s₀, s₀', rfl, rfl, hC, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨M, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨L, rfl, rfl, rfl, rfl⟩
    · refine ⟨L ++ ⟨s₀ ++ Q.output q ++ s₀', .step s₀ s₀' q (hC ▸ C.2)⟩ :: M, ?_⟩
      obtain ⟨q, d⟩ := q
      cases d <;> simp [word, blockWord, innerRule, Presentation.output, wreathPresentation]
    · exact ⟨baseBlock Q v :: B, by simp [word, blockWord, baseBlock, Presentation.output,
        wreathPresentation]⟩
    · exact ⟨M, by simp [word, Presentation.output, wreathPresentation]⟩
    · exact ⟨B ++ [baseBlock Q v], by simp [word, blockWord, baseBlock,
        Presentation.output, wreathPresentation]⟩
    · exact ⟨L, by simp [word, Presentation.output, wreathPresentation]⟩
  | rearrange _ hc ih =>
    rw [show _ = _ from hc]
    exact ih

end Identification

end

end B0196
