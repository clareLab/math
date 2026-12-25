module

public import B0113.Basic

@[expose] public section

namespace B0113

open Finset

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

def mixWord (A : Finset Ω) (x y : Word Ω) : Word Ω := fun i => if i ∈ A then y i else x i

omit [Fintype Ω] in
theorem adversary_aux (d0 d1 : Word Ω) (r : ℕ) (t : DTree Ω) :
    ∀ A0 A1 : Finset Ω, Disjoint A0 A1 → A0.card ≤ r → A1.card ≤ r →
      ∃ B0 B1 : Finset Ω, A0 ⊆ B0 ∧ A1 ⊆ B1 ∧ Disjoint B0 B1 ∧ B0.card ≤ r ∧ B1.card ≤ r ∧
        (t.eval (mixWord B1 d0 d1) = t.eval (mixWord B0 d1 d0) ∨
          2 * r + 1 ≤ t.cost (mixWord B1 d0 d1) + A0.card + A1.card) := by
  induction t with
  | leaf b =>
    intro A0 A1 hd h0 h1
    exact ⟨A0, A1, subset_rfl, subset_rfl, hd, h0, h1, Or.inl rfl⟩
  | query i k ih =>
    intro A0 A1 hd h0 h1
    have key : ∀ (C0 C1 : Finset Ω) (v : Bool), Disjoint C0 C1 → C0.card ≤ r → C1.card ≤ r →
        A0 ⊆ C0 → A1 ⊆ C1 → C0.card + C1.card ≤ A0.card + A1.card + 1 →
        (∀ B0 B1 : Finset Ω, C0 ⊆ B0 → C1 ⊆ B1 → Disjoint B0 B1 →
          mixWord B1 d0 d1 i = v ∧ mixWord B0 d1 d0 i = v) →
        ∃ B0 B1 : Finset Ω, A0 ⊆ B0 ∧ A1 ⊆ B1 ∧ Disjoint B0 B1 ∧ B0.card ≤ r ∧
          B1.card ≤ r ∧ ((DTree.query i k).eval (mixWord B1 d0 d1) =
            (DTree.query i k).eval (mixWord B0 d1 d0) ∨
            2 * r + 1 ≤ (DTree.query i k).cost (mixWord B1 d0 d1) + A0.card + A1.card) := by
      intro C0 C1 v hd' hc0 hc1 hs0 hs1 hcard hv
      obtain ⟨B0, B1, hb0, hb1, hdb, hB0, hB1, hor⟩ := ih v C0 C1 hd' hc0 hc1
      obtain ⟨e0, e1⟩ := hv B0 B1 hb0 hb1 hdb
      refine ⟨B0, B1, hs0.trans hb0, hs1.trans hb1, hdb, hB0, hB1, ?_⟩
      simp only [DTree.eval, DTree.cost, e0, e1]
      rcases hor with h | h
      · exact Or.inl h
      · right
        omega
    by_cases hsame : i ∈ A0 ∨ i ∈ A1 ∨ d0 i = d1 i
    · refine key A0 A1 (if i ∈ A1 then d1 i else d0 i) hd h0 h1 subset_rfl subset_rfl
        (by omega) ?_
      intro B0 B1 hb0 hb1 hdb
      rcases hsame with hi | hi | hi
      · have hiB1 : i ∉ B1 := fun h' => disjoint_left.mp hdb (hb0 hi) h'
        have hiA1 : i ∉ A1 := fun h' => disjoint_left.mp hd hi h'
        simp [mixWord, hiB1, hiA1, hb0 hi]
      · have hiB0 : i ∉ B0 := fun h' => disjoint_left.mp hdb h' (hb1 hi)
        simp [mixWord, hiB0, hi, hb1 hi]
      · constructor
        · by_cases a : i ∈ B1 <;> by_cases b : i ∈ A1 <;> simp [mixWord, a, b, hi]
        · by_cases a : i ∈ B0 <;> by_cases b : i ∈ A1 <;> simp [mixWord, a, b, hi]
    · push Not at hsame
      obtain ⟨hi0, hi1, hne⟩ := hsame
      by_cases hc0 : A0.card < r
      · refine key (insert i A0) A1 (d0 i) ?_ ?_ h1 (subset_insert _ _) subset_rfl ?_ ?_
        · rw [disjoint_insert_left]
          exact ⟨hi1, hd⟩
        · rw [card_insert_of_notMem hi0]
          omega
        · rw [card_insert_of_notMem hi0]
          omega
        · intro B0 B1 hb0 hb1 hdb
          have hiB0 : i ∈ B0 := hb0 (mem_insert_self _ _)
          have hiB1 : i ∉ B1 := fun h' => disjoint_left.mp hdb hiB0 h'
          simp [mixWord, hiB0, hiB1]
      · by_cases hc1 : A1.card < r
        · refine key A0 (insert i A1) (d1 i) ?_ h0 ?_ subset_rfl (subset_insert _ _) ?_ ?_
          · rw [disjoint_insert_right]
            exact ⟨hi0, hd⟩
          · rw [card_insert_of_notMem hi1]
            omega
          · rw [card_insert_of_notMem hi1]
            omega
          · intro B0 B1 hb0 hb1 hdb
            have hiB1 : i ∈ B1 := hb1 (mem_insert_self _ _)
            have hiB0 : i ∉ B0 := fun h' => disjoint_left.mp hdb h' hiB1
            simp [mixWord, hiB0, hiB1]
        · refine ⟨A0, A1, subset_rfl, subset_rfl, hd, h0, h1, Or.inr ?_⟩
          simp only [DTree.cost]
          omega

theorem adversary {P : Finset Ω} {p c0 c1 : Word Ω} {r : ℕ} {f : Word Ω → Bool}
    (h0 : ∀ x, (∀ i ∈ P, x i = p i) → distOff P x c0 ≤ r → f x = false)
    (h1 : ∀ x, (∀ i ∈ P, x i = p i) → distOff P x c1 ≤ r → f x = true)
    (t : DTree Ω) (ht : ∀ x, (∀ i ∈ P, x i = p i) → t.eval x = f x) :
    ∃ x, (∀ i ∈ P, x i = p i) ∧ 2 * r + 1 ≤ t.cost x := by
  let d0 : Word Ω := fun i => if i ∈ P then p i else c0 i
  let d1 : Word Ω := fun i => if i ∈ P then p i else c1 i
  obtain ⟨B0, B1, -, -, hdb, hB0, hB1, hor⟩ :=
    adversary_aux d0 d1 r t ∅ ∅ (disjoint_empty_left _) (by simp) (by simp)
  have hp0 : ∀ i ∈ P, mixWord B1 d0 d1 i = p i := by
    intro i hi
    by_cases h : i ∈ B1 <;> simp [mixWord, d0, d1, h, hi]
  have hp1 : ∀ i ∈ P, mixWord B0 d1 d0 i = p i := by
    intro i hi
    by_cases h : i ∈ B0 <;> simp [mixWord, d0, d1, h, hi]
  refine ⟨mixWord B1 d0 d1, hp0, ?_⟩
  rcases hor with h | h
  · exfalso
    have f0 : f (mixWord B1 d0 d1) = false := h0 _ hp0 (le_trans (distOff_le_card (T := B1)
      fun i hi hne => by
        by_contra hb
        exact hne (by simp [mixWord, d0, hb, hi])) hB1)
    have f1 : f (mixWord B0 d1 d0) = true := h1 _ hp1 (le_trans (distOff_le_card (T := B0)
      fun i hi hne => by
        by_contra hb
        exact hne (by simp [mixWord, d1, hb, hi])) hB0)
    rw [ht _ hp0, ht _ hp1, f0, f1] at h
    exact Bool.false_ne_true h
  · simpa using h

theorem exists_restriction_cost {f : Word Ω → Bool} {h r : ℕ} (hrob : Robust f h r) {X Y : Finset Ω}
    (hX : X.card ≤ h) (hY : Y.card ≤ h) :
    ∃ p : Word Ω, ∀ t : DTree Ω, (∀ x, (∀ i ∈ X ∪ Y, x i = p i) → t.eval x = f x) →
      ∃ x, (∀ i ∈ X ∪ Y, x i = p i) ∧ 2 * r + 1 ≤ t.cost x := by
  obtain ⟨z0, hz0⟩ := hrob X hX false
  obtain ⟨z1, hz1⟩ := hrob Y hY true
  refine ⟨fun i => if i ∈ X then z1 i else z0 i, fun t ht => adversary (c0 := z0) (c1 := z1)
    (fun x hx hd => hz0 x (le_trans (distOff_le_distOff fun i hi hne => ⟨?_, hne⟩) hd))
    (fun x hx hd => hz1 x (le_trans (distOff_le_distOff fun i hi hne => ⟨?_, hne⟩) hd)) t ht⟩
  · intro hU
    have := hx i hU
    simp [hi] at this
    exact hne this
  · intro hU
    have := hx i hU
    have hiX : i ∈ X := by
      rcases mem_union.mp hU with h' | h'
      · exact h'
      · exact absurd h' hi
    simp [hiX] at this
    exact hne this

theorem robust_restriction_cost {f : Word Ω → Bool} {h r : ℕ} (hrob : Robust f h r) {S : Finset Ω}
    (hS : S.card ≤ h) (p : Word Ω) (t : DTree Ω)
    (ht : ∀ x, (∀ i ∈ S, x i = p i) → t.eval x = f x) :
    ∃ x, (∀ i ∈ S, x i = p i) ∧ 2 * r + 1 ≤ t.cost x := by
  obtain ⟨z0, hz0⟩ := hrob S hS false
  obtain ⟨z1, hz1⟩ := hrob S hS true
  exact adversary (c0 := z0) (c1 := z1) (fun x _ hd => hz0 x hd) (fun x _ hd => hz1 x hd) t ht

theorem adaptive_aux {f : Word Ω → Bool} {h r : ℕ} (hrob : Robust f h r) (t : DTree Ω) :
    ∀ S : Finset Ω, S.card ≤ h → (∀ x, (∀ i ∈ S, x i = false) → t.eval x = f x) →
      ∃ x, (∀ i ∈ S, x i = false) ∧ h - S.card + 2 * r + 1 ≤ t.cost x := by
  induction t with
  | leaf b =>
    intro S hS ht
    obtain ⟨x, -, hx⟩ := robust_restriction_cost hrob hS (fun _ => false) (.leaf b) ht
    simp [DTree.cost] at hx
  | query i k ih =>
    intro S hS ht
    by_cases hSh : S.card = h
    · obtain ⟨x, hx, hc⟩ := robust_restriction_cost hrob hS (fun _ => false) _ ht
      exact ⟨x, hx, by omega⟩
    by_cases hi : i ∈ S
    · obtain ⟨x, hx, hc⟩ := ih false S hS (fun x hx => by
        rw [← ht x hx]
        simp [DTree.eval, hx i hi])
      refine ⟨x, hx, ?_⟩
      simp only [DTree.cost, hx i hi]
      omega
    · obtain ⟨x, hx, hc⟩ := ih false (insert i S) (by rw [card_insert_of_notMem hi]; omega)
        (fun x hx => by
          rw [← ht x (fun j hj => hx j (mem_insert_of_mem hj))]
          simp [DTree.eval, hx i (mem_insert_self _ _)])
      refine ⟨x, fun j hj => hx j (mem_insert_of_mem hj), ?_⟩
      simp only [DTree.cost, hx i (mem_insert_self _ _)]
      rw [card_insert_of_notMem hi] at hc
      omega

theorem adaptive_lower {h r q : ℕ} {t : DTree Ω} (hcost : ∀ x, t.cost x ≤ q)
    (hrob : Robust t.eval h r) : h + 2 * r + 1 ≤ q := by
  obtain ⟨x, -, hx⟩ := adaptive_aux hrob t ∅ (by simp) (fun _ _ => rfl)
  have := hcost x
  simp at hx
  omega

end B0113
