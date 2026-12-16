import B0003.Parity

namespace B0003

open Statements

def ind (b : Bool) : ℕ := if b then 1 else 0

theorem countP_split {α : Type} (D : List α) (p q r : α → Bool)
    (H : ∀ d, ind (p d) = ind (q d) + ind (r d)) : D.countP p = D.countP q + D.countP r := by
  induction D with
  | nil => rfl
  | cons d D ih => have := H d; simp only [List.countP_cons, ind] at *; omega

theorem isTop_iff {n : ℕ} (d : Fin n → Bool) (i : Fin n) :
    isTop d i = true ↔ d i = true ∧ ∀ j : Fin n, i < j → d j = false := by
  simp [isTop, or_iff_not_imp_left]

def lowTop {n : ℕ} (d : Fin n → Bool) (k : ℕ) : Bool :=
  decide (∃ j : Fin n, j.val < k ∧ isTop d j = true)

theorem lowTop_succ {n : ℕ} (d : Fin n → Bool) (t : Fin n) :
    lowTop d (t + 1) = (lowTop d t || isTop d t) := by
  simp [lowTop, le_iff_lt_or_eq, or_and_right, exists_or, Fin.val_inj]

theorem lowTop_facts {n : ℕ} (d : Fin n → Bool) (t : Fin n) (h : lowTop d t = true) :
    isTop d t = false ∧ d t = false := by
  simp only [lowTop, decide_eq_true_eq] at h
  obtain ⟨j, hj, ht⟩ := h
  have := ((isTop_iff d j).1 ht).2 t hj
  simp [isTop, this]

theorem greedy_invariant {n : ℕ} (D : List (Fin n → Bool)) :
    ∀ k ≤ n, (∀ j : Fin n, k ≤ j.val → greedyUpTo D k j = false) ∧
      2 * D.countP (fun d => lowTop d k && !dot (greedyUpTo D k) d) ≤
        D.countP (fun d => lowTop d k) ∧
      (∀ j : Fin n, greedyUpTo D k j = true → ∃ d ∈ D, isTop d j = true) := by
  intro k
  induction k with
  | zero => exact fun _ => ⟨fun _ _ => rfl, by simp [lowTop], fun j h => by simp [greedyUpTo] at h⟩
  | succ k ih =>
    intro hk
    obtain ⟨I1, I2, I3⟩ := ih (by omega)
    obtain ⟨t, rfl⟩ : ∃ t : Fin n, t.val = k := ⟨⟨k, by omega⟩, rfl⟩
    have hvp := I1 t le_rfl
    have pe (d : Fin n → Bool) (u : Bool) :
        ind (lowTop d (t + 1) && !(dot (greedyUpTo D t) d ^^ (u && d t))) =
          ind (lowTop d t && !dot (greedyUpTo D t) d) +
            ind (isTop d t && (dot (greedyUpTo D t) d == u)) ∧
        ind (lowTop d (t + 1)) = ind (lowTop d t) + ind (isTop d t) ∧
        ind (isTop d t) = ind (isTop d t && dot (greedyUpTo D t) d) +
          ind (isTop d t && !dot (greedyUpTo D t) d) := by
      have h1 := lowTop_facts d t
      have h2 := ((isTop_iff d t).1 · |>.1)
      rw [lowTop_succ]
      revert h1 h2
      cases lowTop d t <;> cases isTop d t <;> cases d t <;> cases dot (greedyUpTo D t) d <;>
        cases u <;> decide
    have C1 := countP_split D _ _ _ fun d => (pe d true).2.1
    have C2 := countP_split D _ _ _ fun d => (pe d true).2.2
    have hstep : greedyUpTo D (t + 1) = greedyStep D (greedyUpTo D t) t := by
      simp [greedyUpTo, t.isLt]
    rw [hstep, greedyStep]
    simp only [← List.countP_eq_length_filter]
    split_ifs with hc
    · have C3 := countP_split D _ _ _ fun d => (pe d true).1
      simp only [Bool.true_and, beq_true] at C3
      simp only [dot_update _ _ _ hvp]
      refine ⟨fun j hj => ?_, by omega, fun j hj => ?_⟩
      · rw [Function.update_of_ne (Fin.ne_of_val_ne (by omega))]; exact I1 j (by omega)
      · by_cases hj' : j = t
        · subst hj'
          obtain ⟨d, hd, h⟩ := List.countP_pos_iff.1
            (show 0 < D.countP (fun d => isTop d j && !dot (greedyUpTo D j) d) by omega)
          exact ⟨d, hd, by simp at h; exact h.1⟩
        · exact I3 j (by simpa [hj'] using hj)
    · have C3 := countP_split D _ _ _ fun d => (pe d false).1
      simp only [Bool.false_and, Bool.xor_false, beq_false] at C3
      exact ⟨fun j hj => I1 j (by omega), by omega, I3⟩

theorem greedy_half {n : ℕ} (D : List (Fin n → Bool)) (hD : ∀ d ∈ D, ∃ i, d i = true) :
    2 * (D.filter (fun d => !dot (greedyMask D) d)).length ≤ D.length := by
  have hfull : ∀ d ∈ D, lowTop d n = true := by
    intro d hd
    obtain ⟨i, hi, hm⟩ := Finset.exists_max_image (Finset.univ.filter (d · = true)) id
      (by obtain ⟨i, hi⟩ := hD d hd; exact ⟨i, by simpa using hi⟩)
    simp only [lowTop, decide_eq_true_eq]
    refine ⟨i, i.isLt, (isTop_iff d i).2 ⟨by simpa using hi, fun j hj => ?_⟩⟩
    by_contra h
    exact absurd (hm j (by simpa using h)) (not_le.2 hj)
  have h2 := (greedy_invariant D n le_rfl).2.1
  rw [List.countP_eq_length.2 hfull, List.countP_congr (q := fun d => !dot (greedyMask D) d)
    fun d hd => by simp [hfull d hd, greedyMask]] at h2
  rwa [← List.countP_eq_length_filter]

theorem greedy_supp {n : ℕ} (D : List (Fin n → Bool)) (j : Fin n)
    (h : greedyMask D j = true) : ∃ d ∈ D, d j = true := by
  obtain ⟨d, hd, ht⟩ := (greedy_invariant D n le_rfl).2.2 j h
  exact ⟨d, hd, ((isTop_iff d j).1 ht).1⟩

theorem colliding_snoc {n : ℕ} (basis cands : List (Fin n → Bool)) (g : Fin n → Bool) :
    colliding (basis ++ [g]) cands = (colliding basis cands).filter (fun d => !dot g d) := by
  simp only [colliding, List.filter_filter, List.all_append, List.all_cons, List.all_nil,
    Bool.and_true]
  exact List.filter_congr fun d _ => Bool.and_comm _ _

theorem chooseMasks_spec {n : ℕ} (cands : List (Fin n → Bool)) (cap : ℕ)
    (hnz : ∀ d ∈ pairDiffs cands, ∃ i, d i = true) :
    ∀ (budget : ℕ) (basis : List (Fin n → Bool)), (colliding basis cands).length ≤ budget →
      (colliding (chooseMasks cands cap budget basis) cands).length ≤ cap ∧
      (∃ r, (chooseMasks cands cap budget basis).length = basis.length + r ∧
        (r = 0 ∨ 2 ^ (r - 1) * (cap + 1) ≤ (colliding basis cands).length)) ∧
      (∀ b ∈ chooseMasks cands cap budget basis, b ∈ basis ∨
        ∀ j, b j = true → ∃ d ∈ pairDiffs cands, d j = true) := by
  intro budget
  induction budget with
  | zero =>
    intro basis h
    exact ⟨by simp only [chooseMasks]; omega, ⟨0, rfl, .inl rfl⟩, fun b hb => .inl hb⟩
  | succ budget ih =>
    intro basis h
    by_cases hc : cap < (colliding basis cands).length
    · have hhalf := greedy_half (colliding basis cands) fun d hd => hnz d (List.mem_filter.1 hd).1
      rw [← colliding_snoc] at hhalf
      obtain ⟨h1, ⟨r, hr, hr2⟩, h3⟩ := ih (basis ++ [greedyMask (colliding basis cands)]) (by omega)
      simp only [chooseMasks, if_pos hc]
      refine ⟨h1, ⟨r + 1, by simp [hr]; omega, .inr ?_⟩, fun b hb => ?_⟩
      · rcases r with _ | r
        · simpa using hc
        · simp only [Nat.add_sub_cancel, pow_succ] at hr2 ⊢
          rw [mul_comm (2 ^ r) 2, mul_assoc]
          omega
      · rcases h3 b hb with hb | hb
        · rw [List.mem_append, List.mem_singleton] at hb
          refine hb.imp id fun hb j hj => ?_
          obtain ⟨d, hd, hdj⟩ := greedy_supp _ j (hb ▸ hj)
          exact ⟨d, (List.mem_filter.1 hd).1, hdj⟩
        · exact .inr hb
    · simp only [chooseMasks, if_neg hc]
      exact ⟨by omega, ⟨0, rfl, .inl rfl⟩, fun b hb => .inl hb⟩

theorem pairDiffs_length {n : ℕ} (l : List (Fin n → Bool)) :
    2 * (pairDiffs l).length + l.length = l.length ^ 2 := by
  induction l with
  | nil => rfl
  | cons v vs ih =>
    simp only [pairDiffs, List.length_append, List.length_map, List.length_cons]
    nlinarith

theorem mem_pairDiffs {n : ℕ} {l : List (Fin n → Bool)} {d : Fin n → Bool}
    (hd : d ∈ pairDiffs l) :
    ∃ v w, v ∈ l ∧ w ∈ l ∧ d = (fun i => v i ^^ w i) ∧ (l.Nodup → v ≠ w) := by
  induction l with
  | nil => simp [pairDiffs] at hd
  | cons u us ih =>
    simp only [pairDiffs, List.mem_append, List.mem_map] at hd
    rcases hd with ⟨w, hw, rfl⟩ | hd
    · exact ⟨u, w, by simp, by simp [hw], rfl, fun hnd e => (List.nodup_cons.1 hnd).1 (e ▸ hw)⟩
    · obtain ⟨v, w, hv, hw, rfl, hne⟩ := ih hd
      exact ⟨v, w, by simp [hv], by simp [hw], rfl, fun hnd => hne (List.nodup_cons.1 hnd).2⟩

theorem pairDiffs_nonzero {n : ℕ} {l : List (Fin n → Bool)} (hl : l.Nodup) {d : Fin n → Bool}
    (hd : d ∈ pairDiffs l) : ∃ i, d i = true := by
  obtain ⟨v, w, -, -, rfl, hne⟩ := mem_pairDiffs hd
  by_contra hcon
  exact hne hl (funext fun i => by grind)

theorem pairDiffs_supp {n : ℕ} {l : List (Fin n → Bool)} {d : Fin n → Bool}
    (hd : d ∈ pairDiffs l) {j : Fin n} (hdj : d j = true) : ∃ v ∈ l, v j = true := by
  obtain ⟨v, w, hv, hw, rfl, -⟩ := mem_pairDiffs hd
  cases hvj : v j
  · exact ⟨w, hw, by simpa [hvj] using hdj⟩
  · exact ⟨v, hv, hvj⟩

end B0003
