import B0003.Gadget.Side

namespace B0003

open Statements

theorem getD_mem {α : Type} {l : List α} {j : ℕ} (d : α) (h : j < l.length) : l.getD j d ∈ l := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

theorem mem_getD {α : Type} {l : List α} {c : α} (d : α) (h : c ∈ l) :
    ∃ j < l.length, l.getD j d = c := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h
  exact ⟨j, hj, List.getD_eq_getElem _ _ hj⟩

theorem holds_iff {a : ℕ → Bool} {G : CNF} :
    holds a G = true ↔ ∀ c ∈ G, c.any (litVal a) = true := by simp [holds]

theorem exact3_mem {N : ℕ} {G : CNF} (h : Exact3 N G) {c : Clause} (hc : c ∈ G) :
    ∃ l₀ l₁ l₂ : Lit, c = [l₀, l₁, l₂] ∧ l₀.1 ≠ l₁.1 ∧ l₀.1 ≠ l₂.1 ∧ l₁.1 ≠ l₂.1 ∧
      l₀.1 < N ∧ l₁.1 < N ∧ l₂.1 < N := by
  obtain ⟨hlen, hnd, hlt⟩ := h c hc
  obtain ⟨l₀, l₁, l₂, rfl⟩ := List.length_eq_three.mp hlen
  exact ⟨l₀, l₁, l₂, rfl, by simp_all⟩

theorem side_sound (n : ℕ) (F : CNF) (s x : Fin n → Bool) (o t : ℕ) (μ : Bool) (a : ℕ → Bool)
    (hF : Exact3 n F) (hx : holds (ext x) F = true)
    (ha : ∀ k < side n F.length, a (o + k) = (sideVal n F s x k ^^ μ)) :
    holds a (sideC n F s o t) = true := by
  have hs := side_def (n := n) F.length
  have v (e : ℕ) (h1 : o ≤ e) (h2 : e < o + side n F.length) :
      a e = (sideVal n F s x (e - o) ^^ μ) := by
    rw [← ha _ (by omega), Nat.add_sub_cancel' h1]
  rw [holds_sideC]
  refine ⟨fun j hj => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨l₀, l₁, l₂, hc, -, -, -, h0, h1, h2⟩ := exact3_mem hF (getD_mem [] hj)
    have hsat := holds_iff.1 hx _ (getD_mem [] hj)
    rw [hc] at hsat ⊢
    rw [holds_clauseC]
    simp (disch := omega) only [litVal, v, Nat.add_assoc, Nat.add_sub_cancel_left, Nat.sub_self,
      sideVal_zero, sideVal_input, sideVal_clause, hc, orTwo]
    simp only [List.any_cons, List.any_nil, litVal] at hsat
    revert hsat
    cases ext x l₀.1 <;> cases l₀.2 <;> cases ext x l₁.1 <;> cases l₁.2 <;> cases ext x l₂.1 <;>
      cases l₂.2 <;> cases μ <;> decide
  · cases h : ext s i <;> simp (disch := omega) only [v, Nat.add_assoc, Nat.add_sub_cancel_left,
      Nat.sub_self, sideVal_zero, sideVal_input, sideVal_term, h, Bool.false_eq_true,
      ↓reduceIte] <;> simp
  · have := accIdx_lt (n := n) (m := F.length) (i := i) (by omega)
    rw [holds_stepC, accIdx_offset]
    simp (disch := omega) only [v, Nat.add_assoc, Nat.add_sub_cancel_left, Nat.sub_self,
      sideVal_zero, Bool.false_xor, sideVal_acc, sideVal_term', sideVal_hi, sideVal_lo, sideVal_sum,
      maj_or, maj_and, maj_xor]
    exact ⟨trivial, trivial, rfl⟩

theorem side_complete (n : ℕ) (F : CNF) (s : Fin n → Bool) (o t : ℕ) (a : ℕ → Bool)
    (hF : Exact3 n F) (x : Fin n → Bool) (hxa : ∀ i : Fin n, x i = (a (o + 1 + i.val) ^^ a o))
    (h : holds a (sideC n F s o t) = true) :
    holds (ext x) F = true ∧ ∀ k < side n F.length, a (o + k) = (sideVal n F s x k ^^ a o) := by
  rw [holds_sideC] at h
  obtain ⟨hcl, htm, hst⟩ := h
  have vin (i : ℕ) (hi : i < n) : a (o + (1 + i)) = (ext x i ^^ a o) := by
    rw [ext_of_lt x hi, hxa ⟨i, hi⟩]; simp [Nat.add_assoc]
  have vcl (j : ℕ) (hj : j < F.length) :
      a (o + (1 + (n + j))) = (orTwo (ext x) (F.getD j []) ^^ a o) ∧
        (F.getD j []).any (litVal (ext x)) = true := by
    obtain ⟨l₀, l₁, l₂, hc, -, -, -, h0, h1, h2⟩ := exact3_mem hF (getD_mem [] hj)
    have := hcl j hj
    rw [hc, holds_clauseC] at this
    simp only [Nat.add_assoc] at this
    rw [litVal_mask a _ _ _ _ (vin _ h0), litVal_mask a _ _ _ _ (vin _ h1),
      litVal_mask a _ _ _ _ (vin _ h2)] at this
    simp only [hc, orTwo, List.any_cons, List.any_nil, litVal, Bool.or_false]
    revert this
    cases a (o + (1 + (n + j))) <;> cases (ext x l₀.1 == l₀.2) <;> cases (ext x l₁.1 == l₁.2) <;>
      cases (ext x l₂.1 == l₂.2) <;> cases a o <;> decide
  have vtm (i : ℕ) (hi : i < n) :
      a (o + (1 + (n + (F.length + i)))) = ((ext s i && ext x i) ^^ a o) := by
    have := htm i hi
    simp only [Nat.add_assoc] at this
    rw [this]; cases ext s i <;> simp [vin i hi]
  have vstep (i : ℕ) (hi : i + 1 < n)
      (hacc : a (accIdx o n F.length i) = (pre s x (i + 1) ^^ a o)) :
      a (o + (1 + (2 * n + (F.length + 3 * i)))) =
        ((pre s x (i + 1) || (ext s (i + 1) && ext x (i + 1))) ^^ a o) ∧
      a (o + (2 + (2 * n + (F.length + 3 * i)))) =
        ((pre s x (i + 1) && (ext s (i + 1) && ext x (i + 1))) ^^ a o) ∧
      a (o + (3 + (2 * n + (F.length + 3 * i)))) = (pre s x (i + 2) ^^ a o) := by
    have e := vtm (i + 1) hi
    obtain ⟨e1, e2, e3⟩ := (holds_stepC a o n F.length i).1 (hst i (by omega))
    simp only [Nat.add_assoc] at e1 e2 e3
    rw [show 1 + (n + (F.length + (i + 1))) = 2 + (n + (F.length + i)) by omega] at e
    rw [hacc, e, maj_or] at e1
    rw [hacc, e, maj_and] at e2
    rw [e1, e2, maj_xor] at e3
    exact ⟨e1, e2, e3⟩
  have vacc (i : ℕ) (hi : i < n) : a (accIdx o n F.length i) = (pre s x (i + 1) ^^ a o) := by
    induction i with
    | zero => simpa [accIdx, pre, Nat.add_assoc] using vtm 0 hi
    | succ i ih => rw [accIdx_succ]; simpa [Nat.add_assoc] using (vstep i hi (ih (by omega))).2.2
  refine ⟨holds_iff.2 fun c hc => ?_, fun k hk => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := mem_getD [] hc; exact (vcl j hj).2
  rcases side_cases hk with
    rfl | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl | rfl | rfl⟩
  · simp [sideVal_zero]
  · rw [sideVal_input F s x hi, vin i hi]
  · rw [sideVal_clause F s x hj, (vcl j hj).1]
  · rw [sideVal_term F s x hi, vtm i hi]
  · rw [sideVal_hi, (vstep i hi (vacc i (by omega))).1]
  · rw [sideVal_lo, (vstep i hi (vacc i (by omega))).2.1]
  · rw [sideVal_sum, (vstep i hi (vacc i (by omega))).2.2]

end B0003
