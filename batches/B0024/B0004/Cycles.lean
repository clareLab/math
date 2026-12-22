import B0004.Local

namespace B0004

open Finset Statements

section Cycles

variable {B : Type}

def uAt (ρ : XorCycle B) (y : B → Bool) (j : ℕ) : Bool :=
  if h : j < ρ.len then y (ρ.pos ⟨j, h⟩) else false

def pfx (ρ : XorCycle B) (y : B → Bool) : ℕ → Bool
  | 0 => false
  | j + 1 => pfx ρ y j ^^ uAt ρ y j

lemma sgn_pfx (ρ : XorCycle B) (y : B → Bool) (k : ℕ) :
    sgn (pfx ρ y k) = ∏ i ∈ range k, sgn (uAt ρ y i) := by
  induction k with
  | zero => simp [pfx, sgn]
  | succ k ih => rw [pfx, sgn_xor, ih, prod_range_succ]

lemma sgn_pfx_pair (ρ : XorCycle B) (y : B → Bool) {j k : ℕ} (hjk : j ≤ k) :
    sgn (pfx ρ y j) * sgn (pfx ρ y k) = ∏ i ∈ Ico j k, sgn (uAt ρ y i) := by
  rw [sgn_pfx, sgn_pfx, ← prod_range_mul_prod_Ico _ hjk, ← mul_assoc, ← prod_mul_distrib]
  simp [sgn_mul_self]

variable (rs : List (XorCycle B))

abbrev CycleEqs (x : B ⊕ CyclePos rs → Bool) : Prop :=
  ∀ p : CyclePos rs, (x (.inr p) ^^ x (.inl ((rs.get p.1).pos p.2)) ^^
    x (.inr ⟨p.1, (rs.get p.1).next p.2⟩)) = (rs.get p.1).rhsAt p.2

abbrev CyclePar (y : B → Bool) : Prop :=
  ∀ r : Fin rs.length, pfx (rs.get r) y (rs.get r).len = (rs.get r).2

def lift (y : B → Bool) (c : Fin rs.length → Bool) : B ⊕ CyclePos rs → Bool :=
  Sum.elim y (fun p => c p.1 ^^ pfx (rs.get p.1) y p.2)

def zpos (r : Fin rs.length) (h : 0 < (rs.get r).1.length) : Fin (rs.get r).len :=
  ⟨0, by simp only [XorCycle.len]; omega⟩

lemma uAt_eq (ρ : XorCycle B) (y : B → Bool) (j : Fin ρ.len) : uAt ρ y j = y (ρ.pos j) := by
  simp [uAt, j.isLt]

lemma cycleEqs_lift (y : B → Bool) (c : Fin rs.length → Bool) (hpar : CyclePar rs y) :
    CycleEqs rs (lift rs y c) := by
  rintro ⟨r, j⟩
  have h := hpar r
  simp only [lift, Sum.elim_inl, Sum.elim_inr, XorCycle.next, XorCycle.rhsAt, ← uAt_eq]
  rcases Nat.lt_or_ge (j + 1) (rs.get r).len with hl | hl
  · rw [Nat.mod_eq_of_lt hl, pfx, beq_eq_false_iff_ne.2 hl.ne]
    simp
  · have hl' : (j : ℕ) + 1 = (rs.get r).len := by omega
    rw [← hl', pfx] at h
    rw [hl', Nat.mod_self, beq_self_eq_true, ← h]
    cases c r <;> simp [pfx]

lemma cycleEqs_pos (hne : ∀ r : Fin rs.length, 0 < (rs.get r).1.length)
    (x : B ⊕ CyclePos rs → Bool) (hx : CycleEqs rs x) (r : Fin rs.length) :
    ∀ (j : ℕ) (hj : j < (rs.get r).len), x (.inr ⟨r, ⟨j, hj⟩⟩) =
      (x (.inr ⟨r, zpos rs r (hne r)⟩) ^^ pfx (rs.get r) (fun b => x (.inl b)) j) := by
  intro j
  induction j with
  | zero => simp [pfx, zpos]
  | succ j ih =>
    intro hj
    have e := hx ⟨r, ⟨j, by omega⟩⟩
    simp only [XorCycle.next, XorCycle.rhsAt, Nat.mod_eq_of_lt hj, ih (by omega),
      beq_eq_false_iff_ne.2 hj.ne, Bool.and_false, bne_eq_false_iff_eq] at e
    rw [pfx, uAt, dif_pos (by omega), ← e, Bool.xor_assoc]

lemma cycleEqs_par (hne : ∀ r : Fin rs.length, 0 < (rs.get r).1.length)
    (x : B ⊕ CyclePos rs → Bool) (hx : CycleEqs rs x) : CyclePar rs (fun b => x (.inl b)) := by
  intro r
  obtain ⟨m, hm⟩ : ∃ m, (rs.get r).len = m + 1 := ⟨(rs.get r).len - 1, by
    simp only [XorCycle.len]; have := hne r; omega⟩
  have e := hx ⟨r, ⟨m, by omega⟩⟩
  simp only [XorCycle.next, XorCycle.rhsAt, ← hm, Nat.mod_self, beq_self_eq_true,
    Bool.and_true, cycleEqs_pos rs hne x hx r m] at e
  rw [hm, pfx, uAt, dif_pos (by omega), ← e]
  unfold zpos
  cases x (.inr ⟨r, ⟨0, _⟩⟩) <;> simp

variable [DecidableEq B] [Fintype B]

lemma sum_lift (hne : ∀ r : Fin rs.length, 0 < (rs.get r).1.length)
    (E : (B → Bool) → Prop) [DecidablePred E] (f : (B ⊕ CyclePos rs → Bool) → ℝ) :
    ∑ x ∈ univ.filter (fun x => CycleEqs rs x ∧ E (fun b => x (.inl b))), f x =
      ∑ y ∈ univ.filter (fun y => CyclePar rs y ∧ E y), ∑ c : Fin rs.length → Bool,
        f (lift rs y c) := by
  have key : ∀ x, CycleEqs rs x →
      lift rs (fun b => x (.inl b)) (fun r => x (.inr ⟨r, zpos rs r (hne r)⟩)) = x := by
    intro x hx
    funext v
    rcases v with b | ⟨r, ⟨j, hj⟩⟩
    · rfl
    · exact (cycleEqs_pos rs hne x hx r j hj).symm
  rw [← sum_product']
  refine sum_nbij' (fun x => ((fun b => x (.inl b)), fun r => x (.inr ⟨r, zpos rs r (hne r)⟩)))
    (fun q => lift rs q.1 q.2) ?_ ?_ (fun x hx => key x (mem_filter.1 hx).2.1) ?_
    (fun x hx => by rw [key x (mem_filter.1 hx).2.1])
  · simp only [mem_filter, mem_univ, true_and, mem_product, and_true]
    exact fun x hx => ⟨cycleEqs_par rs hne x hx.1, hx.2⟩
  · simp only [mem_filter, mem_univ, true_and, mem_product, and_true]
    exact fun q hq => ⟨cycleEqs_lift rs q.1 q.2 hq.1, by simpa [lift] using hq.2⟩
  · intro q _
    simp [lift, zpos, pfx]

end Cycles

end B0004
