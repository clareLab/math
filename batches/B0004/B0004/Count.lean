import B0004.Decode

namespace B0004

open Finset Statements

lemma card_label {w e : ℕ} (hwe : w ≤ e) (v : Fin (2 ^ w)) :
    (univ.filter fun p : Fin (2 ^ e) => label w p = v).card = 2 ^ (e - w) := by
  have hQ : 2 ^ e = 2 ^ w * 2 ^ (e - w) := by rw [← pow_add]; congr 1; omega
  have hL : 0 < 2 ^ w := Nat.two_pow_pos w
  rw [← Finset.card_fin (2 ^ (e - w))]
  symm
  apply card_nbij' (fun k : Fin (2 ^ (e - w)) => (⟨v + 2 ^ w * k, by
      have := v.isLt; have := k.isLt
      rw [hQ]
      calc v.val + 2 ^ w * k.val < 2 ^ w + 2 ^ w * k.val := by omega
        _ = 2 ^ w * (k.val + 1) := by ring
        _ ≤ 2 ^ w * 2 ^ (e - w) := Nat.mul_le_mul_left _ (by omega)⟩ : Fin (2 ^ e)))
    (fun p => ⟨p.val / 2 ^ w, by
      apply Nat.div_lt_of_lt_mul
      rw [← hQ]; exact p.isLt⟩)
  · intro k _
    simp only [mem_coe, mem_filter, mem_univ, true_and]
    apply Fin.ext
    rw [label_val]
    simp only
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt v.isLt]
  · intro p _
    exact mem_coe.2 (mem_univ _)
  · intro k _
    apply Fin.ext
    simp only
    rw [Nat.add_mul_div_left _ _ hL, Nat.div_eq_of_lt v.isLt, zero_add]
  · intro p hp
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hp
    apply Fin.ext
    simp only
    have h1 : p.val % 2 ^ w = v.val := by rw [← label_val, hp]
    have := Nat.mod_add_div p.val (2 ^ w)
    omega

lemma card_label_pred {w e : ℕ} (hwe : w ≤ e) (φ : Fin (2 ^ w) → Prop) [DecidablePred φ] :
    (univ.filter fun p : Fin (2 ^ e) => φ (label w p)).card =
      2 ^ (e - w) * (univ.filter φ).card := by
  rw [card_eq_sum_card_fiberwise (f := label w) (t := univ.filter φ)]
  · rw [mul_comm, card_eq_sum_ones, sum_mul, one_mul]
    apply sum_congr rfl
    intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv
    rw [← card_label hwe v]
    congr 1
    ext p
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; exact ⟨h ▸ hv, h⟩
  · intro p hp
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hp ⊢
    exact hp

lemma card_xor_pred {w : ℕ} (c : Fin (2 ^ w)) (φ : Fin (2 ^ w) → Prop) [DecidablePred φ] :
    (univ.filter fun v : Fin (2 ^ w) => φ (bxor c v)).card = (univ.filter φ).card := by
  apply card_nbij' (bxor c) (bxor c)
  · intro v hv
    simpa using hv
  · intro v hv
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hv ⊢
    rw [bxor_bxor]; exact hv
  · intro v _; exact bxor_bxor c v
  · intro v _; exact bxor_bxor c v

section Pairs

variable {w e : ℕ} (hwe : w ≤ e) (W : ℕ → Prop) [DecidablePred W]

def wordPairs (w e : ℕ) (W : ℕ → Prop) [DecidablePred W] : Finset (Fin (2 ^ e) × Fin (2 ^ e)) :=
  univ.filter fun pq => W (word w pq)

lemma word_eq (p q : Fin (2 ^ e)) : word w (p, q) = (bxor (label w p) (label w q)).val := rfl

include hwe in
lemma card_wordPairs_fst (p0 : Fin (2 ^ e)) :
    ((wordPairs w e W).filter fun pq => pq.1 = p0).card =
      2 ^ (e - w) * (univ.filter fun v : Fin (2 ^ w) => W v.val).card := by
  rw [← card_xor_pred (label w p0) (fun v : Fin (2 ^ w) => W v.val)]
  rw [← card_label_pred hwe (fun v => W (bxor (label w p0) v).val)]
  apply card_nbij' (fun pq => pq.2) (fun q => (p0, q))
  · intro pq hpq
    simp only [wordPairs, mem_coe, mem_filter, mem_univ, true_and] at hpq ⊢
    rw [← hpq.2]
    exact hpq.1
  · intro q hq
    simp only [wordPairs, mem_coe, mem_filter, mem_univ, true_and] at hq ⊢
    exact ⟨hq, trivial⟩
  · intro pq hpq
    simp only [wordPairs, mem_coe, mem_filter, mem_univ, true_and] at hpq
    rw [← hpq.2]
  · intro q _
    rfl

lemma card_wordPairs_snd (p0 : Fin (2 ^ e)) :
    ((wordPairs w e W).filter fun pq => pq.2 = p0).card =
      ((wordPairs w e W).filter fun pq => pq.1 = p0).card := by
  apply card_nbij' (fun pq => (pq.2, pq.1)) (fun pq => (pq.2, pq.1))
  · intro pq hpq
    simp only [wordPairs, mem_coe, mem_filter, mem_univ, true_and] at hpq ⊢
    refine ⟨?_, hpq.2⟩
    rw [word_eq, bxor_comm, ← word_eq]
    exact hpq.1
  · intro pq hpq
    simp only [wordPairs, mem_coe, mem_filter, mem_univ, true_and] at hpq ⊢
    refine ⟨?_, hpq.2⟩
    rw [word_eq, bxor_comm, ← word_eq]
    exact hpq.1
  · intro pq _; rfl
  · intro pq _; rfl

include hwe in
lemma card_wordPairs (p0 : Fin (2 ^ e)) :
    (wordPairs w e W).card = 2 ^ e * ((wordPairs w e W).filter fun pq => pq.1 = p0).card := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ)]
  · simp only [card_wordPairs_fst hwe W]
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  · intro pq _
    exact mem_coe.2 (mem_univ _)

end Pairs

section Valid

variable (P : CSP) (e : ℕ)

def validPairs (x : Fin P.n → Bool) (j : Fin P.cons.length) : Finset (Fin (2 ^ e) × Fin (2 ^ e)) :=
  wordPairs P.w e fun u =>
    u ∈ (P.cons.get j).2 ∧ ∀ t : Fin P.w, u.testBit t = x ((P.cons.get j).1 t)

lemma valid_iff (x : Fin P.n → Bool) (a : Fin P.cons.length → Fin (2 ^ e) × Fin (2 ^ e)) :
    Valid P e x a ↔ a ∈ Fintype.piFinset (validPairs P e x) := by
  simp [Valid, validPairs, wordPairs, Fintype.mem_piFinset]

def validSet : Finset ((Fin P.n → Bool) × (Fin P.cons.length → Fin (2 ^ e) × Fin (2 ^ e))) :=
  univ.filter fun xa => Valid P e xa.1 xa.2

lemma card_filter_prod {α β : Type} [Fintype α] [Fintype β] (R : α × β → Prop) [DecidablePred R] :
    (univ.filter R).card = ∑ x : α, (univ.filter fun y : β => R (x, y)).card := by
  rw [card_filter, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  rw [card_filter]

lemma card_piFinset_split {ι : Type} [Fintype ι] [DecidableEq ι] {κ : Type} [DecidableEq κ]
    (s : ι → Finset κ) (j0 : ι) (t : Finset κ) :
    (Fintype.piFinset (Function.update s j0 t)).card * (s j0).card =
      (Fintype.piFinset s).card * t.card := by
  rw [Fintype.card_piFinset, Fintype.card_piFinset]
  have hu : ∀ i, (Function.update s j0 t i).card =
      Function.update (fun j => (s j).card) j0 t.card i := by
    intro i
    by_cases h : i = j0
    · subst h; simp
    · simp [Function.update_of_ne h]
  simp only [hu]
  rw [prod_update_of_mem (mem_univ j0) (fun j => (s j).card) t.card]
  have h := prod_update_of_mem (mem_univ j0) (fun j => (s j).card) (s j0).card
  rw [Function.update_eq_self] at h
  rw [h]
  ring

theorem card_validSet_filter (hwe : P.w ≤ e) (j0 : Fin P.cons.length) (b : Bool)
    (p0 : Fin (2 ^ e)) :
    2 ^ e * ((validSet P e).filter fun xa => addr xa.2 j0 b = p0).card = (validSet P e).card := by
  rw [validSet, filter_filter, card_filter_prod, card_filter_prod, mul_sum]
  apply sum_congr rfl
  intro x _
  have hset : (univ.filter fun a : Fin P.cons.length → Fin (2 ^ e) × Fin (2 ^ e) =>
      Valid P e (x, a).1 (x, a).2 ∧ addr (x, a).2 j0 b = p0) =
      Fintype.piFinset (Function.update (validPairs P e x) j0
        ((validPairs P e x j0).filter fun pq => addr (fun _ => pq) j0 b = p0)) := by
    ext a
    simp only [mem_filter, mem_univ, true_and, valid_iff, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h1, h2⟩ j
      by_cases hj : j = j0
      · subst hj
        rw [Function.update_self, mem_filter]
        exact ⟨h1 j, by cases b <;> exact h2⟩
      · rw [Function.update_of_ne hj]
        exact h1 j
    · intro h
      refine ⟨fun j => ?_, ?_⟩
      · by_cases hj : j = j0
        · subst hj
          have := h j
          rw [Function.update_self, mem_filter] at this
          exact this.1
        · have := h j
          rw [Function.update_of_ne hj] at this
          exact this
      · have := h j0
        rw [Function.update_self, mem_filter] at this
        cases b <;> exact this.2
  have hset2 : (univ.filter fun a : Fin P.cons.length → Fin (2 ^ e) × Fin (2 ^ e) =>
      Valid P e (x, a).1 (x, a).2) = Fintype.piFinset (validPairs P e x) := by
    ext a
    simp only [mem_filter, mem_univ, true_and, valid_iff]
  rw [hset, hset2]
  have hk : (validPairs P e x j0).card = 2 ^ e *
      ((validPairs P e x j0).filter fun pq => addr (fun _ => pq) j0 b = p0).card := by
    cases b
    · exact card_wordPairs hwe _ p0
    · show (wordPairs P.w e _).card = 2 ^ e * ((wordPairs P.w e _).filter fun pq => pq.2 = p0).card
      rw [card_wordPairs_snd]
      exact card_wordPairs hwe _ p0
  have := card_piFinset_split (validPairs P e x) j0
    ((validPairs P e x j0).filter fun pq => addr (fun _ => pq) j0 b = p0)
  rw [hk] at this
  have hpos : 0 < ((validPairs P e x j0).filter fun pq => addr (fun _ => pq) j0 b = p0).card ∨
      ((validPairs P e x j0).filter fun pq => addr (fun _ => pq) j0 b = p0).card = 0 := by omega
  rcases hpos with hpos | hzero
  · have h2 : (Fintype.piFinset (Function.update (validPairs P e x) j0
        ((validPairs P e x j0).filter fun pq => addr (fun _ => pq) j0 b = p0))).card * 2 ^ e =
        (Fintype.piFinset (validPairs P e x)).card := by
      have := this
      rw [show ∀ A B C : ℕ, A * (B * C) = A * B * C from fun A B C => by ring] at this
      exact Nat.eq_of_mul_eq_mul_right hpos this
    rw [mul_comm]; exact h2
  · have h1 : (validPairs P e x j0).card = 0 := by rw [hk, hzero, mul_zero]
    have h2 : (Fintype.piFinset (validPairs P e x)).card = 0 := by
      rw [Fintype.card_piFinset]
      exact prod_eq_zero (mem_univ j0) h1
    have h3 : (Fintype.piFinset (Function.update (validPairs P e x) j0
        ((validPairs P e x j0).filter fun pq => addr (fun _ => pq) j0 b = p0))).card = 0 := by
      rw [Fintype.card_piFinset]
      exact prod_eq_zero (mem_univ j0) (by rw [Function.update_self]; exact hzero)
    rw [h2, h3, mul_zero]

end Valid

end B0004
