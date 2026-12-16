import B0004.Physical

namespace B0004

open Finset Statements

lemma xorL_nil {α : Type} (f : α → Bool) : xorL f [] = false := rfl

lemma xorL_cons {α : Type} (f : α → Bool) (a : α) (l : List α) :
    xorL f (a :: l) = (f a ^^ xorL f l) := rfl

lemma xorL_flatMap {α β : Type} (f : β → Bool) (g : α → List β) (l : List α) :
    xorL f (l.flatMap g) = xorL (fun a => xorL f (g a)) l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, xorL_append, ih]; rfl

lemma xorL_decide_eq {α : Type} [DecidableEq α] (a : α) (l : List α) (hl : l.Nodup) :
    xorL (fun p => decide (p = a)) l = decide (a ∈ l) := by
  induction l with
  | nil => simp [xorL]
  | cons b l ih =>
    rw [List.nodup_cons] at hl
    rw [xorL_cons, ih hl.2]
    by_cases hb : b = a
    · subst hb
      simp [hl.1]
    · by_cases ha : a ∈ l
      · simp [hb, ha]
      · simp [hb, ha, Ne.symm hb]

lemma xorL_false {α : Type} (l : List α) : xorL (fun _ => false) l = false := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [xorL_cons, ih]; rfl

lemma bxor_val {w : ℕ} (u a : Fin (2 ^ w)) : (bxor u a).val = u.val ^^^ a.val := rfl

lemma bxor_bxor {w : ℕ} (u a : Fin (2 ^ w)) : bxor u (bxor u a) = a := by
  apply Fin.ext
  rw [bxor_val, bxor_val, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

lemma bxor_eq_iff {w : ℕ} (u a v : Fin (2 ^ w)) : bxor u a = v ↔ a = bxor u v := by
  constructor
  · rintro rfl
    rw [bxor_bxor]
  · rintro rfl
    rw [bxor_bxor]

lemma bxor_comm {w : ℕ} (u a : Fin (2 ^ w)) : bxor u a = bxor a u := by
  apply Fin.ext
  rw [bxor_val, bxor_val, Nat.xor_comm]

lemma label_val {Q : ℕ} (w : ℕ) (p : Fin Q) : (label w p).val = p.val % 2 ^ w := rfl

section Address

variable (P : CSP) (e : ℕ)

abbrev DS : Type := Sym P.n P.cons.length (2 ^ e) (2 ^ P.w)

def addr {B Q : ℕ} (a : Fin B → Fin Q × Fin Q) (j : Fin B) (b : Bool) : Fin Q :=
  if b then (a j).2 else (a j).1

def encode (x : Fin P.n → Bool) (a : Fin P.cons.length → Fin (2 ^ e) × Fin (2 ^ e)) :
    DS P e → Bool
  | .one => true
  | .src v => x v
  | .sel j b p => decide (p = addr a j b)
  | .pre j b p => decide (addr a j b ≤ p)
  | .bkt j b u => decide (label P.w (addr a j b) = u)
  | .look j u => decide ((bxor u (label P.w (a j).2)).val ∈ (P.cons.get j).2)

def word {Q : ℕ} (w : ℕ) (pq : Fin Q × Fin Q) : ℕ := (label w pq.1).val ^^^ (label w pq.2).val

def Valid (x : Fin P.n → Bool) (a : Fin P.cons.length → Fin (2 ^ e) × Fin (2 ^ e)) : Prop :=
  ∀ j, word P.w (a j) ∈ (P.cons.get j).2 ∧
    ∀ t : Fin P.w, (word P.w (a j)).testBit t = x ((P.cons.get j).1 t)

instance (x : Fin P.n → Bool) (a : Fin P.cons.length → Fin (2 ^ e) × Fin (2 ^ e)) :
    Decidable (Valid P e x a) :=
  inferInstanceAs (Decidable (∀ j, word P.w (a j) ∈ (P.cons.get j).2 ∧
    ∀ t : Fin P.w, (word P.w (a j)).testBit t = x ((P.cons.get j).1 t)))

def bucketEq (j : Fin P.cons.length) (b : Bool) (u : Fin (2 ^ P.w)) : List (DS P e) × Bool :=
  (.bkt j b u :: ((List.finRange (2 ^ e)).filter
    fun p : Fin (2 ^ e) => label P.w p = u).map (.sel j b), false)

def payloadEq (j : Fin P.cons.length) (t : Fin P.w) : List (DS P e) × Bool :=
  (.src ((P.cons.get j).1 t) :: [false, true].flatMap fun b =>
    ((List.finRange (2 ^ P.w)).filter fun u : Fin (2 ^ P.w) => u.val.testBit t.val).map
      (.bkt j b), false)

def lookEq (j : Fin P.cons.length) (u : Fin (2 ^ P.w)) : List (DS P e) × Bool :=
  (.look j u :: ((List.finRange (2 ^ P.w)).filter
    fun a : Fin (2 ^ P.w) => a.val ∈ (P.cons.get j).2).map
    (fun a : Fin (2 ^ P.w) => .bkt j true (bxor u a)), false)

lemma eqs_def : (daSystem P e).eqs = ([.one], true) :: (List.finRange P.cons.length).flatMap
    fun j => ([false, true].flatMap fun b =>
        (List.finRange (2 ^ e)).map (fun p => (prefixEq j b p, false)) ++
        ([.pre j b (lastPos e), .one], false) ::
          (List.finRange (2 ^ P.w)).map (bucketEq P e j b)) ++
      (List.finRange P.w).map (payloadEq P e j) ++ (List.finRange (2 ^ P.w)).map (lookEq P e j) :=
  rfl

lemma gates_def : (daSystem P e).gates = (List.finRange P.cons.length).flatMap fun j =>
    ([false, true].flatMap fun b => (List.finRange (2 ^ e)).map (prefixGate j b)) ++
      (List.finRange (2 ^ e)).map fun p => ⟨.sel j false p, [.look j (label P.w p), .one]⟩ :=
  rfl

lemma mem_bool (b : Bool) : b ∈ [false, true] := by cases b <;> simp

lemma mem_eqs_one : ([Sym.one], true) ∈ (daSystem P e).eqs := by
  rw [eqs_def]; exact List.mem_cons_self

lemma mem_eqs_body (j : Fin P.cons.length) (q : List (DS P e) × Bool)
    (h : q ∈ ([false, true].flatMap fun b =>
        (List.finRange (2 ^ e)).map (fun p => (prefixEq j b p, false)) ++
        ([.pre j b (lastPos e), .one], false) ::
          (List.finRange (2 ^ P.w)).map (bucketEq P e j b)) ++
      (List.finRange P.w).map (payloadEq P e j) ++ (List.finRange (2 ^ P.w)).map (lookEq P e j)) :
    q ∈ (daSystem P e).eqs := by
  rw [eqs_def]
  exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨j, List.mem_finRange j, h⟩)

lemma mem_eqs_side (j : Fin P.cons.length) (b : Bool) (q : List (DS P e) × Bool)
    (h : q ∈ (List.finRange (2 ^ e)).map (fun p => (prefixEq j b p, false)) ++
        ([.pre j b (lastPos e), .one], false) :: (List.finRange (2 ^ P.w)).map (bucketEq P e j b)) :
    q ∈ (daSystem P e).eqs :=
  mem_eqs_body P e j q (List.mem_append_left _ (List.mem_append_left _
    (List.mem_flatMap.2 ⟨b, mem_bool b, h⟩)))

lemma mem_eqs_prefix (j : Fin P.cons.length) (b : Bool) (p : Fin (2 ^ e)) :
    (prefixEq j b p, false) ∈ (daSystem P e).eqs :=
  mem_eqs_side P e j b _ (List.mem_append_left _ (List.mem_map.2 ⟨p, List.mem_finRange p, rfl⟩))

lemma mem_eqs_last (j : Fin P.cons.length) (b : Bool) :
    (([.pre j b (lastPos e), .one], false) : List (DS P e) × Bool) ∈ (daSystem P e).eqs :=
  mem_eqs_side P e j b _ (List.mem_append_right _ List.mem_cons_self)

lemma mem_eqs_bucket (j : Fin P.cons.length) (b : Bool) (u : Fin (2 ^ P.w)) :
    bucketEq P e j b u ∈ (daSystem P e).eqs :=
  mem_eqs_side P e j b _ (List.mem_append_right _ (List.mem_cons_of_mem _
    (List.mem_map.2 ⟨u, List.mem_finRange u, rfl⟩)))

lemma mem_eqs_payload (j : Fin P.cons.length) (t : Fin P.w) :
    payloadEq P e j t ∈ (daSystem P e).eqs :=
  mem_eqs_body P e j _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.2 ⟨t, List.mem_finRange t, rfl⟩)))

lemma mem_eqs_look (j : Fin P.cons.length) (u : Fin (2 ^ P.w)) :
    lookEq P e j u ∈ (daSystem P e).eqs :=
  mem_eqs_body P e j _ (List.mem_append_right _
    (List.mem_map.2 ⟨u, List.mem_finRange u, rfl⟩))

lemma mem_gates_prefix (j : Fin P.cons.length) (b : Bool) (p : Fin (2 ^ e)) :
    prefixGate j b p ∈ (daSystem P e).gates := by
  rw [gates_def]
  exact List.mem_flatMap.2 ⟨j, List.mem_finRange j, List.mem_append_left _
    (List.mem_flatMap.2 ⟨b, mem_bool b, List.mem_map.2 ⟨p, List.mem_finRange p, rfl⟩⟩)⟩

lemma mem_gates_look (j : Fin P.cons.length) (p : Fin (2 ^ e)) :
    (⟨.sel j false p, [.look j (label P.w p), .one]⟩ : Gate (DS P e)) ∈ (daSystem P e).gates := by
  rw [gates_def]
  exact List.mem_flatMap.2 ⟨j, List.mem_finRange j, List.mem_append_right _
    (List.mem_map.2 ⟨p, List.mem_finRange p, rfl⟩)⟩

lemma eqs_cases (q : List (DS P e) × Bool) (h : q ∈ (daSystem P e).eqs) :
    q = ([.one], true) ∨ ∃ j : Fin P.cons.length,
      (∃ b p, q = (prefixEq j b p, false)) ∨ (∃ b, q = ([.pre j b (lastPos e), .one], false)) ∨
      (∃ b u, q = bucketEq P e j b u) ∨ (∃ t, q = payloadEq P e j t) ∨
      (∃ u, q = lookEq P e j u) := by
  rw [eqs_def] at h
  rcases List.mem_cons.1 h with h | h
  · exact Or.inl h
  right
  obtain ⟨j, -, h⟩ := List.mem_flatMap.1 h
  refine ⟨j, ?_⟩
  rcases List.mem_append.1 h with h | h
  · rcases List.mem_append.1 h with h | h
    · obtain ⟨b, -, h⟩ := List.mem_flatMap.1 h
      rcases List.mem_append.1 h with h | h
      · obtain ⟨p, -, rfl⟩ := List.mem_map.1 h
        exact Or.inl ⟨b, p, rfl⟩
      · rcases List.mem_cons.1 h with h | h
        · exact Or.inr (Or.inl ⟨b, h⟩)
        · obtain ⟨u, -, rfl⟩ := List.mem_map.1 h
          exact Or.inr (Or.inr (Or.inl ⟨b, u, rfl⟩))
    · obtain ⟨t, -, rfl⟩ := List.mem_map.1 h
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t, rfl⟩)))
  · obtain ⟨u, -, rfl⟩ := List.mem_map.1 h
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨u, rfl⟩)))

lemma gates_cases (γ : Gate (DS P e)) (h : γ ∈ (daSystem P e).gates) :
    ∃ j : Fin P.cons.length, (∃ b p, γ = prefixGate j b p) ∨
      ∃ p, γ = ⟨.sel j false p, [.look j (label P.w p), .one]⟩ := by
  rw [gates_def] at h
  obtain ⟨j, -, h⟩ := List.mem_flatMap.1 h
  refine ⟨j, ?_⟩
  rcases List.mem_append.1 h with h | h
  · obtain ⟨b, -, h⟩ := List.mem_flatMap.1 h
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 h
    exact Or.inl ⟨b, p, rfl⟩
  · obtain ⟨p, -, rfl⟩ := List.mem_map.1 h
    exact Or.inr ⟨p, rfl⟩

end Address

end B0004
