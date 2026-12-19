import B0004.Address

namespace B0004

open Finset Statements

lemma dec_congr {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) : decide p = decide q :=
  decide_eq_decide.mpr h

lemma xorL_decide_eq' {α : Type} [DecidableEq α] (a : α) (l : List α) (hl : l.Nodup) :
    xorL (fun p => decide (a = p)) l = decide (a ∈ l) := by
  rw [← xorL_decide_eq a l hl]
  congr 1
  funext p
  exact dec_congr eq_comm

lemma chain_nat (a p : ℕ) (hp : 0 < p) :
    (decide (a ≤ p) ^^ (decide (a ≤ p - 1) ^^ (decide (p = a) ^^ false))) = false := by
  rcases lt_trichotomy a p with h | rfl | h
  · rw [decide_eq_true (by omega : a ≤ p), decide_eq_true (by omega : a ≤ p - 1),
      decide_eq_false (by omega : ¬ p = a)]
    rfl
  · rw [decide_eq_true (le_refl a), decide_eq_false (by omega : ¬ a ≤ a - 1), decide_eq_true rfl]
    rfl
  · rw [decide_eq_false (by omega : ¬ a ≤ p), decide_eq_false (by omega : ¬ a ≤ p - 1),
      decide_eq_false (by omega : ¬ p = a)]
    rfl

lemma one_hot {Q : ℕ} (hQ : 0 < Q) (s c : ℕ → Bool) (h0 : c 0 = s 0)
    (hstep : ∀ p, p + 1 < Q → c (p + 1) = (c p ^^ s (p + 1))) (hlast : c (Q - 1) = true)
    (hgate : ∀ p, p + 1 < Q → s (p + 1) = true → c p = false) :
    ∃ p0 < Q, ∀ p < Q, s p = decide (p = p0) ∧ c p = decide (p0 ≤ p) := by
  have hex : ∃ p, p < Q ∧ s p = true := by
    by_contra hno
    push Not at hno
    have hall : ∀ p, p < Q → c p = false := by
      intro p
      induction p with
      | zero =>
        intro h
        rw [h0]
        simpa using hno 0 h
      | succ p ih =>
        intro hp
        rw [hstep p hp, ih (by omega)]
        simpa using hno (p + 1) hp
    rw [hall (Q - 1) (by omega)] at hlast
    exact absurd hlast (by decide)
  classical
  have hspec := Nat.find_spec hex
  have hmin : ∀ p < Nat.find hex, ¬ (p < Q ∧ s p = true) := fun p hp => Nat.find_min hex hp
  generalize Nat.find hex = p0 at hspec hmin
  obtain ⟨hp0Q, hp0s⟩ := hspec
  refine ⟨p0, hp0Q, ?_⟩
  intro p
  induction p with
  | zero =>
    intro _
    by_cases hz : p0 = 0
    · subst hz
      refine ⟨by rw [hp0s]; rfl, ?_⟩
      rw [h0, hp0s]
      rfl
    · have hs0 : s 0 = false := by
        have := hmin 0 (by omega)
        cases h : s 0
        · rfl
        · exact absurd ⟨hQ, h⟩ this
      refine ⟨by rw [hs0, decide_eq_false (by omega : ¬ (0 = p0))], ?_⟩
      rw [h0, hs0, decide_eq_false (by omega : ¬ p0 ≤ 0)]
  | succ p ih =>
    intro hp
    obtain ⟨ihs, ihc⟩ := ih (by omega)
    have hs : s (p + 1) = decide (p + 1 = p0) := by
      rcases lt_trichotomy (p + 1) p0 with h | h | h
      · have := hmin (p + 1) h
        rw [decide_eq_false (by omega)]
        cases hsp : s (p + 1)
        · rfl
        · exact absurd ⟨hp, hsp⟩ this
      · rw [h, hp0s, decide_eq_true rfl]
      · have hc : c p = true := by rw [ihc, decide_eq_true (by omega)]
        rw [decide_eq_false (by omega)]
        cases hsp : s (p + 1)
        · rfl
        · have := hgate p hp hsp
          rw [hc] at this
          exact absurd this (by decide)
    refine ⟨hs, ?_⟩
    rw [hstep p hp, ihc, hs]
    rcases lt_trichotomy (p + 1) p0 with h | h | h
    · rw [decide_eq_false (by omega : ¬ p0 ≤ p), decide_eq_false (by omega : ¬ p + 1 = p0),
        decide_eq_false (by omega : ¬ p0 ≤ p + 1)]
      rfl
    · rw [decide_eq_false (by omega : ¬ p0 ≤ p), decide_eq_true h,
        decide_eq_true (by omega : p0 ≤ p + 1)]
      rfl
    · rw [decide_eq_true (by omega : p0 ≤ p), decide_eq_false (by omega : ¬ p + 1 = p0),
        decide_eq_true (by omega : p0 ≤ p + 1)]
      rfl

section Logic

variable (P : CSP) (e : ℕ)

lemma mem_filter_label (p : Fin (2 ^ e)) (u : Fin (2 ^ P.w)) :
    p ∈ (List.finRange (2 ^ e)).filter (fun q : Fin (2 ^ e) => label P.w q = u) ↔
      label P.w p = u := by
  simp

lemma nodup_filter_fin {n : ℕ} (f : Fin n → Bool) : ((List.finRange n).filter f).Nodup :=
  (List.nodup_finRange n).filter f

lemma xor_bucket (A : Fin (2 ^ e)) (u : Fin (2 ^ P.w)) :
    xorL (fun p : Fin (2 ^ e) => decide (p = A))
      ((List.finRange (2 ^ e)).filter fun q : Fin (2 ^ e) => label P.w q = u) =
      decide (label P.w A = u) := by
  rw [xorL_decide_eq _ _ (nodup_filter_fin _)]
  exact dec_congr (mem_filter_label P e A u)

lemma xor_bits (v : Fin (2 ^ P.w)) (t : Fin P.w) :
    xorL (fun u : Fin (2 ^ P.w) => decide (v = u))
      ((List.finRange (2 ^ P.w)).filter fun u : Fin (2 ^ P.w) => u.val.testBit t.val) =
      v.val.testBit t.val := by
  rw [xorL_decide_eq' _ _ (nodup_filter_fin _)]
  simp

lemma xor_look (v u : Fin (2 ^ P.w)) (j : Fin P.cons.length) :
    xorL (fun a : Fin (2 ^ P.w) => decide (v = bxor u a))
      ((List.finRange (2 ^ P.w)).filter fun a : Fin (2 ^ P.w) => a.val ∈ (P.cons.get j).2) =
      decide ((bxor u v).val ∈ (P.cons.get j).2) := by
  have : (fun a : Fin (2 ^ P.w) => decide (v = bxor u a)) = fun a => decide (a = bxor u v) := by
    funext a
    apply dec_congr
    rw [eq_comm, bxor_eq_iff]
  rw [this, xorL_decide_eq _ _ (nodup_filter_fin _)]
  simp

lemma addr_false {B Q : ℕ} (a : Fin B → Fin Q × Fin Q) (j : Fin B) : addr a j false = (a j).1 := rfl

lemma addr_true {B Q : ℕ} (a : Fin B → Fin Q × Fin Q) (j : Fin B) : addr a j true = (a j).2 := rfl

lemma encode_logOK (x : Fin P.n → Bool) (a : Fin P.cons.length → Fin (2 ^ e) × Fin (2 ^ e))
    (hv : Valid P e x a) : LogOK (daSystem P e) (encode P e x a) := by
  intro q hq
  rcases eqs_cases P e q hq with
    rfl | ⟨j, ⟨b, p, rfl⟩ | ⟨b, rfl⟩ | ⟨b, u, rfl⟩ | ⟨t, rfl⟩ | ⟨u, rfl⟩⟩
  · rfl
  · simp only [prefixEq]
    split_ifs with h0
    · show (decide (addr a j b ≤ p) ^^ (decide (p = addr a j b) ^^ false)) = false
      have e1 : decide (addr a j b ≤ p) = decide (p = addr a j b) := by
        apply dec_congr
        rw [Fin.le_iff_val_le_val, Fin.ext_iff, h0]
        omega
      rw [e1]
      cases decide (p = addr a j b) <;> rfl
    · show (decide (addr a j b ≤ p) ^^ (decide (addr a j b ≤ predPos p) ^^
        (decide (p = addr a j b) ^^ false))) = false
      have e1 : decide (addr a j b ≤ p) = decide ((addr a j b).val ≤ p.val) :=
        dec_congr Fin.le_iff_val_le_val
      have e2 : decide (addr a j b ≤ predPos p) = decide ((addr a j b).val ≤ p.val - 1) :=
        dec_congr Fin.le_iff_val_le_val
      have e3 : decide (p = addr a j b) = decide (p.val = (addr a j b).val) := dec_congr Fin.ext_iff
      rw [e1, e2, e3]
      exact chain_nat _ _ (by omega)
  · show (decide (addr a j b ≤ lastPos e) ^^ (true ^^ false)) = false
    rw [decide_eq_true]
    · rfl
    · rw [Fin.le_iff_val_le_val]
      simp only [lastPos]
      omega
  · show (decide (label P.w (addr a j b) = u) ^^ xorL (encode P e x a)
      (((List.finRange (2 ^ e)).filter fun p : Fin (2 ^ e) => label P.w p = u).map (.sel j b))) =
        false
    rw [xorL_map]
    show (decide (label P.w (addr a j b) = u) ^^ xorL (fun p => decide (p = addr a j b))
      ((List.finRange (2 ^ e)).filter fun p : Fin (2 ^ e) => label P.w p = u)) = false
    rw [xor_bucket]
    cases decide (label P.w (addr a j b) = u) <;> rfl
  · show (x ((P.cons.get j).1 t) ^^ xorL (encode P e x a) ([false, true].flatMap fun b =>
      ((List.finRange (2 ^ P.w)).filter fun u : Fin (2 ^ P.w) => u.val.testBit t.val).map
        (.bkt j b))) = false
    rw [xorL_flatMap]
    simp only [xorL_cons, xorL_nil, xorL_map]
    show (x ((P.cons.get j).1 t) ^^ (xorL (fun u => decide (label P.w (addr a j false) = u))
      ((List.finRange (2 ^ P.w)).filter fun u : Fin (2 ^ P.w) => u.val.testBit t.val) ^^
      (xorL (fun u => decide (label P.w (addr a j true) = u))
      ((List.finRange (2 ^ P.w)).filter fun u : Fin (2 ^ P.w) => u.val.testBit t.val) ^^ false))) =
        false
    rw [xor_bits, xor_bits, ← (hv j).2 t]
    simp only [word, Nat.testBit_xor, addr_false, addr_true]
    cases (label P.w (a j).1).val.testBit t <;> cases (label P.w (a j).2).val.testBit t <;> rfl
  · show (decide ((bxor u (label P.w (a j).2)).val ∈ (P.cons.get j).2) ^^ xorL (encode P e x a)
      (((List.finRange (2 ^ P.w)).filter fun a : Fin (2 ^ P.w) => a.val ∈ (P.cons.get j).2).map
        (fun a : Fin (2 ^ P.w) => .bkt j true (bxor u a)))) = false
    rw [xorL_map]
    show (decide ((bxor u (label P.w (a j).2)).val ∈ (P.cons.get j).2) ^^
      xorL (fun c : Fin (2 ^ P.w) => decide (label P.w (addr a j true) = bxor u c))
      ((List.finRange (2 ^ P.w)).filter fun a : Fin (2 ^ P.w) => a.val ∈ (P.cons.get j).2)) = false
    rw [xor_look, addr_true]
    cases decide ((bxor u (label P.w (a j).2)).val ∈ (P.cons.get j).2) <;> rfl

lemma encode_gateOK (x : Fin P.n → Bool) (a : Fin P.cons.length → Fin (2 ^ e) × Fin (2 ^ e))
    (hv : Valid P e x a) : GateOK (daSystem P e) (encode P e x a) := by
  intro γ hγ hact
  rcases gates_cases P e γ hγ with ⟨j, ⟨b, p, rfl⟩ | ⟨p, rfl⟩⟩
  · simp only [prefixGate] at hact ⊢
    have hp : p = addr a j b := by simpa [encode] using hact
    split_ifs with h0
    · rfl
    · show (decide (addr a j b ≤ predPos p) ^^ false) = false
      rw [decide_eq_false]
      · rfl
      · rw [Fin.le_iff_val_le_val, ← hp]
        simp only [predPos]
        omega
  · have hp : p = (a j).1 := by simpa [encode, addr] using hact
    subst hp
    show (decide ((bxor (label P.w (a j).1) (label P.w (a j).2)).val ∈ (P.cons.get j).2) ^^
      (true ^^ false)) = false
    rw [decide_eq_true]
    · rfl
    · rw [bxor_val]
      exact (hv j).1

lemma encode_inj {x x' : Fin P.n → Bool} {a a' : Fin P.cons.length → Fin (2 ^ e) × Fin (2 ^ e)}
    (h : encode P e x a = encode P e x' a') : x = x' ∧ a = a' := by
  constructor
  · funext v
    exact congrFun h (.src v)
  · funext j
    have h1 := congrFun h (.sel j false (a j).1)
    have h2 := congrFun h (.sel j true (a j).2)
    simp only [encode, addr, Bool.false_eq_true, ↓reduceIte, decide_true] at h1 h2
    exact Prod.ext (of_decide_eq_true h1.symm) (of_decide_eq_true h2.symm)

end Logic

end B0004
