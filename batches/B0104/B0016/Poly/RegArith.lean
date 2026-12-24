module

public import B0016.Poly.RegCompile

@[expose] public section

namespace B0016.Poly

open B0016.Statements

theorem St.eq_of {R Q : Type} {s t : St R Q} (h1 : ∀ r, s.regs r = t.regs r)
    (h2 : ∀ q, s.lists q = t.lists q) (h3 : s.inp = t.inp) (h4 : s.outr = t.outr) : s = t :=
  St.ext (funext h1) (funext h2) h3 h4

theorem encNats_length (l : List ℕ) : (encNats l).length = l.sum + l.length := by
  induction l with
  | nil => rfl
  | cons n l ih =>
      rw [encNats_cons]
      simp only [u, List.length_append, List.length_replicate, List.length_cons, ih,
        List.sum_cons]
      omega

theorem le_encNats_length {n : ℕ} {l : List ℕ} (h : n ∈ l) : n ≤ (encNats l).length := by
  rw [encNats_length]
  have := List.le_sum_of_mem h
  omega

theorem length_le_encNats_length (l : List ℕ) : l.length ≤ (encNats l).length := by
  rw [encNats_length]
  omega

macro "upd_fin" : tactic =>
  `(tactic| ((try simp only [B0016.Poly.Cmd.eval, B0016.Poly.Cmd.cost, Function.update_apply]) <;>
    (try split_ifs) <;> subst_vars <;> (try simp_all) <;> (try omega)))

namespace Cmd

section Loops

variable {R Q : Type} [DecidableEq R] [DecidableEq Q]

theorem eval_seq (c₁ c₂ : Cmd R Q) (s : St R Q) : eval (.seq c₁ c₂) s = eval c₂ (eval c₁ s) :=
  rfl

theorem cost_seq (c₁ c₂ : Cmd R Q) (s : St R Q) :
    cost (.seq c₁ c₂) s = cost c₁ s + cost c₂ (eval c₁ s) := rfl

omit [DecidableEq Q] in
theorem repSem_induct (f : St R Q → St R Q) (r : R) (I : ℕ → St R Q → Prop)
    (h : ∀ k s, I (k + 1) s → I k (f { s with regs := Function.update s.regs r k })) :
    ∀ n s, I n s → I 0 (repSem f r n s)
  | 0, _, hs => hs
  | n + 1, s, hs => repSem_induct f r I h n _ (h n s hs)

omit [DecidableEq Q] in
theorem repCost_le (f : St R Q → St R Q) (g : St R Q → ℕ) (r : R) (I : ℕ → St R Q → Prop)
    (B : ℕ) (h : ∀ k s, I (k + 1) s → I k (f { s with regs := Function.update s.regs r k }) ∧
      g { s with regs := Function.update s.regs r k } ≤ B) :
    ∀ n s, I n s → repCost f g r n s ≤ n * (B + 1) + 1
  | 0, _, _ => by simp [repCost]
  | n + 1, s, hs => by
      obtain ⟨h1, h2⟩ := h n s hs
      have ih := repCost_le f g r I B h n _ h1
      have e : (n + 1) * (B + 1) = n * (B + 1) + (B + 1) := by ring
      simp only [repCost]
      omega

theorem eachSem_induct (f : St R Q → St R Q) (r : R) (q : Q) (I : List ℕ → St R Q → Prop)
    (h : ∀ n ns s, I (n :: ns) s →
      I ns (f { s with
        regs := Function.update s.regs r n
        lists := Function.update s.lists q ns })) :
    ∀ l s, I l s → I [] (eachSem f r q l s)
  | [], _, hs => hs
  | n :: ns, s, hs => eachSem_induct f r q I h ns _ (h n ns s hs)

theorem eachCost_le (f : St R Q → St R Q) (g : St R Q → ℕ) (r : R) (q : Q)
    (I : List ℕ → St R Q → Prop) (B : ℕ)
    (h : ∀ n ns s, I (n :: ns) s →
      I ns (f { s with
        regs := Function.update s.regs r n
        lists := Function.update s.lists q ns }) ∧
      2 * s.regs r + 2 * n + 2 +
        g { s with
          regs := Function.update s.regs r n
          lists := Function.update s.lists q ns } ≤ B) :
    ∀ l s, I l s → eachCost f g r q l s ≤ l.length * (B + 1) + 1
  | [], _, _ => by simp [eachCost]
  | n :: ns, s, hs => by
      obtain ⟨h1, h2⟩ := h n ns s hs
      have ih := eachCost_le f g r q I B h ns _ h1
      have e : (ns.length + 1) * (B + 1) = ns.length * (B + 1) + (B + 1) := by ring
      simp only [eachCost, List.length_cons]
      omega

theorem eval_ifZ (r : R) (c₁ c₂ : Cmd R Q) (s : St R Q) :
    eval (.ifZ r c₁ c₂) s = if s.regs r = 0 then eval c₁ s else eval c₂ s := rfl

theorem cost_ifZ (r : R) (c₁ c₂ : Cmd R Q) (s : St R Q) :
    cost (.ifZ r c₁ c₂) s = (if s.regs r = 0 then cost c₁ s else cost c₂ s) + 1 := rfl

theorem eval_rep (r : R) (b : Cmd R Q) (s : St R Q) :
    eval (.rep r b) s = repSem (eval b) r (s.regs r) s := rfl

theorem cost_rep (r : R) (b : Cmd R Q) (s : St R Q) :
    cost (.rep r b) s = repCost (eval b) (cost b) r (s.regs r) s := rfl

theorem eval_each (r : R) (q : Q) (b : Cmd R Q) (s : St R Q) :
    eval (.each r q b) s = eachSem (eval b) r q (s.lists q) s := rfl

theorem cost_each (r : R) (q : Q) (b : Cmd R Q) (s : St R Q) :
    cost (.each r q b) s = eachCost (eval b) (cost b) r q (s.lists q) s := rfl

theorem cost_clr (r : R) (s : St R Q) : cost (.clr r : Cmd R Q) s = 2 * s.regs r + 1 := rfl

end Loops

section Defs

variable {R Q : Type}

def mov (r a : R) : Cmd R Q := .seq (.clr r) (.add r a)

def setC (r : R) (c : ℕ) : Cmd R Q := .seq (.clr r) (.addC r c)

def plus (r a b : R) : Cmd R Q := .seq (mov r a) (.add r b)

def minus (r a b : R) : Cmd R Q := .seq (mov r a) (.sub r b)

def times (r a b c : R) : Cmd R Q := .seq (mov c b) (.seq (.clr r) (.rep c (.add r a)))

def cmpLe (r a b t : R) (v₁ v₀ : ℕ) : Cmd R Q :=
  .seq (minus t a b) (.seq (.ifZ t (setC r v₁) (setC r v₀)) (.clr t))

def cmpEq (r a b t : R) (v₁ v₀ : ℕ) : Cmd R Q :=
  .seq (minus t a b) (.seq (.ifZ t (cmpLe r b a t v₁ v₀) (setC r v₀)) (.clr t))

theorem WF_mov {r a : R} (h : r ≠ a) : WF (mov r a : Cmd R Q) := by
  simp [mov, WF, h]

theorem WF_times {r a b c : R} (hcb : c ≠ b) (hra : r ≠ a) (hcr : c ≠ r) (hca : c ≠ a) :
    WF (times r a b c : Cmd R Q) := by
  simp [times, mov, WF, touches, hcb, hra, Ne.symm hcr, Ne.symm hca]

theorem WF_cmpLe {r a b t : R} (hta : t ≠ a) (htb : t ≠ b) (v₁ v₀ : ℕ) :
    WF (cmpLe r a b t v₁ v₀ : Cmd R Q) := by
  simp [cmpLe, minus, setC, mov, WF, hta, htb]

theorem WF_cmpEq {r a b t : R} (hta : t ≠ a) (htb : t ≠ b) (v₁ v₀ : ℕ) :
    WF (cmpEq r a b t v₁ v₀ : Cmd R Q) := by
  simp [cmpEq, cmpLe, minus, setC, mov, WF, hta, htb]

end Defs

section Arith

variable {R Q : Type} [DecidableEq R] [DecidableEq Q]

theorem eval_mov {r a : R} (h : r ≠ a) (s : St R Q) :
    eval (mov r a) s = { s with regs := Function.update s.regs r (s.regs a) } := by
  refine St.eq_of (fun x => ?_) (fun _ => rfl) rfl rfl
  rcases eq_or_ne x r with rfl | hx
  · simp [mov, eval, Ne.symm h]
  · simp [mov, eval, hx]

theorem cost_mov (r a : R) (s : St R Q) {M : ℕ} (hr : s.regs r ≤ M) (ha : s.regs a ≤ M) :
    cost (mov r a) s ≤ 6 * M + 3 := by
  show 2 * s.regs r + 1 + (4 * Function.update s.regs r 0 a + 2) ≤ _
  rw [Function.update_apply]
  split_ifs <;> omega

theorem cost_mov_eq {r a : R} (h : r ≠ a) (s : St R Q) :
    cost (mov r a) s = 2 * s.regs r + 4 * s.regs a + 3 := by
  show 2 * s.regs r + 1 + (4 * Function.update s.regs r 0 a + 2) = _
  rw [Function.update_of_ne (Ne.symm h)]
  omega

theorem eval_setC (r : R) (c : ℕ) (s : St R Q) :
    eval (setC r c) s = { s with regs := Function.update s.regs r c } := by
  refine St.eq_of (fun x => ?_) (fun _ => rfl) rfl rfl
  rcases eq_or_ne x r with rfl | hx
  · simp [setC, eval]
  · simp [setC, eval, hx]

theorem cost_setC (r : R) (c : ℕ) (s : St R Q) : cost (setC r c) s = 2 * s.regs r + 2 := rfl

theorem eval_minus {r a b : R} (ha : r ≠ a) (hb : r ≠ b) (s : St R Q) :
    eval (minus r a b) s =
      { s with regs := Function.update s.regs r (s.regs a - s.regs b) } := by
  rw [show eval (minus r a b) s = eval (.sub r b) (eval (mov r a) s) from rfl, eval_mov ha]
  refine St.eq_of (fun x => ?_) (fun _ => rfl) rfl rfl
  rcases eq_or_ne x r with rfl | hx
  · simp [eval, Ne.symm hb]
  · simp [eval, hx]

theorem cost_minus (r a b : R) (s : St R Q) {M : ℕ} (hr : s.regs r ≤ M) (ha : s.regs a ≤ M)
    (hb : s.regs b ≤ M) : cost (minus r a b) s ≤ 10 * M + 5 := by
  have h1 := cost_mov r a s hr ha
  show cost (mov r a) s + (4 * (eval (mov r a) s).regs b + 2) ≤ _
  have h2 : (eval (mov r a) s).regs b ≤ M := by
    show (eval (.add r a) (eval (.clr r) s)).regs b ≤ M
    simp only [eval, Function.update_apply]
    split_ifs <;> omega
  omega

theorem times_step {r a c : R} (hra : r ≠ a) (hcr : c ≠ r) (hca : c ≠ a) (s : St R Q)
    (k j : ℕ) :
    eval (.add r a) ({ s with
        regs := Function.update (Function.update (Function.update s.regs c (k + 1)) r
          (j * s.regs a)) c k } : St R Q) =
      { s with
        regs := Function.update (Function.update s.regs c k) r ((j + 1) * s.regs a) } := by
  have hm : (j + 1) * s.regs a = j * s.regs a + s.regs a := by ring
  refine St.eq_of (fun x => ?_) (fun _ => rfl) rfl rfl
  upd_fin

theorem times_loop {r a c : R} (hra : r ≠ a) (hcr : c ≠ r) (hca : c ≠ a) (s : St R Q)
    (n : ℕ) :
    repSem (eval (.add r a)) c n
        { s with regs := Function.update (Function.update s.regs c n) r 0 } =
      { s with regs := Function.update (Function.update s.regs c 0) r (n * s.regs a) } ∧
    repCost (eval (.add r a)) (cost (.add r a)) c n
        { s with regs := Function.update (Function.update s.regs c n) r 0 } ≤
      n * (4 * s.regs a + 3) + 1 := by
  let I : ℕ → St R Q → Prop := fun k st => ∃ j, j + k = n ∧
    st = { s with
      regs := Function.update (Function.update s.regs c k) r (j * s.regs a) }
  have hI : I n { s with regs := Function.update (Function.update s.regs c n) r 0 } :=
    ⟨0, by omega, by simp⟩
  have step : ∀ k st, I (k + 1) st →
      I k (eval (.add r a) { st with regs := Function.update st.regs c k }) ∧
        cost (.add r a) { st with regs := Function.update st.regs c k } ≤
          4 * s.regs a + 2 := by
    rintro k st ⟨j, hj, rfl⟩
    refine ⟨⟨j + 1, by omega, times_step hra hcr hca s k j⟩, ?_⟩
    simp [cost, Ne.symm hca, Ne.symm hra]
  refine ⟨?_, repCost_le _ _ c I _ step n _ hI⟩
  obtain ⟨j, hj, h⟩ := repSem_induct _ c I (fun k st h => (step k st h).1) n _ hI
  rw [h]
  obtain rfl : j = n := by omega
  rfl

theorem eval_times {r a b c : R} (hcb : c ≠ b) (hra : r ≠ a) (hcr : c ≠ r) (hca : c ≠ a)
    (s : St R Q) :
    eval (times r a b c) s =
      { s with
        regs := Function.update (Function.update s.regs c 0) r (s.regs a * s.regs b) } := by
  have h0 : eval (.clr r) (eval (mov c b) s) =
      { s with regs := Function.update (Function.update s.regs c (s.regs b)) r 0 } := by
    rw [eval_mov hcb]
    rfl
  rw [times, eval_seq, eval_seq, h0, eval_rep]
  have e : (({ s with regs := Function.update (Function.update s.regs c (s.regs b)) r 0 } :
      St R Q).regs c) = s.regs b := by
    simp [hcr]
  rw [e, (times_loop hra hcr hca s (s.regs b)).1, Nat.mul_comm]

theorem cost_times {r a b c : R} (hcb : c ≠ b) (hra : r ≠ a) (hcr : c ≠ r) (hca : c ≠ a)
    (s : St R Q) {M : ℕ} (hr : s.regs r ≤ M) (ha : s.regs a ≤ M) (hb : s.regs b ≤ M)
    (hc : s.regs c ≤ M) : cost (times r a b c) s ≤ 6 * (M + 1) ^ 2 := by
  have h1 := cost_mov c b s hc hb
  have h0 : eval (.clr r) (eval (mov c b) s) =
      { s with regs := Function.update (Function.update s.regs c (s.regs b)) r 0 } := by
    rw [eval_mov hcb]
    rfl
  have h2 : cost (.clr r) (eval (mov c b) s) ≤ 2 * M + 1 := by
    rw [eval_mov hcb, cost_clr]
    simp only [Function.update_apply, Ne.symm hcr, ↓reduceIte]
    omega
  rw [times, cost_seq, cost_seq, h0, cost_rep]
  have e : (({ s with regs := Function.update (Function.update s.regs c (s.regs b)) r 0 } :
      St R Q).regs c) = s.regs b := by
    simp [hcr]
  rw [e]
  have h3 := (times_loop hra hcr hca s (s.regs b)).2
  have h4 : s.regs b * (4 * s.regs a + 3) ≤ M * (4 * M + 3) :=
    Nat.mul_le_mul hb (by omega)
  nlinarith

theorem eval_cmpLe {r a b t : R} (hta : t ≠ a) (htb : t ≠ b) (hrt : r ≠ t) (v₁ v₀ : ℕ)
    (s : St R Q) :
    eval (cmpLe r a b t v₁ v₀) s =
      { s with
        regs := Function.update (Function.update s.regs r
          (if s.regs a ≤ s.regs b then v₁ else v₀)) t 0 } := by
  rw [cmpLe, eval_seq, eval_seq, eval_minus hta htb, eval_ifZ]
  by_cases hab : s.regs a ≤ s.regs b
  · rw [ite_eq_left (by simp only [Function.update_self]; omega), eval_setC]
    refine St.eq_of (fun x => ?_) (fun _ => rfl) rfl rfl
    upd_fin
  · rw [ite_eq_right (by simp only [Function.update_self]; omega), eval_setC]
    refine St.eq_of (fun x => ?_) (fun _ => rfl) rfl rfl
    upd_fin

theorem cost_cmpLe {r a b t : R} (hta : t ≠ a) (htb : t ≠ b) (hrt : r ≠ t) (v₁ v₀ : ℕ)
    (s : St R Q) {M : ℕ} (hr : s.regs r ≤ M) (ha : s.regs a ≤ M) (hb : s.regs b ≤ M)
    (ht : s.regs t ≤ M) : cost (cmpLe r a b t v₁ v₀ : Cmd R Q) s ≤ 16 * (M + 1) := by
  have h1 := cost_minus t a b s ht ha hb
  rw [cmpLe, cost_seq, cost_seq, eval_minus hta htb, cost_ifZ, eval_ifZ]
  split_ifs <;> rw [cost_setC, eval_setC, cost_clr] <;> upd_fin

theorem eval_cmpEq {r a b t : R} (hta : t ≠ a) (htb : t ≠ b) (hrt : r ≠ t) (v₁ v₀ : ℕ)
    (s : St R Q) :
    eval (cmpEq r a b t v₁ v₀) s =
      { s with
        regs := Function.update (Function.update s.regs r
          (if s.regs a = s.regs b then v₁ else v₀)) t 0 } := by
  rw [cmpEq, eval_seq, eval_seq, eval_minus hta htb, eval_ifZ]
  by_cases hab : s.regs a ≤ s.regs b
  · rw [ite_eq_left (by simp only [Function.update_self]; omega), eval_cmpLe htb hta hrt]
    refine St.eq_of (fun x => ?_) (fun _ => rfl) rfl rfl
    upd_fin
  · rw [ite_eq_right (by simp only [Function.update_self]; omega), eval_setC]
    refine St.eq_of (fun x => ?_) (fun _ => rfl) rfl rfl
    upd_fin

theorem cost_cmpEq {r a b t : R} (hta : t ≠ a) (htb : t ≠ b) (hrt : r ≠ t) (v₁ v₀ : ℕ)
    (s : St R Q) {M : ℕ} (hr : s.regs r ≤ M) (ha : s.regs a ≤ M) (hb : s.regs b ≤ M)
    (ht : s.regs t ≤ M) : cost (cmpEq r a b t v₁ v₀ : Cmd R Q) s ≤ 32 * (M + 1) := by
  have h1 := cost_minus t a b s ht ha hb
  rw [cmpEq, cost_seq, cost_seq, eval_minus hta htb, cost_ifZ, eval_ifZ]
  split_ifs with h0
  · have h2 := cost_cmpLe htb hta hrt v₁ v₀
      ({ s with regs := Function.update s.regs t (s.regs a - s.regs b) } : St R Q) (M := M)
      (by simp [hrt, hr])
      (by simp [Ne.symm htb, hb])
      (by simp [Ne.symm hta, ha]) (by simp at h0 ⊢; omega)
    rw [eval_cmpLe htb hta hrt, cost_clr]
    simp only [Function.update_self]
    omega
  · rw [cost_setC, eval_setC, cost_clr]
    upd_fin

end Arith

section ListDefs

variable {R Q : Type}

def setL (q q' : Q) : Cmd R Q := .seq (.wipe q') (.copy q q')

def revL (q q' t : Q) (a : R) : Cmd R Q :=
  .seq (setL q t) (.seq (.wipe q') (.seq (rev t q' a) (.clr a)))

def getL (r : R) (q : Q) (i c : R) (t : Q) : Cmd R Q :=
  .seq (setL q t) (.seq (mov c i) (.seq (.rep c (.pop r t)) (.seq (.pop r t) (.wipe t))))

def emitL (q t : Q) : Cmd R Q := .seq (setL q t) (.outL t)

theorem WF_setL {q q' : Q} (h : q ≠ q') : WF (setL q q' : Cmd R Q) := by
  simp [setL, WF, h]

theorem WF_getL {r i c : R} {q t : Q} (hqt : q ≠ t) (hci : c ≠ i) (hcr : c ≠ r) :
    WF (getL r q i c t : Cmd R Q) := by
  simp [getL, setL, mov, WF, touches, hqt, hci, Ne.symm hcr]

theorem WF_emitL {q t : Q} (h : q ≠ t) : WF (emitL q t : Cmd R Q) := by
  simp [emitL, setL, WF, h]

end ListDefs

theorem tail_drop' : ∀ (l : List ℕ) (n : ℕ), (l.drop n).tail = l.drop (n + 1)
  | [], _ => by simp
  | _ :: _, 0 => by simp
  | _ :: l, n + 1 => by simp [tail_drop' l n]

theorem headD_drop : ∀ (l : List ℕ) (n : ℕ), (l.drop n).headD 0 = l.getD n 0
  | [], _ => by simp
  | _ :: _, 0 => by simp
  | _ :: l, n + 1 => by simp

theorem headD_drop_le {M : ℕ} (l : List ℕ) (n : ℕ) (h : ∀ m ∈ l, m ≤ M) :
    (l.drop n).headD 0 ≤ M := by
  cases hd : l.drop n with
  | nil => simp
  | cons m l' =>
      have : m ∈ l.drop n := by simp [hd]
      simpa using h m (List.mem_of_mem_drop this)

theorem encNats_length_drop_le : ∀ (l : List ℕ) (n : ℕ),
    (encNats (l.drop n)).length ≤ (encNats l).length
  | [], _ => by simp
  | _ :: _, 0 => by simp
  | m :: l, n + 1 => by
      have := encNats_length_drop_le l n
      rw [List.drop_succ_cons, encNats_cons]
      simp only [u, List.length_append, List.length_replicate, List.length_cons]
      omega

theorem le_of_encNats_length_le {M : ℕ} {l : List ℕ} (h : (encNats l).length ≤ M) :
    ∀ n ∈ l, n ≤ M := fun _ hn => le_trans (le_encNats_length hn) h

section Lists

variable {R Q : Type} [DecidableEq R] [DecidableEq Q]

theorem eval_setL {q q' : Q} (h : q ≠ q') (s : St R Q) :
    eval (setL q q') s = { s with lists := Function.update s.lists q' (s.lists q) } := by
  rw [setL, eval_seq]
  refine St.eq_of (fun _ => rfl) (fun x => ?_) rfl rfl
  upd_fin

theorem cost_setL {q q' : Q} (h : q ≠ q') (s : St R Q) :
    cost (setL q q') s =
      2 * (encNats (s.lists q')).length + 4 * (encNats (s.lists q)).length + 3 := by
  rw [setL, cost_seq]
  upd_fin

theorem eval_revL {q q' t : Q} (hqt : q ≠ t) (htq : t ≠ q') (a : R) (s : St R Q) :
    eval (revL q q' t a) s =
      { s with
        regs := Function.update s.regs a 0
        lists := Function.update (Function.update s.lists t []) q' (s.lists q).reverse } := by
  rw [revL, eval_seq, eval_seq, eval_seq, eval_setL hqt,
    eval_rev htq a (s.lists q) _ (by simp [eval, htq])]
  refine St.eq_of (fun x => ?_) (fun x => ?_) rfl rfl <;> upd_fin

theorem cost_revL {q q' t : Q} (hqt : q ≠ t) (htq : t ≠ q') (a : R) (s : St R Q) {M : ℕ}
    (ha : s.regs a ≤ M) (hq : (encNats (s.lists q)).length ≤ M)
    (hq' : (encNats (s.lists q')).length ≤ M) (ht : (encNats (s.lists t)).length ≤ M) :
    cost (revL q q' t a) s ≤ 8 * (M + 1) ^ 2 := by
  have hl := le_of_encNats_length_le hq
  have hlen := le_trans (length_le_encNats_length (s.lists q)) hq
  rw [revL, cost_seq, cost_seq, cost_seq, cost_setL hqt, eval_setL hqt, cost_clr]
  set S₂ : St R Q := eval (.wipe q')
    ({ s with lists := Function.update s.lists t (s.lists q) } : St R Q) with hS₂
  have hS : S₂.lists t = s.lists q := by simp [hS₂, eval, htq]
  have hwipe : cost (.wipe q') ({ s with lists := Function.update s.lists t (s.lists q) } :
      St R Q) ≤ 2 * M + 1 := by
    show 2 * (encNats (Function.update s.lists t (s.lists q) q')).length + 1 ≤ _
    rw [Function.update_of_ne (Ne.symm htq)]
    omega
  have hE := eachCost_rev_le q' t a M (s.lists q) S₂ (by simp [hS₂, eval, ha]) hl
  have hcr : cost (rev t q' a) S₂ ≤ (s.lists q).length * (8 * M + 6) + 1 := by
    rw [rev, cost_each, hS]
    exact hE
  have hR : (eval (rev t q' a) S₂).regs a ≤ M := by
    rw [eval_rev htq a (s.lists q) S₂ hS]
    simp only [Function.update_self]
    exact getLastD_le _ _ (by simp [hS₂, eval, ha]) hl
  have hM : (s.lists q).length * (8 * M + 6) ≤ M * (8 * M + 6) := Nat.mul_le_mul_right _ hlen
  nlinarith

theorem getL_loop {r c : R} {t : Q} (hcr : c ≠ r) (s : St R Q) (L : List ℕ) (n M : ℕ)
    (hr : s.regs r ≤ M) (hL : ∀ m ∈ L, m ≤ M) :
    (∃ v, repSem (eval (.pop r t)) c n
        { s with
          regs := Function.update s.regs c n
          lists := Function.update s.lists t L } =
      { s with
        regs := Function.update (Function.update s.regs c 0) r v
        lists := Function.update s.lists t (L.drop n) } ∧ v ≤ M) ∧
    repCost (eval (.pop r t)) (cost (.pop r t)) c n
        { s with
          regs := Function.update s.regs c n
          lists := Function.update s.lists t L } ≤ n * (4 * M + 3) + 1 := by
  let I : ℕ → St R Q → Prop := fun k st => ∃ j v, j + k = n ∧ v ≤ M ∧
    st = { s with
      regs := Function.update (Function.update s.regs c k) r v
      lists := Function.update s.lists t (L.drop j) }
  have hI : I n { s with
      regs := Function.update s.regs c n
      lists := Function.update s.lists t L } := by
    refine ⟨0, s.regs r, by omega, hr, ?_⟩
    refine St.eq_of (fun x => ?_) (fun x => ?_) rfl rfl <;> upd_fin
  have step : ∀ k st, I (k + 1) st →
      I k (eval (.pop r t) { st with regs := Function.update st.regs c k }) ∧
        cost (.pop r t) { st with regs := Function.update st.regs c k } ≤ 4 * M + 2 := by
    rintro k st ⟨j, v, hj, hv, rfl⟩
    have hh := headD_drop_le L j hL
    have e := tail_drop' L j
    refine ⟨⟨j + 1, (L.drop j).headD 0, by omega, hh, ?_⟩, ?_⟩
    · refine St.eq_of (fun x => ?_) (fun x => ?_) rfl rfl <;> upd_fin
    · upd_fin
  have hc := repCost_le _ _ c I _ step n _ hI
  refine ⟨?_, hc⟩
  obtain ⟨j, v, hj, hv, h⟩ := repSem_induct _ c I (fun k st h => (step k st h).1) n _ hI
  obtain rfl : j = n := by omega
  exact ⟨v, h, hv⟩

theorem eval_getL {r i c : R} {q t : Q} (hqt : q ≠ t) (hci : c ≠ i) (hcr : c ≠ r)
    (s : St R Q) :
    eval (getL r q i c t) s =
      { s with
        regs := Function.update (Function.update s.regs c 0) r ((s.lists q).getD (s.regs i) 0)
        lists := Function.update s.lists t [] } := by
  have h0 : eval (mov c i) (eval (setL q t) s) =
      { s with
        regs := Function.update s.regs c (s.regs i)
        lists := Function.update s.lists t (s.lists q) } := by
    rw [eval_setL hqt, eval_mov hci]
  rw [getL, eval_seq, eval_seq, eval_seq, eval_seq, h0, eval_rep]
  have e : (({ s with
      regs := Function.update s.regs c (s.regs i)
      lists := Function.update s.lists t (s.lists q) } : St R Q).regs c) = s.regs i := by
    simp
  rw [e]
  obtain ⟨v, h, -⟩ := (getL_loop hcr s (s.lists q) (s.regs i) (s.regs r + (s.lists q).sum)
    (by omega) (fun m hm => le_trans (List.le_sum_of_mem hm) (by omega))).1
  rw [h]
  have e2 := headD_drop (s.lists q) (s.regs i)
  refine St.eq_of (fun x => ?_) (fun x => ?_) rfl rfl <;> upd_fin

theorem cost_getL {r i c : R} {q t : Q} (hqt : q ≠ t) (hci : c ≠ i) (hcr : c ≠ r)
    (s : St R Q) {M : ℕ} (hr : s.regs r ≤ M) (hi : s.regs i ≤ M) (hc : s.regs c ≤ M)
    (hq : (encNats (s.lists q)).length ≤ M) (ht : (encNats (s.lists t)).length ≤ M) :
    cost (getL r q i c t) s ≤ 16 * (M + 1) ^ 2 := by
  have hl := le_of_encNats_length_le hq
  have h0 : eval (mov c i) (eval (setL q t) s) =
      { s with
        regs := Function.update s.regs c (s.regs i)
        lists := Function.update s.lists t (s.lists q) } := by
    rw [eval_setL hqt, eval_mov hci]
  have h1 : cost (mov c i) (eval (setL q t) s) ≤ 6 * M + 3 := by
    rw [eval_setL hqt]
    exact cost_mov c i _ hc hi
  rw [getL, cost_seq, cost_seq, cost_seq, cost_seq, cost_setL hqt, h0, cost_rep, eval_rep]
  have e : (({ s with
      regs := Function.update s.regs c (s.regs i)
      lists := Function.update s.lists t (s.lists q) } : St R Q).regs c) = s.regs i := by
    simp
  rw [e]
  obtain ⟨⟨v, h, hv⟩, h3⟩ := getL_loop hcr s (s.lists q) (s.regs i) M hr hl
  rw [h]
  have hh := headD_drop_le (s.lists q) (s.regs i) hl
  have hd := encNats_length_drop_le (s.lists q) (s.regs i + 1)
  have e3 := tail_drop' (s.lists q) (s.regs i)
  have h4 : s.regs i * (4 * M + 3) ≤ M * (4 * M + 3) := Nat.mul_le_mul_right _ hi
  have h5 : cost (.pop r t) ({ s with
      regs := Function.update (Function.update s.regs c 0) r v
      lists := Function.update s.lists t ((s.lists q).drop (s.regs i)) } : St R Q) ≤
        4 * M + 2 := by
    upd_fin
  have h6 : cost (.wipe t) (eval (.pop r t) ({ s with
      regs := Function.update (Function.update s.regs c 0) r v
      lists := Function.update s.lists t ((s.lists q).drop (s.regs i)) } : St R Q)) ≤
        2 * M + 1 := by
    upd_fin
  nlinarith

theorem eval_emitL {q t : Q} (h : q ≠ t) (s : St R Q) :
    eval (emitL q t) s =
      { s with
        outr := (encNats (s.lists q)).reverse ++ s.outr
        lists := Function.update s.lists t [] } := by
  rw [emitL, eval_seq, eval_setL h]
  refine St.eq_of (fun _ => rfl) (fun x => ?_) rfl ?_ <;> upd_fin

theorem cost_emitL {q t : Q} (h : q ≠ t) (s : St R Q) :
    cost (emitL q t) s =
      2 * (encNats (s.lists t)).length + 6 * (encNats (s.lists q)).length + 4 := by
  rw [emitL, cost_seq, cost_setL h, eval_setL h]
  upd_fin

end Lists

end Cmd

end B0016.Poly
