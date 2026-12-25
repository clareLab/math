module

public import B0015.Machines.Closure

@[expose] public section

namespace B0015.Poly

open B0015.Statements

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

theorem encNats_length_le {M : ℕ} : ∀ {l : List ℕ}, (∀ n ∈ l, n ≤ M) →
    (encNats l).length ≤ l.length * (M + 1)
  | [], _ => by simp [encNats_nil]
  | n :: l, h => by
      have ih := encNats_length_le (l := l) (fun m hm => h m (by simp [hm]))
      have hn := h n (by simp)
      rw [encNats_cons]
      simp only [u, List.length_append, List.length_replicate, List.length_cons]
      nlinarith

theorem wrapCost_bound {R Q : Type} [DecidableEq R] [DecidableEq Q] [Fintype R] [Fintype Q]
    (s : St R Q) (M : ℕ) (hr : ∀ r, s.regs r ≤ M)
    (hq : ∀ q, (encNats (s.lists q)).length ≤ M) :
    Cmd.wrapCost s ≤ 2 * s.inp.length + 2 * s.outr.length +
      (Fintype.card R + Fintype.card Q) * (2 * M + 1) + 3 := by
  have h1 : ((Finset.univ : Finset R).toList.map fun r => 2 * s.regs r + 1).sum ≤
      Fintype.card R * (2 * M + 1) := by
    have := List.sum_le_length_nsmul
      ((Finset.univ : Finset R).toList.map fun r => 2 * s.regs r + 1) (2 * M + 1)
      (by
        intro x hx
        obtain ⟨r, -, rfl⟩ := List.mem_map.1 hx
        have := hr r
        omega)
    simpa [Finset.length_toList] using this
  have h2 : ((Finset.univ : Finset Q).toList.map fun q =>
      2 * (encNats (s.lists q)).length + 1).sum ≤ Fintype.card Q * (2 * M + 1) := by
    have := List.sum_le_length_nsmul
      ((Finset.univ : Finset Q).toList.map fun q => 2 * (encNats (s.lists q)).length + 1)
      (2 * M + 1)
      (by
        intro x hx
        obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
        have := hq q
        omega)
    simpa [Finset.length_toList] using this
  unfold Cmd.wrapCost
  rw [add_mul]
  omega

macro "update_fin" : tactic =>
  `(tactic| ((try simp only [B0015.Poly.Cmd.eval, B0015.Poly.Cmd.cost, Function.update_apply]) <;>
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

omit [DecidableEq R] [DecidableEq Q] in
theorem bitSem_induct (f₀ f₁ : St R Q → St R Q) (I : List Bool → St R Q → Prop)
    (h : ∀ b bs s, I (b :: bs) s → I bs ((if b then f₁ else f₀) { s with inp := bs })) :
    ∀ l s, I l s → I [] (bitSem f₀ f₁ l s)
  | [], _, hs => hs
  | b :: bs, s, hs => bitSem_induct f₀ f₁ I h bs _ (h b bs s hs)

omit [DecidableEq R] [DecidableEq Q] in
theorem bitCost_bound (f₀ f₁ : St R Q → St R Q) (g₀ g₁ : St R Q → ℕ)
    (I : List Bool → St R Q → Prop) (B : ℕ)
    (h : ∀ b bs s, I (b :: bs) s → I bs ((if b then f₁ else f₀) { s with inp := bs }) ∧
      (if b then g₁ else g₀) { s with inp := bs } ≤ B) :
    ∀ l s, I l s → bitCost f₀ f₁ g₀ g₁ l s ≤ l.length * (B + 2) + 1
  | [], _, _ => by simp [bitCost]
  | b :: bs, s, hs => by
      obtain ⟨h1, h2⟩ := h b bs s hs
      have ih := bitCost_bound f₀ f₁ g₀ g₁ I B h bs _ h1
      have e : (bs.length + 1) * (B + 2) = bs.length * (B + 2) + (B + 2) := by ring
      simp only [bitCost, List.length_cons]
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

def halveStep (r m : R) : Cmd R Q := .ifZ m (.addC m 1) (.seq (.subC m 1) (.addC r 1))

def halve (r m a c : R) : Cmd R Q :=
  .seq (mov c a) (.seq (.clr r) (.seq (.clr m) (.rep c (halveStep r m))))

def double (r t : R) : Cmd R Q := .seq (mov t r) (.add r t)

def pow2 (r a c t : R) : Cmd R Q :=
  .seq (mov c a) (.seq (setC r 1) (.seq (.rep c (double r t)) (.clr t)))

def loopN (c n : R) (b : Cmd R Q) : Cmd R Q := .seq (mov c n) (.rep c b)

theorem WF_mov {r a : R} (h : r ≠ a) : WF (mov r a : Cmd R Q) := by
  simp [mov, WF, h]

theorem WF_setC (r : R) (c : ℕ) : WF (setC r c : Cmd R Q) := by
  simp [setC, WF]

theorem WF_plus {r a b : R} (ha : r ≠ a) (hb : r ≠ b) : WF (plus r a b : Cmd R Q) := by
  simp [plus, mov, WF, ha, hb]

theorem WF_minus {r a b : R} (ha : r ≠ a) (hb : r ≠ b) : WF (minus r a b : Cmd R Q) := by
  simp [minus, mov, WF, ha, hb]

theorem WF_times {r a b c : R} (hcb : c ≠ b) (hra : r ≠ a) (hcr : c ≠ r) (hca : c ≠ a) :
    WF (times r a b c : Cmd R Q) := by
  simp [times, mov, WF, touches, hcb, hra, Ne.symm hcr, Ne.symm hca]

theorem WF_cmpLe {r a b t : R} (hta : t ≠ a) (htb : t ≠ b) (v₁ v₀ : ℕ) :
    WF (cmpLe r a b t v₁ v₀ : Cmd R Q) := by
  simp [cmpLe, minus, setC, mov, WF, hta, htb]

theorem WF_cmpEq {r a b t : R} (hta : t ≠ a) (htb : t ≠ b) (v₁ v₀ : ℕ) :
    WF (cmpEq r a b t v₁ v₀ : Cmd R Q) := by
  simp [cmpEq, cmpLe, minus, setC, mov, WF, hta, htb]

theorem WF_halve {r m a c : R} (hca : c ≠ a) (hcr : c ≠ r) (hcm : c ≠ m) :
    WF (halve r m a c : Cmd R Q) := by
  simp [halve, halveStep, mov, WF, touches, hca, Ne.symm hcr, Ne.symm hcm]

theorem WF_pow2 {r a c t : R} (hca : c ≠ a) (hcr : c ≠ r) (hct : c ≠ t) (hrt : r ≠ t) :
    WF (pow2 r a c t : Cmd R Q) := by
  simp [pow2, double, setC, mov, WF, touches, hca, Ne.symm hcr, Ne.symm hct, hrt,
    Ne.symm hrt]

theorem WF_loopN {c n : R} {b : Cmd R Q} (hcn : c ≠ n) (hb : WF b) (hc : ¬ touches c b) :
    WF (loopN c n b) := by
  simp [loopN, mov, WF, hcn, hb, hc]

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

theorem eval_plus {r a b : R} (ha : r ≠ a) (hb : r ≠ b) (s : St R Q) :
    eval (plus r a b) s =
      { s with regs := Function.update s.regs r (s.regs a + s.regs b) } := by
  rw [show eval (plus r a b) s = eval (.add r b) (eval (mov r a) s) from rfl, eval_mov ha]
  refine St.eq_of (fun x => ?_) (fun _ => rfl) rfl rfl
  rcases eq_or_ne x r with rfl | hx
  · simp [eval, Ne.symm hb]
  · simp [eval, hx]

theorem cost_plus (r a b : R) (s : St R Q) {M : ℕ} (hr : s.regs r ≤ M) (ha : s.regs a ≤ M)
    (hb : s.regs b ≤ M) : cost (plus r a b) s ≤ 10 * M + 5 := by
  have h1 := cost_mov r a s hr ha
  show cost (mov r a) s + (4 * (eval (mov r a) s).regs b + 2) ≤ _
  have h2 : (eval (mov r a) s).regs b ≤ M := by
    show (eval (.add r a) (eval (.clr r) s)).regs b ≤ M
    simp only [eval, Function.update_apply]
    split_ifs <;> omega
  omega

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
  update_fin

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
    update_fin
  · rw [ite_eq_right (by simp only [Function.update_self]; omega), eval_setC]
    refine St.eq_of (fun x => ?_) (fun _ => rfl) rfl rfl
    update_fin

theorem cost_cmpLe {r a b t : R} (hta : t ≠ a) (htb : t ≠ b) (hrt : r ≠ t) (v₁ v₀ : ℕ)
    (s : St R Q) {M : ℕ} (hr : s.regs r ≤ M) (ha : s.regs a ≤ M) (hb : s.regs b ≤ M)
    (ht : s.regs t ≤ M) : cost (cmpLe r a b t v₁ v₀ : Cmd R Q) s ≤ 16 * (M + 1) := by
  have h1 := cost_minus t a b s ht ha hb
  rw [cmpLe, cost_seq, cost_seq, eval_minus hta htb, cost_ifZ, eval_ifZ]
  split_ifs <;> rw [cost_setC, eval_setC, cost_clr] <;> update_fin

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
    update_fin
  · rw [ite_eq_right (by simp only [Function.update_self]; omega), eval_setC]
    refine St.eq_of (fun x => ?_) (fun _ => rfl) rfl rfl
    update_fin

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
    update_fin

theorem halve_step {r m c : R} (hrm : r ≠ m) (hcr : c ≠ r) (hcm : c ≠ m) (s : St R Q)
    (k j : ℕ) :
    eval (halveStep r m) ({ s with
        regs := Function.update (Function.update (Function.update (Function.update s.regs c
          (k + 1)) r (j / 2)) m (j % 2)) c k } : St R Q) =
      { s with
        regs := Function.update (Function.update (Function.update s.regs c k) r
          ((j + 1) / 2)) m ((j + 1) % 2) } := by
  rw [halveStep, eval_ifZ]
  have hm : (Function.update (Function.update (Function.update (Function.update s.regs c
      (k + 1)) r (j / 2)) m (j % 2)) c k) m = j % 2 := by
    simp [Ne.symm hcm]
  simp only [hm]
  split_ifs with h0
  · refine St.eq_of (fun x => ?_) (fun _ => rfl) rfl rfl
    update_fin
  · refine St.eq_of (fun x => ?_) (fun _ => rfl) rfl rfl
    update_fin

theorem halve_loop {r m c : R} (hrm : r ≠ m) (hcr : c ≠ r) (hcm : c ≠ m) (s : St R Q)
    (n : ℕ) :
    repSem (eval (halveStep r m)) c n
        { s with
          regs := Function.update (Function.update (Function.update s.regs c n) r 0) m 0 } =
      { s with
        regs := Function.update (Function.update (Function.update s.regs c 0) r
          (n / 2)) m (n % 2) } ∧
    repCost (eval (halveStep r m)) (cost (halveStep r m)) c n
        { s with
          regs := Function.update (Function.update (Function.update s.regs c n) r 0) m 0 } ≤
      4 * n + 1 := by
  let I : ℕ → St R Q → Prop := fun k st => ∃ j, j + k = n ∧
    st = { s with
      regs := Function.update (Function.update (Function.update s.regs c k) r
        (j / 2)) m (j % 2) }
  have hI : I n { s with
      regs := Function.update (Function.update (Function.update s.regs c n) r 0) m 0 } :=
    ⟨0, by omega, by simp⟩
  have step : ∀ k st, I (k + 1) st →
      I k (eval (halveStep r m) { st with regs := Function.update st.regs c k }) ∧
        cost (halveStep r m) { st with regs := Function.update st.regs c k } ≤ 3 := by
    rintro k st ⟨j, hj, rfl⟩
    refine ⟨⟨j + 1, by omega, halve_step hrm hcr hcm s k j⟩, ?_⟩
    rw [halveStep, cost_ifZ]
    split_ifs <;> simp [cost]
  have hc := repCost_le _ _ c I _ step n _ hI
  refine ⟨?_, by omega⟩
  obtain ⟨j, hj, h⟩ := repSem_induct _ c I (fun k st h => (step k st h).1) n _ hI
  rw [h]
  obtain rfl : j = n := by omega
  rfl

theorem eval_halve {r m a c : R} (hca : c ≠ a) (hrm : r ≠ m) (hcr : c ≠ r) (hcm : c ≠ m)
    (s : St R Q) :
    eval (halve r m a c) s =
      { s with
        regs := Function.update (Function.update (Function.update s.regs c 0) r
          (s.regs a / 2)) m (s.regs a % 2) } := by
  have h0 : eval (.clr m) (eval (.clr r) (eval (mov c a) s)) =
      { s with
        regs := Function.update (Function.update (Function.update s.regs c (s.regs a))
          r 0) m 0 } := by
    rw [eval_mov hca]
    rfl
  rw [halve, eval_seq, eval_seq, eval_seq, h0, eval_rep]
  have e : (({ s with
      regs := Function.update (Function.update (Function.update s.regs c
        (s.regs a)) r 0) m 0 } : St R Q).regs c) = s.regs a := by
    simp [hcr, hcm]
  rw [e, (halve_loop hrm hcr hcm s (s.regs a)).1]

theorem cost_halve {r m a c : R} (hca : c ≠ a) (hrm : r ≠ m) (hcr : c ≠ r) (hcm : c ≠ m)
    (s : St R Q) {M : ℕ} (hr : s.regs r ≤ M) (hm : s.regs m ≤ M) (ha : s.regs a ≤ M)
    (hc : s.regs c ≤ M) : cost (halve r m a c) s ≤ 16 * (M + 1) := by
  have h1 := cost_mov c a s hc ha
  have h0 : eval (.clr m) (eval (.clr r) (eval (mov c a) s)) =
      { s with
        regs := Function.update (Function.update (Function.update s.regs c (s.regs a))
          r 0) m 0 } := by
    rw [eval_mov hca]
    rfl
  rw [halve, cost_seq, cost_seq, cost_seq, h0, cost_rep, cost_clr, cost_clr, eval_mov hca]
  have e : (({ s with
      regs := Function.update (Function.update (Function.update s.regs c
        (s.regs a)) r 0) m 0 } : St R Q).regs c) = s.regs a := by
    simp [hcr, hcm]
  rw [e]
  have h3 := (halve_loop hrm hcr hcm s (s.regs a)).2
  update_fin

theorem pow2_step {r c t : R} (hcr : c ≠ r) (hct : c ≠ t) (hrt : r ≠ t) (s : St R Q)
    (k j v : ℕ) :
    eval (double r t) ({ s with
        regs := Function.update (Function.update (Function.update
          (Function.update s.regs t v) c (k + 1)) r (2 ^ j)) c k } : St R Q) =
      { s with
        regs := Function.update (Function.update (Function.update s.regs t (2 ^ j))
          c k) r (2 ^ (j + 1)) } := by
  have hp : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by ring
  rw [double, eval_seq, eval_mov (Ne.symm hrt)]
  refine St.eq_of (fun x => ?_) (fun _ => rfl) rfl rfl
  update_fin

theorem pow2_loop {r c t : R} (hcr : c ≠ r) (hct : c ≠ t) (hrt : r ≠ t) (s : St R Q)
    (n M : ℕ) (hM : s.regs t ≤ M) :
    (∃ v, repSem (eval (double r t)) c n
        { s with regs := Function.update (Function.update s.regs c n) r 1 } =
      { s with
        regs := Function.update (Function.update (Function.update s.regs t v) c 0) r
          (2 ^ n) } ∧ v ≤ M + 2 ^ n) ∧
    repCost (eval (double r t)) (cost (double r t)) c n
        { s with regs := Function.update (Function.update s.regs c n) r 1 } ≤
      n * (2 * M + 10 * 2 ^ n + 6) + 1 := by
  let I : ℕ → St R Q → Prop := fun k st => ∃ j v, j + k = n ∧ v ≤ M + 2 ^ n ∧
    st = { s with
      regs := Function.update (Function.update (Function.update s.regs t v) c k) r
        (2 ^ j) }
  have hI : I n { s with regs := Function.update (Function.update s.regs c n) r 1 } := by
    refine ⟨0, s.regs t, by omega, le_trans hM (Nat.le_add_right _ _), ?_⟩
    refine St.eq_of (fun x => ?_) (fun _ => rfl) rfl rfl
    update_fin
  have step : ∀ k st, I (k + 1) st →
      I k (eval (double r t) { st with regs := Function.update st.regs c k }) ∧
        cost (double r t) { st with regs := Function.update st.regs c k } ≤
          2 * M + 10 * 2 ^ n + 5 := by
    rintro k st ⟨j, v, hj, hv, rfl⟩
    have hjn : 2 ^ j ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    refine ⟨⟨j + 1, 2 ^ j, by omega, by omega, pow2_step hcr hct hrt s k j v⟩, ?_⟩
    rw [double, cost_seq, cost_mov_eq (Ne.symm hrt), eval_mov (Ne.symm hrt)]
    update_fin
  have hc := repCost_le _ _ c I _ step n _ hI
  refine ⟨?_, by
    have e : 2 * M + 10 * 2 ^ n + 5 + 1 = 2 * M + 10 * 2 ^ n + 6 := by omega
    rw [e] at hc
    exact hc⟩
  obtain ⟨j, v, hj, hv, h⟩ := repSem_induct _ c I (fun k st h => (step k st h).1) n _ hI
  obtain rfl : j = n := by omega
  exact ⟨v, h, hv⟩

theorem eval_pow2 {r a c t : R} (hca : c ≠ a) (hcr : c ≠ r) (hct : c ≠ t) (hrt : r ≠ t)
    (s : St R Q) :
    eval (pow2 r a c t) s =
      { s with
        regs := Function.update (Function.update (Function.update s.regs c 0) r
          (2 ^ s.regs a)) t 0 } := by
  have h0 : eval (setC r 1) (eval (mov c a) s) =
      { s with regs := Function.update (Function.update s.regs c (s.regs a)) r 1 } := by
    rw [eval_mov hca, eval_setC]
  rw [pow2, eval_seq, eval_seq, eval_seq, h0, eval_rep]
  have e : (({ s with regs := Function.update (Function.update s.regs c (s.regs a)) r 1 } :
      St R Q).regs c) = s.regs a := by
    simp [hcr]
  rw [e]
  obtain ⟨v, h, -⟩ := (pow2_loop hcr hct hrt s (s.regs a) (s.regs t) le_rfl).1
  rw [h]
  refine St.eq_of (fun x => ?_) (fun _ => rfl) rfl rfl
  update_fin

theorem cost_pow2 {r a c t : R} (hca : c ≠ a) (hcr : c ≠ r) (hct : c ≠ t) (hrt : r ≠ t)
    (s : St R Q) {M : ℕ} (hr : s.regs r ≤ M) (ha : s.regs a ≤ M) (hc : s.regs c ≤ M)
    (ht : s.regs t ≤ M) : cost (pow2 r a c t) s ≤ 16 * (M + 1) * (M + 2 ^ M + 1) := by
  have h1 := cost_mov c a s hc ha
  have h0 : eval (setC r 1) (eval (mov c a) s) =
      { s with regs := Function.update (Function.update s.regs c (s.regs a)) r 1 } := by
    rw [eval_mov hca, eval_setC]
  have h2 : cost (setC r 1) (eval (mov c a) s) ≤ 2 * M + 2 := by
    rw [eval_mov hca, cost_setC]
    simp only [Function.update_apply, Ne.symm hcr, ↓reduceIte]
    omega
  have ht' : (({ s with regs := Function.update s.regs c (s.regs a) } : St R Q).regs t) ≤ M := by
    simp [Ne.symm hct, ht]
  rw [pow2, cost_seq, cost_seq, cost_seq, h0, cost_rep]
  have e : (({ s with regs := Function.update (Function.update s.regs c (s.regs a)) r 1 } :
      St R Q).regs c) = s.regs a := by
    simp [hcr]
  rw [e, eval_rep, e]
  obtain ⟨⟨v, h, hv⟩, h3⟩ := pow2_loop hcr hct hrt s (s.regs a) M ht
  rw [h, cost_clr]
  have hP : 2 ^ s.regs a ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) ha
  have hP1 : 1 ≤ 2 ^ M := Nat.one_le_two_pow
  have h4 : s.regs a * (2 * M + 10 * 2 ^ s.regs a + 6) ≤ M * (2 * M + 10 * 2 ^ M + 6) :=
    Nat.mul_le_mul ha (by omega)
  have hvt : (Function.update (Function.update (Function.update s.regs t v) c 0) r
      (2 ^ s.regs a)) t = v := by
    simp [Ne.symm hct, Ne.symm hrt]
  simp only [hvt]
  nlinarith

theorem eval_loopN {c n : R} (h : c ≠ n) (b : Cmd R Q) (s : St R Q) :
    eval (loopN c n b) s =
      repSem (eval b) c (s.regs n) { s with regs := Function.update s.regs c (s.regs n) } := by
  rw [loopN, eval_seq, eval_mov h, eval_rep]
  simp

theorem cost_loopN {c n : R} (h : c ≠ n) (b : Cmd R Q) (s : St R Q) :
    cost (loopN c n b) s = 2 * s.regs c + 4 * s.regs n + 3 +
      repCost (eval b) (cost b) c (s.regs n)
        { s with regs := Function.update s.regs c (s.regs n) } := by
  rw [loopN, cost_seq, eval_mov h, cost_rep]
  have e : cost (mov c n) s = 2 * s.regs c + 1 + (4 * Function.update s.regs c 0 n + 2) := rfl
  rw [e, Function.update_of_ne (Ne.symm h)]
  simp only [Function.update_self]
  omega

end Arith

section ListDefs

variable {R Q : Type}

def setL (q q' : Q) : Cmd R Q := .seq (.wipe q') (.copy q q')

def catL (q q₁ q₂ : Q) : Cmd R Q := .seq (.wipe q) (.seq (.copy q₂ q) (.copy q₁ q))

def revL (q q' t : Q) (a : R) : Cmd R Q :=
  .seq (setL q t) (.seq (.wipe q') (.seq (rev t q' a) (.clr a)))

def loopL (r : R) (q t : Q) (b : Cmd R Q) : Cmd R Q := .seq (setL q t) (.each r t b)

def getL (r : R) (q : Q) (i c : R) (t : Q) : Cmd R Q :=
  .seq (setL q t) (.seq (mov c i) (.seq (.rep c (.pop r t)) (.seq (.pop r t) (.wipe t))))

def emitN (r : R) : Cmd R Q := .seq (.put r) (.emit [false])

def emitL (q t : Q) : Cmd R Q := .seq (setL q t) (.outL t)

def xorNats : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | x :: xs, ys => (if x = ys.headD 0 then 0 else 1) :: xorNats xs ys.tail

def xorStep (x y z w : R) (t₂ t₃ : Q) : Cmd R Q :=
  .seq (.pop y t₂) (.seq (cmpEq z x y w 0 1) (.push t₃ z))

def xorPre (q₁ q₂ t₁ t₂ t₃ : Q) : Cmd R Q := .seq (setL q₁ t₁) (.seq (setL q₂ t₂) (.wipe t₃))

def xorPost (q t₂ t₃ : Q) (x y z w : R) : Cmd R Q :=
  .seq (.wipe q) (.seq (rev t₃ q x) (.seq (.wipe t₂)
    (.seq (.clr x) (.seq (.clr y) (.seq (.clr z) (.clr w))))))

def xorL (q q₁ q₂ t₁ t₂ t₃ : Q) (x y z w : R) : Cmd R Q :=
  .seq (xorPre q₁ q₂ t₁ t₂ t₃) (.seq (.each x t₁ (xorStep x y z w t₂ t₃))
    (xorPost q t₂ t₃ x y z w))

theorem WF_setL {q q' : Q} (h : q ≠ q') : WF (setL q q' : Cmd R Q) := by
  simp [setL, WF, h]

theorem WF_catL {q q₁ q₂ : Q} (h₁ : q₁ ≠ q) (h₂ : q₂ ≠ q) : WF (catL q q₁ q₂ : Cmd R Q) := by
  simp [catL, WF, h₁, h₂]

theorem WF_revL {q q' t : Q} (hqt : q ≠ t) (htq : t ≠ q') (a : R) :
    WF (revL q q' t a : Cmd R Q) := by
  simp [revL, setL, rev, WF, touchesL, hqt, Ne.symm htq]

theorem WF_loopL {r : R} {q t : Q} {b : Cmd R Q} (h : q ≠ t) (hb : WF b)
    (ht : ¬ touchesL t b) : WF (loopL r q t b) := by
  simp [loopL, setL, WF, h, hb, ht]

theorem WF_getL {r i c : R} {q t : Q} (hqt : q ≠ t) (hci : c ≠ i) (hcr : c ≠ r) :
    WF (getL r q i c t : Cmd R Q) := by
  simp [getL, setL, mov, WF, touches, hqt, hci, Ne.symm hcr]

theorem WF_emitN (r : R) : WF (emitN r : Cmd R Q) := by
  simp [emitN, WF]

theorem WF_emitL {q t : Q} (h : q ≠ t) : WF (emitL q t : Cmd R Q) := by
  simp [emitL, setL, WF, h]

theorem WF_xorL {q q₁ q₂ t₁ t₂ t₃ : Q} {x y z w : R} (hq₁ : q₁ ≠ t₁) (hq₂ : q₂ ≠ t₂)
    (h₁₂ : t₁ ≠ t₂) (h₁₃ : t₁ ≠ t₃) (h₃ : t₃ ≠ q) (hwx : w ≠ x) (hwy : w ≠ y) :
    WF (xorL q q₁ q₂ t₁ t₂ t₃ x y z w : Cmd R Q) := by
  simp [xorL, xorPre, xorPost, xorStep, cmpEq, cmpLe, minus, mov, setC, setL, rev, WF,
    touchesL, hq₁, hq₂, Ne.symm h₁₂, Ne.symm h₁₃, Ne.symm h₃, hwx, hwy]

end ListDefs

theorem tail_drop' : ∀ (l : List ℕ) (n : ℕ), (l.drop n).tail = l.drop (n + 1)
  | [], _ => by simp
  | _ :: _, 0 => by simp
  | _ :: l, n + 1 => by simp [tail_drop' l n]

theorem drop_tail' (l : List ℕ) (n : ℕ) : l.tail.drop n = l.drop (n + 1) := by
  cases l <;> simp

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

theorem xorNats_length : ∀ (l₁ l₂ : List ℕ), (xorNats l₁ l₂).length = l₁.length
  | [], _ => rfl
  | _ :: l₁, l₂ => by simp [xorNats, xorNats_length l₁ l₂.tail]

theorem xorNats_le_one : ∀ (l₁ l₂ : List ℕ), ∀ n ∈ xorNats l₁ l₂, n ≤ 1
  | [], _ => by simp [xorNats]
  | x :: l₁, l₂ => by
      intro n hn
      simp only [xorNats, List.mem_cons] at hn
      rcases hn with rfl | hn
      · split_ifs <;> omega
      · exact xorNats_le_one l₁ l₂.tail n hn

theorem xorNats_snoc : ∀ (pre l₂ : List ℕ) (n : ℕ),
    xorNats (pre ++ [n]) l₂ =
      xorNats pre l₂ ++ [if n = (l₂.drop pre.length).headD 0 then 0 else 1]
  | [], l₂, n => by simp [xorNats]
  | p :: pre, l₂, n => by
      simp [xorNats, xorNats_snoc pre l₂.tail n]

theorem xorNats_bits : ∀ (w₁ w₂ : List Bool), w₁.length ≤ w₂.length →
    xorNats (w₁.map bitNat) (w₂.map bitNat) = (List.zipWith xor w₁ w₂).map bitNat
  | [], _, _ => rfl
  | _ :: _, [], h => by simp at h
  | a :: w₁, b :: w₂, h => by
      have ih := xorNats_bits w₁ w₂ (by simpa using h)
      simp only [List.map_cons, xorNats, List.headD_cons, List.tail_cons, ih,
        List.zipWith_cons_cons, List.cons.injEq, and_true]
      cases a <;> cases b <;> rfl

section Lists

variable {R Q : Type} [DecidableEq R] [DecidableEq Q]

theorem eval_setL {q q' : Q} (h : q ≠ q') (s : St R Q) :
    eval (setL q q') s = { s with lists := Function.update s.lists q' (s.lists q) } := by
  rw [setL, eval_seq]
  refine St.eq_of (fun _ => rfl) (fun x => ?_) rfl rfl
  update_fin

theorem cost_setL {q q' : Q} (h : q ≠ q') (s : St R Q) :
    cost (setL q q') s =
      2 * (encNats (s.lists q')).length + 4 * (encNats (s.lists q)).length + 3 := by
  rw [setL, cost_seq]
  update_fin

theorem eval_catL {q q₁ q₂ : Q} (h₁ : q₁ ≠ q) (h₂ : q₂ ≠ q) (s : St R Q) :
    eval (catL q q₁ q₂) s =
      { s with lists := Function.update s.lists q (s.lists q₁ ++ s.lists q₂) } := by
  rw [catL, eval_seq, eval_seq]
  refine St.eq_of (fun _ => rfl) (fun x => ?_) rfl rfl
  update_fin

theorem cost_catL {q q₁ q₂ : Q} (h₁ : q₁ ≠ q) (h₂ : q₂ ≠ q) (s : St R Q) :
    cost (catL q q₁ q₂) s = 2 * (encNats (s.lists q)).length +
      4 * (encNats (s.lists q₂)).length + 4 * (encNats (s.lists q₁)).length + 5 := by
  rw [catL, cost_seq, cost_seq]
  update_fin

theorem eval_revL {q q' t : Q} (hqt : q ≠ t) (htq : t ≠ q') (a : R) (s : St R Q) :
    eval (revL q q' t a) s =
      { s with
        regs := Function.update s.regs a 0
        lists := Function.update (Function.update s.lists t []) q' (s.lists q).reverse } := by
  rw [revL, eval_seq, eval_seq, eval_seq, eval_setL hqt,
    eval_rev htq a (s.lists q) _ (by simp [eval, htq])]
  refine St.eq_of (fun x => ?_) (fun x => ?_) rfl rfl <;> update_fin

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

theorem eval_loopL {r : R} {q t : Q} (h : q ≠ t) (b : Cmd R Q) (s : St R Q) :
    eval (loopL r q t b) s =
      eachSem (eval b) r t (s.lists q)
        { s with lists := Function.update s.lists t (s.lists q) } := by
  rw [loopL, eval_seq, eval_setL h, eval_each]
  simp only [Function.update_self]

theorem cost_loopL {r : R} {q t : Q} (h : q ≠ t) (b : Cmd R Q) (s : St R Q) :
    cost (loopL r q t b) s =
      2 * (encNats (s.lists t)).length + 4 * (encNats (s.lists q)).length + 3 +
        eachCost (eval b) (cost b) r t (s.lists q)
          { s with lists := Function.update s.lists t (s.lists q) } := by
  rw [loopL, cost_seq, cost_setL h, eval_setL h, cost_each]
  simp only [Function.update_self]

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
    refine St.eq_of (fun x => ?_) (fun x => ?_) rfl rfl <;> update_fin
  have step : ∀ k st, I (k + 1) st →
      I k (eval (.pop r t) { st with regs := Function.update st.regs c k }) ∧
        cost (.pop r t) { st with regs := Function.update st.regs c k } ≤ 4 * M + 2 := by
    rintro k st ⟨j, v, hj, hv, rfl⟩
    have hh := headD_drop_le L j hL
    have e := tail_drop' L j
    refine ⟨⟨j + 1, (L.drop j).headD 0, by omega, hh, ?_⟩, ?_⟩
    · refine St.eq_of (fun x => ?_) (fun x => ?_) rfl rfl <;> update_fin
    · update_fin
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
  refine St.eq_of (fun x => ?_) (fun x => ?_) rfl rfl <;> update_fin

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
    update_fin
  have h6 : cost (.wipe t) (eval (.pop r t) ({ s with
      regs := Function.update (Function.update s.regs c 0) r v
      lists := Function.update s.lists t ((s.lists q).drop (s.regs i)) } : St R Q)) ≤
        2 * M + 1 := by
    update_fin
  nlinarith

theorem eval_emitN (r : R) (s : St R Q) :
    eval (emitN r) s = { s with outr := (encNats [s.regs r]).reverse ++ s.outr } := by
  refine St.eq_of (fun _ => rfl) (fun _ => rfl) rfl ?_
  simp [emitN, eval, encNats_cons, encNats_nil]

theorem cost_emitN (r : R) (s : St R Q) : cost (emitN r) s = 4 * s.regs r + 3 := rfl

omit [DecidableEq R] [DecidableEq Q] in
theorem out_append (s : St R Q) (w : List Bool) :
    out { s with outr := w.reverse ++ s.outr } = out s ++ w := by
  simp [out]

theorem eval_emitL {q t : Q} (h : q ≠ t) (s : St R Q) :
    eval (emitL q t) s =
      { s with
        outr := (encNats (s.lists q)).reverse ++ s.outr
        lists := Function.update s.lists t [] } := by
  rw [emitL, eval_seq, eval_setL h]
  refine St.eq_of (fun _ => rfl) (fun x => ?_) rfl ?_ <;> update_fin

theorem cost_emitL {q t : Q} (h : q ≠ t) (s : St R Q) :
    cost (emitL q t) s =
      2 * (encNats (s.lists t)).length + 6 * (encNats (s.lists q)).length + 4 := by
  rw [emitL, cost_seq, cost_setL h, eval_setL h]
  update_fin

end Lists

section Xor

variable {R Q : Type} [DecidableEq R] [DecidableEq Q]

theorem eval_xorStep {x y z w : R} {t₂ t₃ : Q} (hxy : x ≠ y) (hwx : w ≠ x) (hwy : w ≠ y)
    (hzw : z ≠ w) (h₂₃ : t₂ ≠ t₃) (s : St R Q) :
    eval (xorStep x y z w t₂ t₃) s =
      { s with
        regs := Function.update (Function.update (Function.update s.regs y
          ((s.lists t₂).headD 0)) z (if s.regs x = (s.lists t₂).headD 0 then 0 else 1)) w 0
        lists := Function.update (Function.update s.lists t₂ (s.lists t₂).tail) t₃
          ((if s.regs x = (s.lists t₂).headD 0 then 0 else 1) :: s.lists t₃) } := by
  rw [xorStep, eval_seq, eval_seq, eval_cmpEq hwx hwy hzw]
  refine St.eq_of (fun v => ?_) (fun v => ?_) rfl rfl <;> update_fin

theorem cost_xorStep_le {x y z w : R} {t₂ t₃ : Q} (hxy : x ≠ y) (hwx : w ≠ x) (hwy : w ≠ y)
    (hzw : z ≠ w) (s : St R Q) {M : ℕ} (hx : s.regs x ≤ M) (hy : s.regs y ≤ M)
    (hz : s.regs z ≤ M) (hw : s.regs w ≤ M) (hh : (s.lists t₂).headD 0 ≤ M) :
    cost (xorStep x y z w t₂ t₃) s ≤ 48 * (M + 1) := by
  rw [xorStep, cost_seq, cost_seq]
  have hp : cost (.pop y t₂ : Cmd R Q) s ≤ 4 * M + 2 := by
    show 2 * s.regs y + 1 + (2 * (s.lists t₂).headD 0 + 1) ≤ _
    omega
  have h1 := cost_cmpEq hwx hwy hzw 0 1 (eval (.pop y t₂) s) (M := M) (by update_fin)
    (by update_fin) (by update_fin) (by update_fin)
  have hz' : (eval (cmpEq z x y w 0 1) (eval (.pop y t₂) s)).regs z ≤ 1 := by
    rw [eval_cmpEq hwx hwy hzw]
    update_fin
  have hq : cost (.push t₃ z) (eval (cmpEq z x y w 0 1) (eval (.pop y t₂) s)) ≤ 7 := by
    show 1 + (4 * _ + 2) ≤ 7
    omega
  omega

theorem eval_xorPre {q₁ q₂ t₁ t₂ t₃ : Q} (hq₁ : q₁ ≠ t₁) (hq₂ : q₂ ≠ t₂) (hq₂₁ : q₂ ≠ t₁)
    (s : St R Q) :
    eval (xorPre q₁ q₂ t₁ t₂ t₃ : Cmd R Q) s =
      { s with
        lists := Function.update (Function.update (Function.update s.lists t₁ (s.lists q₁)) t₂
          (s.lists q₂)) t₃ [] } := by
  rw [xorPre, eval_seq, eval_seq, eval_setL hq₁, eval_setL hq₂]
  refine St.eq_of (fun _ => rfl) (fun v => ?_) rfl rfl
  update_fin

theorem cost_xorPre_le {q₁ q₂ t₁ t₂ t₃ : Q} (hq₁ : q₁ ≠ t₁) (hq₂ : q₂ ≠ t₂) (hq₂₁ : q₂ ≠ t₁)
    (s : St R Q) {M : ℕ} (h₁ : (encNats (s.lists q₁)).length ≤ M)
    (h₂ : (encNats (s.lists q₂)).length ≤ M) (h₃ : (encNats (s.lists t₁)).length ≤ M)
    (h₄ : (encNats (s.lists t₂)).length ≤ M) (h₅ : (encNats (s.lists t₃)).length ≤ M) :
    cost (xorPre q₁ q₂ t₁ t₂ t₃ : Cmd R Q) s ≤ 16 * (M + 1) := by
  rw [xorPre, cost_seq, cost_seq, cost_setL hq₁, eval_setL hq₁, cost_setL hq₂, eval_setL hq₂]
  update_fin

theorem xor_loop {x y z w : R} {t₁ t₂ t₃ : Q} (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w) (h₁₂ : t₁ ≠ t₂) (h₁₃ : t₁ ≠ t₃) (h₂₃ : t₂ ≠ t₃)
    (s : St R Q) (l₁ l₂ : List ℕ) (M : ℕ) (hx : s.regs x ≤ M) (hy : s.regs y ≤ M)
    (hz : s.regs z ≤ M + 1) (hw : s.regs w ≤ M) (hl₁ : ∀ n ∈ l₁, n ≤ M)
    (hl₂ : ∀ n ∈ l₂, n ≤ M) :
    (∃ vx vy vz vw, eachSem (eval (xorStep x y z w t₂ t₃)) x t₁ l₁
        { s with
          lists := Function.update (Function.update (Function.update s.lists t₁ l₁) t₂ l₂) t₃
            [] } =
      { s with
        regs := Function.update (Function.update (Function.update (Function.update s.regs x vx)
          y vy) z vz) w vw
        lists := Function.update (Function.update (Function.update s.lists t₁ []) t₂
          (l₂.drop l₁.length)) t₃ (xorNats l₁ l₂).reverse } ∧
      vx ≤ M ∧ vy ≤ M ∧ vz ≤ M + 1 ∧ vw ≤ M) ∧
    eachCost (eval (xorStep x y z w t₂ t₃)) (cost (xorStep x y z w t₂ t₃)) x t₁ l₁
        { s with
          lists := Function.update (Function.update (Function.update s.lists t₁ l₁) t₂ l₂) t₃
            [] } ≤ l₁.length * (64 * (M + 2) + 1) + 1 := by
  let I : List ℕ → St R Q → Prop := fun rem st => ∃ pre vx vy vz vw, l₁ = pre ++ rem ∧
    vx ≤ M ∧ vy ≤ M ∧ vz ≤ M + 1 ∧ vw ≤ M ∧
    st = { s with
      regs := Function.update (Function.update (Function.update (Function.update s.regs x vx)
        y vy) z vz) w vw
      lists := Function.update (Function.update (Function.update s.lists t₁ rem) t₂
        (l₂.drop pre.length)) t₃ (xorNats pre l₂).reverse }
  have hI : I l₁ { s with
      lists := Function.update (Function.update (Function.update s.lists t₁ l₁) t₂ l₂) t₃
        [] } := by
    refine ⟨[], s.regs x, s.regs y, s.regs z, s.regs w, by simp, hx, hy, hz, hw, ?_⟩
    have e0 : xorNats [] l₂ = [] := rfl
    refine St.eq_of (fun v => ?_) (fun v => ?_) rfl rfl <;> update_fin
  have step : ∀ n ns st, I (n :: ns) st →
      I ns (eval (xorStep x y z w t₂ t₃) { st with
        regs := Function.update st.regs x n
        lists := Function.update st.lists t₁ ns }) ∧
      2 * st.regs x + 2 * n + 2 + cost (xorStep x y z w t₂ t₃) { st with
        regs := Function.update st.regs x n
        lists := Function.update st.lists t₁ ns } ≤ 64 * (M + 2) := by
    rintro n ns st ⟨pre, vx, vy, vz, vw, hl, hvx, hvy, hvz, hvw, rfl⟩
    have hn : n ≤ M := hl₁ n (by simp [hl])
    have hh := headD_drop_le l₂ pre.length hl₂
    have e1 := tail_drop' l₂ pre.length
    have e2 := xorNats_snoc pre l₂ n
    have hl' : l₁ = (pre ++ [n]) ++ ns := by simp [hl]
    clear hI hl₁
    refine ⟨⟨pre ++ [n], n, (l₂.drop pre.length).headD 0,
      if n = (l₂.drop pre.length).headD 0 then 0 else 1, 0, hl', hn, hh,
      by split_ifs <;> omega, by omega, ?_⟩, ?_⟩
    · rw [eval_xorStep hxy (Ne.symm hxw) (Ne.symm hyw) hzw h₂₃]
      refine St.eq_of (fun v => ?_) (fun v => ?_) rfl rfl <;> update_fin
    · refine le_trans (Nat.add_le_add_left (cost_xorStep_le hxy (Ne.symm hxw) (Ne.symm hyw)
        hzw _ (M := M + 1) ?_ ?_ ?_ ?_ ?_) _) ?_ <;> update_fin
  have hc := eachCost_le _ _ x t₁ I _ step l₁ _ hI
  refine ⟨?_, hc⟩
  obtain ⟨pre, vx, vy, vz, vw, hl, hvx, hvy, hvz, hvw, h⟩ :=
    eachSem_induct _ x t₁ I (fun n ns st h => (step n ns st h).1) l₁ _ hI
  rw [List.append_nil] at hl
  subst hl
  exact ⟨vx, vy, vz, vw, h, hvx, hvy, hvz, hvw⟩

theorem eval_xorPost {q t₂ t₃ : Q} {x y z w : R} (h₃ : t₃ ≠ q) (s : St R Q) :
    eval (xorPost q t₂ t₃ x y z w) s =
      { s with
        regs := Function.update (Function.update (Function.update (Function.update s.regs x 0)
          y 0) z 0) w 0
        lists := Function.update (Function.update (Function.update s.lists t₃ []) q
          (s.lists t₃).reverse) t₂ [] } := by
  rw [xorPost, eval_seq, eval_seq, eval_seq,
    eval_rev h₃ x (s.lists t₃) _ (by simp [eval, h₃])]
  refine St.eq_of (fun v => ?_) (fun v => ?_) rfl rfl <;> update_fin

theorem cost_xorPost_le {q t₂ t₃ : Q} {x y z w : R} (h₃ : t₃ ≠ q) (h₂ : t₂ ≠ q)
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (s : St R Q) {M : ℕ}
    (hq : (encNats (s.lists q)).length ≤ M) (ht₂ : (encNats (s.lists t₂)).length ≤ M)
    (ht₃ : (encNats (s.lists t₃)).length ≤ M) (hx : s.regs x ≤ M) (hy : s.regs y ≤ M)
    (hz : s.regs z ≤ M) (hw : s.regs w ≤ M) :
    cost (xorPost q t₂ t₃ x y z w) s ≤ 16 * (M + 1) ^ 2 := by
  have hl := le_of_encNats_length_le ht₃
  have hlen := le_trans (length_le_encNats_length (s.lists t₃)) ht₃
  have hcr : eachCost (eval (.push q x)) (cost (.push q x)) x t₃
      ((eval (.wipe q) s : St R Q).lists t₃) (eval (.wipe q) s) ≤
        (s.lists t₃).length * (8 * M + 6) + 1 := by
    have e : (eval (.wipe q) s : St R Q).lists t₃ = s.lists t₃ := by
      simp [eval, h₃]
    rw [e]
    exact eachCost_rev_le q t₃ x M (s.lists t₃) _ (by simp [eval, hx]) hl
  have hg : (s.lists t₃).getLastD ((eval (.wipe q) s : St R Q).regs x) ≤ M :=
    getLastD_le _ _ (by simp [eval, hx]) hl
  have hM : (s.lists t₃).length * (8 * M + 6) ≤ M * (8 * M + 6) := Nat.mul_le_mul_right _ hlen
  rw [xorPost, cost_seq, cost_seq, cost_seq, cost_seq, cost_seq, cost_seq,
    eval_rev h₃ x (s.lists t₃) _ (by simp [eval, h₃]), rev, cost_each]
  generalize eachCost (eval (.push q x)) (cost (.push q x)) x t₃
    ((eval (.wipe q) s : St R Q).lists t₃) (eval (.wipe q) s) = C at hcr ⊢
  generalize (s.lists t₃).getLastD ((eval (.wipe q) s : St R Q).regs x) = g at hg ⊢
  have hC : C + 12 * M + 8 ≤ 16 * (M + 1) ^ 2 := by nlinarith
  have e0 : encNats [] = [] := encNats_nil
  clear hcr hM hl hlen
  generalize (M + 1) ^ 2 = P at hC ⊢
  update_fin

theorem eval_xorL {q q₁ q₂ t₁ t₂ t₃ : Q} {x y z w : R} (hq₁ : q₁ ≠ t₁) (hq₂ : q₂ ≠ t₂)
    (hq₂₁ : q₂ ≠ t₁) (h₁₂ : t₁ ≠ t₂) (h₁₃ : t₁ ≠ t₃) (h₂₃ : t₂ ≠ t₃) (h₃ : t₃ ≠ q)
    (h₂ : t₂ ≠ q) (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w)
    (hzw : z ≠ w) (s : St R Q) :
    eval (xorL q q₁ q₂ t₁ t₂ t₃ x y z w) s =
      { s with
        regs := Function.update (Function.update (Function.update (Function.update s.regs x 0)
          y 0) z 0) w 0
        lists := Function.update (Function.update (Function.update (Function.update s.lists t₁
          []) t₂ []) t₃ []) q (xorNats (s.lists q₁) (s.lists q₂)) } := by
  rw [xorL, eval_seq, eval_seq, eval_xorPre hq₁ hq₂ hq₂₁, eval_each]
  have e : (({ s with
      lists := Function.update (Function.update (Function.update s.lists t₁ (s.lists q₁)) t₂
        (s.lists q₂)) t₃ [] } : St R Q).lists t₁) = s.lists q₁ := by
    simp [h₁₂, h₁₃]
  rw [e]
  set M := s.regs x + s.regs y + s.regs z + s.regs w + (s.lists q₁).sum + (s.lists q₂).sum
  obtain ⟨vx, vy, vz, vw, h, -⟩ := (xor_loop hxy hxz hxw hyz hyw hzw h₁₂ h₁₃ h₂₃ s
    (s.lists q₁) (s.lists q₂) M (by omega) (by omega) (by omega) (by omega)
    (fun n hn => le_trans (List.le_sum_of_mem hn) (by omega))
    (fun n hn => le_trans (List.le_sum_of_mem hn) (by omega))).1
  rw [h, eval_xorPost h₃]
  refine St.eq_of (fun v => ?_) (fun v => ?_) rfl rfl <;> update_fin

theorem cost_xorL {q q₁ q₂ t₁ t₂ t₃ : Q} {x y z w : R} (hq₁ : q₁ ≠ t₁) (hq₂ : q₂ ≠ t₂)
    (hq₂₁ : q₂ ≠ t₁) (h₁₂ : t₁ ≠ t₂) (h₁₃ : t₁ ≠ t₃) (h₂₃ : t₂ ≠ t₃) (h₃ : t₃ ≠ q)
    (h₂ : t₂ ≠ q) (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z)
    (hyw : y ≠ w) (hzw : z ≠ w) (s : St R Q) {M : ℕ} (hx : s.regs x ≤ M)
    (hy : s.regs y ≤ M) (hz : s.regs z ≤ M) (hw : s.regs w ≤ M)
    (hq : (encNats (s.lists q)).length ≤ M) (hq₁' : (encNats (s.lists q₁)).length ≤ M)
    (hq₂' : (encNats (s.lists q₂)).length ≤ M) (ht₁ : (encNats (s.lists t₁)).length ≤ M)
    (ht₂ : (encNats (s.lists t₂)).length ≤ M) (ht₃ : (encNats (s.lists t₃)).length ≤ M) :
    cost (xorL q q₁ q₂ t₁ t₂ t₃ x y z w) s ≤ 192 * (M + 1) ^ 2 := by
  have hpre := cost_xorPre_le (t₃ := t₃) hq₁ hq₂ hq₂₁ s hq₁' hq₂' ht₁ ht₂ ht₃
  rw [xorL, cost_seq, cost_seq, eval_xorPre hq₁ hq₂ hq₂₁, cost_each, eval_each]
  have e : (({ s with
      lists := Function.update (Function.update (Function.update s.lists t₁ (s.lists q₁)) t₂
        (s.lists q₂)) t₃ [] } : St R Q).lists t₁) = s.lists q₁ := by
    simp [h₁₂, h₁₃]
  rw [e]
  have hl₁ := le_of_encNats_length_le hq₁'
  have hl₂ := le_of_encNats_length_le hq₂'
  have hlen := le_trans (length_le_encNats_length (s.lists q₁)) hq₁'
  obtain ⟨⟨vx, vy, vz, vw, h, hvx, hvy, hvz, hvw⟩, hc⟩ := xor_loop hxy hxz hxw hyz hyw hzw
    h₁₂ h₁₃ h₂₃ s (s.lists q₁) (s.lists q₂) M hx hy (by omega) hw hl₁ hl₂
  rw [h]
  have hE3 : (encNats (xorNats (s.lists q₁) (s.lists q₂)).reverse).length ≤ 2 * M + 1 := by
    have := encNats_length_le (M := 1) (l := (xorNats (s.lists q₁) (s.lists q₂)).reverse)
      (fun n hn => xorNats_le_one _ _ n (List.mem_reverse.1 hn))
    simp only [List.length_reverse, xorNats_length] at this
    omega
  have hE2 := encNats_length_drop_le (s.lists q₂) (s.lists q₁).length
  have e0 : encNats [] = [] := encNats_nil
  have hpost := cost_xorPost_le (q := q) (t₂ := t₂) (t₃ := t₃) (y := y) (z := z) (w := w) h₃ h₂
    hxy hxz hxw ({ s with
      regs := Function.update (Function.update (Function.update (Function.update s.regs x vx)
        y vy) z vz) w vw
      lists := Function.update (Function.update (Function.update s.lists t₁ []) t₂
        ((s.lists q₂).drop (s.lists q₁).length)) t₃
          (xorNats (s.lists q₁) (s.lists q₂)).reverse } : St R Q) (M := 2 * M + 1)
    (by update_fin) (by update_fin) (by update_fin) (by update_fin) (by update_fin) (by update_fin)
    (by update_fin)
  have h4 : (s.lists q₁).length * (64 * (M + 2) + 1) ≤ M * (64 * (M + 2) + 1) :=
    Nat.mul_le_mul_right _ hlen
  nlinarith

end Xor

end Cmd

end B0015.Poly
