module

public import B0015.Registers.Parse

@[expose] public section

namespace B0015.Poly

open B0015.Statements B0015

namespace Cmd

section Gen

variable {R Q : Type}

def chain : Cmd R Q → List (Cmd R Q) → Cmd R Q
  | c, [] => c
  | c, d :: ds => .seq c (chain d ds)

def Quiet : Cmd R Q → Prop
  | .emit _ => False
  | .put _ => False
  | .outL _ => False
  | .seq c₁ c₂ => Quiet c₁ ∧ Quiet c₂
  | .rep _ b => Quiet b
  | .each _ _ b => Quiet b
  | .ifZ _ c₁ c₂ => Quiet c₁ ∧ Quiet c₂
  | .ifNil _ c₁ c₂ => Quiet c₁ ∧ Quiet c₂
  | .eachBit c₀ c₁ => Quiet c₀ ∧ Quiet c₁
  | _ => True

variable [DecidableEq R] [DecidableEq Q]

theorem eval_outr_quiet : ∀ (c : Cmd R Q), Quiet c → ∀ s, (eval c s).outr = s.outr
  | .emit _, h, _ => h.elim
  | .put _, h, _ => h.elim
  | .outL _, h, _ => h.elim
  | .clr _, _, _ => rfl
  | .addC _ _, _, _ => rfl
  | .subC _ _, _, _ => rfl
  | .add _ _, _, _ => rfl
  | .sub _ _, _, _ => rfl
  | .push _ _, _, _ => rfl
  | .pop _ _, _, _ => rfl
  | .wipe _, _, _ => rfl
  | .copy _ _, _, _ => rfl
  | .app _ _, _, _ => rfl
  | .seq c₁ c₂, h, s => by
      simp only [Quiet] at h
      simp only [eval]
      rw [eval_outr_quiet c₂ h.2, eval_outr_quiet c₁ h.1]
  | .rep r b, h, s => by
      simp only [Quiet] at h
      simp only [eval]
      generalize s.regs r = n
      induction n generalizing s with
      | zero => rfl
      | succ n ih =>
          simp only [repSem]
          rw [ih, eval_outr_quiet b h]
  | .each r q b, h, s => by
      simp only [Quiet] at h
      simp only [eval]
      generalize s.lists q = l
      induction l generalizing s with
      | nil => rfl
      | cons n ns ih =>
          simp only [eachSem]
          rw [ih, eval_outr_quiet b h]
  | .ifZ _ c₁ c₂, h, s => by
      simp only [Quiet] at h
      simp only [eval]
      split_ifs
      · exact eval_outr_quiet c₁ h.1 s
      · exact eval_outr_quiet c₂ h.2 s
  | .ifNil _ c₁ c₂, h, s => by
      simp only [Quiet] at h
      simp only [eval]
      split_ifs
      · exact eval_outr_quiet c₁ h.1 s
      · exact eval_outr_quiet c₂ h.2 s
  | .eachBit c₀ c₁, h, s => by
      simp only [Quiet] at h
      simp only [eval]
      generalize s.inp = l
      induction l generalizing s with
      | nil => rfl
      | cons b bs ih =>
          simp only [bitSem]
          rw [ih]
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [eval_outr_quiet c₀ h.1]
          · simp only [↓reduceIte]
            rw [eval_outr_quiet c₁ h.2]

theorem rep_iter (b : Cmd R Q) (r : R) (N : ℕ) (J : ℕ → St R Q → Prop)
    (hJ : ∀ i s k, J i s → J i { s with regs := Function.update s.regs r k })
    (hb : ∀ i s, J i s → i < N → J (i + 1) (eval b s)) :
    ∀ k i s, J i s → i + k = N → J N (repSem (eval b) r k s)
  | 0, i, s, hs, h => by
      obtain rfl : i = N := by omega
      exact hs
  | k + 1, i, s, hs, h =>
      rep_iter b r N J hJ hb k (i + 1) _ (hb i _ (hJ i s k hs) (by omega)) (by omega)

theorem rep_iter_cost (b : Cmd R Q) (r : R) (N B : ℕ) (J : ℕ → St R Q → Prop)
    (hJ : ∀ i s k, J i s → J i { s with regs := Function.update s.regs r k })
    (hb : ∀ i s, J i s → i < N → J (i + 1) (eval b s))
    (hc : ∀ i s, J i s → i < N → cost b s ≤ B) :
    ∀ k i s, J i s → i + k = N → repCost (eval b) (cost b) r k s ≤ k * (B + 1) + 1
  | 0, _, _, _, _ => by simp [repCost]
  | k + 1, i, s, hs, h => by
      have ih := rep_iter_cost b r N B J hJ hb hc k (i + 1) _
        (hb i _ (hJ i s k hs) (by omega)) (by omega)
      have h2 := hc i _ (hJ i s k hs) (by omega)
      have e : (k + 1) * (B + 1) = k * (B + 1) + (B + 1) := by ring
      simp only [repCost]
      omega

theorem rep_fold {β : Type} (b : Cmd R Q) (r : R) (I : St R Q → Prop) (G : St R Q → β)
    (h : ℕ → β → β)
    (hI : ∀ s k, I s → I { s with regs := Function.update s.regs r k })
    (hG : ∀ s k, G { s with regs := Function.update s.regs r k } = G s)
    (hb : ∀ s, I s → I (eval b s) ∧ G (eval b s) = h (s.regs r) (G s)) :
    ∀ k s, I s → I (repSem (eval b) r k s) ∧
      G (repSem (eval b) r k s) = (List.range k).foldr h (G s)
  | 0, s, hs => ⟨hs, rfl⟩
  | k + 1, s, hs => by
      obtain ⟨h1, h2⟩ := hb _ (hI s k hs)
      obtain ⟨h3, h4⟩ := rep_fold b r I G h hI hG hb k _ h1
      refine ⟨h3, ?_⟩
      show G (repSem (eval b) r k (eval b { s with regs := Function.update s.regs r k })) = _
      rw [h4, h2, hG, List.range_succ, List.foldr_append]
      simp

theorem rep_stream {α β : Type} (b : Cmd R Q) (r : R) (q : Q) (ser : α → List ℕ)
    (I : St R Q → Prop) (G : St R Q → β) (h : α → β → β)
    (hI : ∀ s k, I s → I { s with regs := Function.update s.regs r k })
    (hG : ∀ s k, G { s with regs := Function.update s.regs r k } = G s)
    (hb : ∀ s e rest, I s → s.lists q = ser e ++ rest →
      I (eval b s) ∧ (eval b s).lists q = rest ∧ G (eval b s) = h e (G s)) :
    ∀ (es : List α) s rest, I s → s.lists q = es.flatMap ser ++ rest →
      I (repSem (eval b) r es.length s) ∧ (repSem (eval b) r es.length s).lists q = rest ∧
        G (repSem (eval b) r es.length s) = es.foldl (fun g e => h e g) (G s)
  | [], s, rest, hs, hq => ⟨hs, by simpa [repSem] using hq, rfl⟩
  | e :: es, s, rest, hs, hq => by
      have hq' : ({ s with regs := Function.update s.regs r es.length } : St R Q).lists q =
          ser e ++ (es.flatMap ser ++ rest) := by
        simp only [List.flatMap_cons, List.append_assoc] at hq
        exact hq
      obtain ⟨h1, h2, h3⟩ := hb _ e _ (hI s es.length hs) hq'
      obtain ⟨h4, h5, h6⟩ := rep_stream b r q ser I G h hI hG hb es _ rest h1 h2
      refine ⟨h4, h5, ?_⟩
      show G (repSem (eval b) r es.length
        (eval b { s with regs := Function.update s.regs r es.length })) = _
      rw [h6, h3, hG]
      rfl

theorem each_fold {β : Type} (b : Cmd R Q) (r : R) (q : Q) (I : St R Q → Prop)
    (G : St R Q → β) (h : ℕ → β → β)
    (hI : ∀ s k l, I s →
      I { s with regs := Function.update s.regs r k, lists := Function.update s.lists q l })
    (hG : ∀ s k l,
      G { s with regs := Function.update s.regs r k, lists := Function.update s.lists q l } =
        G s)
    (hb : ∀ s, I s → I (eval b s) ∧ G (eval b s) = h (s.regs r) (G s)) :
    ∀ l s, I s → I (eachSem (eval b) r q l s) ∧
      G (eachSem (eval b) r q l s) = l.foldl (fun g e => h e g) (G s)
  | [], s, hs => ⟨hs, rfl⟩
  | n :: ns, s, hs => by
      obtain ⟨h1, h2⟩ := hb _ (hI s n ns hs)
      obtain ⟨h3, h4⟩ := each_fold b r q I G h hI hG hb ns _ h1
      refine ⟨h3, ?_⟩
      show G (eachSem (eval b) r q ns (eval b
        { s with regs := Function.update s.regs r n, lists := Function.update s.lists q ns })) = _
      rw [h4, h2, hG]
      simp

theorem repSem_counter (b : Cmd R Q) (r : R) (hr : ¬ touches r b) :
    ∀ k s, (repSem (eval b) r (k + 1) s).regs r = 0
  | 0, s => by simp [repSem, eval_regs r b hr]
  | k + 1, s => repSem_counter b r hr k _

theorem each_cost (b : Cmd R Q) (r : R) (q : Q) (I : St R Q → Prop) (B E : ℕ)
    (hI : ∀ s k l, I s →
      I { s with regs := Function.update s.regs r k, lists := Function.update s.lists q l })
    (hb : ∀ s, I s → I (eval b s) ∧ cost b s ≤ B) (hr : ∀ s, I s → s.regs r ≤ E) :
    ∀ l s, I s → (∀ e ∈ l, e ≤ E) →
      eachCost (eval b) (cost b) r q l s ≤ l.length * (B + 4 * E + 3) + 1 := by
  intro l s hs hl
  have key := eachCost_le (eval b) (cost b) r q (fun l s => I s ∧ ∀ e ∈ l, e ≤ E)
    (B + 4 * E + 2) (fun n ns s h => by
      obtain ⟨h1, h2⟩ := hb _ (hI s n ns h.1)
      refine ⟨⟨h1, fun e he => h.2 e (by simp [he])⟩, ?_⟩
      have := hr s h.1
      have := h.2 n (by simp)
      omega) l s ⟨hs, hl⟩
  simpa [Nat.add_assoc] using key

end Gen

end Cmd

section Wrap

variable {R Q : Type} [DecidableEq R] [DecidableEq Q] [Fintype R] [Fintype Q]

omit [DecidableEq R] [Fintype R] [Fintype Q] in
theorem Cmd.load_regs (q : Q) (x : Word) (r : R) : (Cmd.load q x : St R Q).regs r = 0 := rfl

omit [DecidableEq R] [Fintype R] [Fintype Q] in
theorem Cmd.load_lists_self (q : Q) (x : Word) : (Cmd.load q x : St R Q).lists q = parse x := by
  simp [Cmd.load]

omit [DecidableEq R] [Fintype R] [Fintype Q] in
theorem Cmd.load_lists_ne {q q' : Q} (h : q' ≠ q) (x : Word) :
    (Cmd.load q x : St R Q).lists q' = [] := by
  simp [Cmd.load, h]

theorem PolyMap.of_pre {X Y : Type} {sx : X → List ℕ} {sy : Y → List ℕ} {f : X → Y}
    (pre : Cmd R Q) (hpre : Cmd.WF pre) {q o t : Q} (hqt : q ≠ t) (hot : o ≠ t) (a : R)
    (ht : ¬ Cmd.touchesL t pre) (hq : Cmd.Quiet pre) (A k : ℕ)
    (hc : ∀ l, Cmd.cost pre (Cmd.load q (encNats l)) ≤ A * ((encNats l).length + 1) ^ k)
    (hf : ∀ x, (Cmd.eval pre (Cmd.load q (encNats (sx x)))).lists o = sy (f x)) :
    PolyMap sx sy f := by
  refine PolyMap.of_cmd (.seq pre (Cmd.emitL o t)) ⟨hpre, Cmd.WF_emitL hot⟩ hqt a
    (Polynomial.C (A * (6 * Cmd.weight pre + 1)) * (Polynomial.X + 1) ^ k +
      Polynomial.C 6 * Polynomial.X + Polynomial.C 4) (fun l => ?_) (fun x => ?_)
  · set s₀ : St R Q := Cmd.load q (encNats l) with hs₀
    have h1 : Cmd.cost pre s₀ ≤ A * ((encNats l).length + 1) ^ k := hc l
    have h2 := Cmd.size_eval pre hpre (Cmd.weight pre) le_rfl s₀
    have h3 : St.size s₀ = (encNats l).length := by
      rw [hs₀, Cmd.size_load, parse_encNats]
    have h4 := Cmd.lists_le_size (Cmd.eval pre s₀) o
    have h5 : (Cmd.eval pre s₀).lists t = [] := by
      rw [Cmd.eval_lists t pre ht, hs₀, Cmd.load_lists_ne (Ne.symm hqt)]
    rw [Cmd.cost_seq, Cmd.cost_emitL hot, h5]
    simp only [encNats_nil, List.length_nil, mul_zero, zero_add, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one]
    set P := ((encNats l).length + 1) ^ k
    have h6 : Cmd.weight pre * Cmd.cost pre s₀ ≤ Cmd.weight pre * (A * P) :=
        Nat.mul_le_mul_left _ h1
    have h7 : A * (6 * Cmd.weight pre + 1) * P = A * P + 6 * (Cmd.weight pre * (A * P)) := by ring
    omega
  · have hout : (Cmd.eval pre (Cmd.load q (encNats (sx x)) : St R Q)).outr = [] := by
      rw [Cmd.eval_outr_quiet pre hq]
      rfl
    rw [Cmd.eval_seq, Cmd.eval_emitL hot, hf x]
    simp [Cmd.out, hout]

end Wrap

def serClauses (C : CNF) : List ℕ := C.flatMap serClause

theorem serClauses_append (A B : CNF) : serClauses (A ++ B) = serClauses A ++ serClauses B := by
  simp [serClauses]

theorem serClauses_flatMap {α : Type} (l : List α) (f : α → CNF) :
    serClauses (l.flatMap f) = l.flatMap (fun a => serClauses (f a)) := by
  simp [serClauses, List.flatMap_assoc]

end B0015.Poly
