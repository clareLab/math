module

public import B0016.Poly.Parse
public import B0016.Defs.Reduction

@[expose] public section

namespace B0016.Poly

open B0016.Statements B0016

namespace Cmd

section Gen

variable {R Q : Type}

def chain : Cmd R Q → List (Cmd R Q) → Cmd R Q
  | c, [] => c
  | c, d :: ds => .seq c (chain d ds)

def NoOutput : Cmd R Q → Prop
  | .emit _ => False
  | .put _ => False
  | .outL _ => False
  | .seq c₁ c₂ => NoOutput c₁ ∧ NoOutput c₂
  | .rep _ b => NoOutput b
  | .each _ _ b => NoOutput b
  | .ifZ _ c₁ c₂ => NoOutput c₁ ∧ NoOutput c₂
  | .ifNil _ c₁ c₂ => NoOutput c₁ ∧ NoOutput c₂
  | .eachBit c₀ c₁ => NoOutput c₀ ∧ NoOutput c₁
  | _ => True

variable [DecidableEq R] [DecidableEq Q]

theorem eval_outr_noOutput : ∀ (c : Cmd R Q), NoOutput c → ∀ s, (eval c s).outr = s.outr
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
      simp only [NoOutput] at h
      simp only [eval]
      rw [eval_outr_noOutput c₂ h.2, eval_outr_noOutput c₁ h.1]
  | .rep r b, h, s => by
      simp only [NoOutput] at h
      simp only [eval]
      generalize s.regs r = n
      induction n generalizing s with
      | zero => rfl
      | succ n ih =>
          simp only [repSem]
          rw [ih, eval_outr_noOutput b h]
  | .each r q b, h, s => by
      simp only [NoOutput] at h
      simp only [eval]
      generalize s.lists q = l
      induction l generalizing s with
      | nil => rfl
      | cons n ns ih =>
          simp only [eachSem]
          rw [ih, eval_outr_noOutput b h]
  | .ifZ _ c₁ c₂, h, s => by
      simp only [NoOutput] at h
      simp only [eval]
      split_ifs
      · exact eval_outr_noOutput c₁ h.1 s
      · exact eval_outr_noOutput c₂ h.2 s
  | .ifNil _ c₁ c₂, h, s => by
      simp only [NoOutput] at h
      simp only [eval]
      split_ifs
      · exact eval_outr_noOutput c₁ h.1 s
      · exact eval_outr_noOutput c₂ h.2 s
  | .eachBit c₀ c₁, h, s => by
      simp only [NoOutput] at h
      simp only [eval]
      generalize s.inp = l
      induction l generalizing s with
      | nil => rfl
      | cons b bs ih =>
          simp only [bitSem]
          rw [ih]
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [eval_outr_noOutput c₀ h.1]
          · simp only [↓reduceIte]
            rw [eval_outr_noOutput c₁ h.2]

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

theorem repSem_counter (b : Cmd R Q) (r : R) (hr : ¬ touches r b) :
    ∀ k s, (repSem (eval b) r (k + 1) s).regs r = 0
  | 0, s => by simp [repSem, eval_regs r b hr]
  | k + 1, s => repSem_counter b r hr k _

end Gen

end Cmd

section Wrap

variable {R Q : Type} [DecidableEq R] [DecidableEq Q] [Fintype R] [Fintype Q]

omit [DecidableEq R] [Fintype R] [Fintype Q] in
theorem Cmd.load_lists_ne {q q' : Q} (h : q' ≠ q) (x : Word) :
    (Cmd.load q x : St R Q).lists q' = [] := by
  simp [Cmd.load, h]

theorem PolyMap.of_pre {X Y : Type} {sx : X → List ℕ} {sy : Y → List ℕ} {f : X → Y}
    (pre : Cmd R Q) (hpre : Cmd.WF pre) {q o t : Q} (hqt : q ≠ t) (hot : o ≠ t) (a : R)
    (ht : ¬ Cmd.touchesL t pre) (hq : Cmd.NoOutput pre) (A k : ℕ)
    (hc : ∀ l, Cmd.cost pre (Cmd.load q (encNats l)) ≤ A * ((encNats l).length + 1) ^ k)
    (hf : ∀ x, (Cmd.eval pre (Cmd.load q (encNats (sx x)))).lists o = sy (f x)) :
    PolyMap sx sy f := by
  refine PolyMap.of_cmd (.seq pre (Cmd.emitL o t)) ⟨hpre, Cmd.WF_emitL hot⟩ hqt a
    (Polynomial.C (A * (6 * Cmd.wt pre + 1)) * (Polynomial.X + 1) ^ k +
      Polynomial.C 6 * Polynomial.X + Polynomial.C 4) (fun l => ?_) (fun x => ?_)
  · set s₀ : St R Q := Cmd.load q (encNats l) with hs₀
    have h1 : Cmd.cost pre s₀ ≤ A * ((encNats l).length + 1) ^ k := hc l
    have h2 := Cmd.size_eval pre hpre (Cmd.wt pre) le_rfl s₀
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
    have h6 : Cmd.wt pre * Cmd.cost pre s₀ ≤ Cmd.wt pre * (A * P) := Nat.mul_le_mul_left _ h1
    have h7 : A * (6 * Cmd.wt pre + 1) * P = A * P + 6 * (Cmd.wt pre * (A * P)) := by ring
    omega
  · have hout : (Cmd.eval pre (Cmd.load q (encNats (sx x)) : St R Q)).outr = [] := by
      rw [Cmd.eval_outr_noOutput pre hq]
      rfl
    rw [Cmd.eval_seq, Cmd.eval_emitL hot, hf x]
    simp [Cmd.out, hout]

end Wrap

section RandMath

theorem roundRand_eq (d n : ℕ) (F : CNF) (τ : ℕ) :
    roundRand d n F τ =
      (d + d) * n + (τ % (n + 1) + 1) * ((d + d) * (n + n - 1 + (n + 1)) + (n + 1)) := by
  simp only [roundRand, roundOf, isoForm, isoPinList, List.length_map, List.length_range]
  rw [show 2 * n - 1 = n + n - 1 by omega]
  generalize n + n - 1 = t
  generalize τ % (n + 1) + 1 = k
  ring

theorem rand_mod (B N i : ℕ) (hi : i < N + 1) : (B * (N + 1) + i) % (N + 1) = i := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]

end RandMath

theorem pow_mono_le {P a b : ℕ} (hP : 1 ≤ P) (h : a ≤ b) : P ^ a ≤ P ^ b :=
  Nat.pow_le_pow_right hP h

namespace Cmd

section Prep

variable {R Q : Type}

def pushCl (o : Q) (one zero three x₁ : R) (b₁ : Bool) (x₂ : R) (b₂ : Bool) (x₃ : R)
    (b₃ : Bool) : Cmd R Q :=
  chain (.push o (if b₃ then one else zero)) [.push o x₃, .push o (if b₂ then one else zero),
    .push o x₂, .push o (if b₁ then one else zero), .push o x₁, .push o three]

variable [DecidableEq R] [DecidableEq Q]

def prep (s : St R Q) (o : Q) (X : List ℕ) : St R Q :=
  { s with lists := Function.update s.lists o (X ++ s.lists o) }

theorem rep_prep (b : Cmd R Q) (r : R) (o : Q) (P : St R Q → Prop) (X : ℕ → List ℕ)
    (hPr : ∀ s k, P s → P { s with regs := Function.update s.regs r k })
    (hPo : ∀ s l, P s → P { s with lists := Function.update s.lists o l })
    (hb : ∀ s, P s → eval b s = prep s o (X (s.regs r))) :
    ∀ k s, P s → repSem (eval b) r (k + 1) s =
      { s with
        regs := Function.update s.regs r 0
        lists := Function.update s.lists o ((List.range (k + 1)).flatMap X ++ s.lists o) }
  | 0, s, hs => by
      show eval b { s with regs := Function.update s.regs r 0 } = _
      rw [hb _ (hPr s 0 hs)]
      simp [prep]
  | k + 1, s, hs => by
      show repSem (eval b) r (k + 1) (eval b { s with regs := Function.update s.regs r (k + 1) })
        = _
      rw [hb _ (hPr s (k + 1) hs)]
      have h2 := rep_prep b r o P X hPr hPo hb k
        (prep { s with regs := Function.update s.regs r (k + 1) } o (X (k + 1)))
        (by unfold prep; exact hPo _ _ (hPr s (k + 1) hs))
      simp only [prep, Function.update_self] at h2 ⊢
      rw [h2]
      simp only [Function.update_idem]
      rw [List.range_succ (n := k + 1), List.flatMap_append]
      simp

theorem eval_rep_prep (b : Cmd R Q) (r : R) (o : Q) (P : St R Q → Prop) (X : ℕ → List ℕ)
    (hPr : ∀ s k, P s → P { s with regs := Function.update s.regs r k })
    (hPo : ∀ s l, P s → P { s with lists := Function.update s.lists o l })
    (hb : ∀ s, P s → eval b s = prep s o (X (s.regs r))) (s : St R Q) (hs : P s) :
    eval (.rep r b) s =
      { s with
        regs := Function.update s.regs r 0
        lists := Function.update s.lists o ((List.range (s.regs r)).flatMap X ++ s.lists o) } := by
  rw [eval_rep]
  rcases h : s.regs r with _ | k
  · refine St.eq_of (fun x => ?_) (fun x => ?_) rfl rfl
    · by_cases hx : x = r
      · subst hx
        simp [repSem, h]
      · simp [repSem, hx]
    · by_cases hx : x = o
      · subst hx
        simp [repSem]
      · simp [repSem, hx]
  · exact rep_prep b r o P X hPr hPo hb k s hs

theorem cost_rep_prep_lt (b : Cmd R Q) (r : R) (o : Q) (P : St R Q → Prop) (X : ℕ → List ℕ)
    (hPr : ∀ s k, P s → P { s with regs := Function.update s.regs r k })
    (hPo : ∀ s l, P s → P { s with lists := Function.update s.lists o l })
    (hb : ∀ s, P s → eval b s = prep s o (X (s.regs r))) (B N₀ : ℕ)
    (hc : ∀ s, P s → s.regs r < N₀ → cost b s ≤ B) (s : St R Q) (hs : P s)
    (hN : s.regs r ≤ N₀) : cost (.rep r b) s ≤ s.regs r * (B + 1) + 1 := by
  rw [cost_rep]
  refine repCost_le _ _ r (fun k s => P s ∧ k ≤ N₀) B (fun k st h => ⟨⟨?_, by omega⟩,
    hc _ (hPr st k h.1) (by simp; omega)⟩) _ s ⟨hs, hN⟩
  rw [hb _ (hPr st k h.1)]
  unfold prep
  exact hPo _ _ (hPr st k h.1)

theorem rep_idx (b : Cmd R Q) (c i : R) (hci : c ≠ i) (o : Q) (P : St R Q → Prop)
    (X : ℕ → List ℕ) (d : ℕ)
    (hPc : ∀ s k, P s → P { s with regs := Function.update s.regs c k })
    (hPi : ∀ s k, P s → P { s with regs := Function.update s.regs i k })
    (hPo : ∀ s l, P s → P { s with lists := Function.update s.lists o l })
    (hb : ∀ s, P s → eval b s = prep s o (X (s.regs i))) :
    ∀ k s, P s → s.regs i = d + (k + 1) →
      repSem (eval (.seq (.subC i 1) b)) c (k + 1) s =
        { s with
          regs := Function.update (Function.update s.regs c 0) i d
          lists := Function.update s.lists o
            ((List.range (k + 1)).flatMap (fun j => X (d + j)) ++ s.lists o) }
  | 0, s, hs, hi => by
      show eval b (eval (.subC i 1) { s with regs := Function.update s.regs c 0 }) = _
      have e1 : eval (.subC i 1) ({ s with regs := Function.update s.regs c 0 } : St R Q) =
          { s with regs := Function.update (Function.update s.regs c 0) i d } := by
        refine St.eq_of (fun x => ?_) (fun _ => rfl) rfl rfl
        simp only [eval, Function.update_apply, Ne.symm hci, ↓reduceIte, hi]
        split_ifs <;> omega
      rw [e1, hb _ (hPi _ _ (hPc s 0 hs))]
      simp [prep]
  | k + 1, s, hs, hi => by
      show repSem (eval (.seq (.subC i 1) b)) c (k + 1)
        (eval b (eval (.subC i 1) { s with regs := Function.update s.regs c (k + 1) })) = _
      have e1 : eval (.subC i 1) ({ s with regs := Function.update s.regs c (k + 1) } :
          St R Q) = { s with regs := (Function.update (Function.update s.regs c (k + 1)) i
            (d + (k + 1))) } := by
        refine St.eq_of (fun x => ?_) (fun _ => rfl) rfl rfl
        simp only [eval, Function.update_apply, Ne.symm hci, ↓reduceIte, hi]
        split_ifs <;> omega
      rw [e1, hb _ (hPi _ _ (hPc s _ hs))]
      have h2 := rep_idx b c i hci o P X d hPc hPi hPo hb k
        (prep { s with regs := (Function.update (Function.update s.regs c (k + 1)) i
          (d + (k + 1))) } o (X (d + (k + 1))))
        (by unfold prep; exact hPo _ _ (hPi _ _ (hPc s _ hs))) (by simp [prep])
      simp only [Function.update_self] at h2 ⊢
      rw [h2]
      refine St.eq_of (fun x => ?_) (fun x => ?_) rfl rfl
      · simp only [prep, Function.update_apply]
        split_ifs <;> simp_all
      · simp only [prep, Function.update_apply]
        split_ifs
        · rw [List.range_succ (n := k + 1), List.flatMap_append]
          simp
        · rfl

theorem eval_rep_idx (b : Cmd R Q) (c i : R) (hci : c ≠ i) (o : Q) (P : St R Q → Prop)
    (X : ℕ → List ℕ) (d : ℕ)
    (hPc : ∀ s k, P s → P { s with regs := Function.update s.regs c k })
    (hPi : ∀ s k, P s → P { s with regs := Function.update s.regs i k })
    (hPo : ∀ s l, P s → P { s with lists := Function.update s.lists o l })
    (hb : ∀ s, P s → eval b s = prep s o (X (s.regs i))) (s : St R Q) (hs : P s)
    (hi : s.regs i = d + s.regs c) :
    eval (.rep c (.seq (.subC i 1) b)) s =
      { s with
        regs := Function.update (Function.update s.regs c 0) i d
        lists := Function.update s.lists o
          ((List.range (s.regs c)).flatMap (fun j => X (d + j)) ++ s.lists o) } := by
  rw [eval_rep]
  rcases h : s.regs c with _ | k
  · refine St.eq_of (fun x => ?_) (fun x => ?_) rfl rfl
    · simp only [repSem, Function.update_apply]
      split_ifs <;> subst_vars <;> simp_all
    · simp only [repSem, Function.update_apply]
      split_ifs <;> subst_vars <;> simp_all
  · exact rep_idx b c i hci o P X d hPc hPi hPo hb k s hs (by rw [hi, h])

theorem cost_rep_idx (b : Cmd R Q) (c i : R) (hci : c ≠ i) (o : Q) (P : St R Q → Prop)
    (X : ℕ → List ℕ) (d : ℕ)
    (hPc : ∀ s k, P s → P { s with regs := Function.update s.regs c k })
    (hPi : ∀ s k, P s → P { s with regs := Function.update s.regs i k })
    (hPo : ∀ s l, P s → P { s with lists := Function.update s.lists o l })
    (hb : ∀ s, P s → eval b s = prep s o (X (s.regs i))) (B N₀ : ℕ)
    (hc : ∀ s, P s → s.regs i < d + N₀ → cost b s ≤ B) (s : St R Q) (hs : P s)
    (hi : s.regs i = d + s.regs c) (hN : s.regs c ≤ N₀) :
    cost (.rep c (.seq (.subC i 1) b)) s ≤ s.regs c * (B + 1 + 1) + 1 := by
  rw [cost_rep]
  refine repCost_le _ _ c (fun k st => P st ∧ st.regs i = d + k ∧ k ≤ N₀) (B + 1)
    (fun k st h => ?_) _ s ⟨hs, hi, hN⟩
  obtain ⟨h1, h2, h3⟩ := h
  have e1 : eval (.subC i 1) ({ st with regs := Function.update st.regs c k } : St R Q) =
      { st with regs := (Function.update (Function.update st.regs c k) i (d + k)) } := by
    refine St.eq_of (fun x => ?_) (fun _ => rfl) rfl rfl
    simp only [eval, Function.update_apply, Ne.symm hci, ↓reduceIte, h2]
    split_ifs <;> omega
  have hP2 := hPi _ (d + k) (hPc st k h1)
  refine ⟨⟨?_, ?_, by omega⟩, ?_⟩
  · show P (eval b (eval (.subC i 1) _))
    rw [e1, hb _ hP2]
    unfold prep
    exact hPo _ _ hP2
  · show (eval b (eval (.subC i 1) _)).regs i = _
    rw [e1, hb _ hP2]
    simp [prep]
  · show cost (.subC i 1) _ + cost b (eval (.subC i 1) _) ≤ _
    rw [e1]
    have := hc { st with regs := (Function.update (Function.update st.regs c k) i (d + k)) } hP2
      (by simp; omega)
    show 1 + _ ≤ _
    omega

end Prep

end Cmd

def serClauses (C : CNF) : List ℕ := C.flatMap serClause

def serRound (t : ℕ × CNF × List ℕ) : List ℕ := t.1 :: serCNF t.2.1 ++ t.2.2.length :: t.2.2

def serRounds (ts : List (ℕ × CNF × List ℕ)) : List ℕ := ts.length :: ts.flatMap serRound

def roundList (n : ℕ) (F : CNF) : List (ℕ × CNF × List ℕ) :=
  (List.range (roundCount n)).map (roundOf n F)

def checkLen (n : ℕ) : ℕ :=
  n + n + n + n + n + (n - 1) + (n - 1) + (n - 1) + (n - 1) + 4

def rawRound (n m : ℕ) (body : List ℕ) (k : ℕ) : List ℕ :=
  (k * (n + n - 1) + n + k * (n + 1)) :: (k * checkLen n + m) :: body ++
    ((List.range k).flatMap (fun j => serClauses (checkCl n k j)) ++
      k * (n + 1) :: (List.range (k * (n + 1))).map (n + ·))

theorem checkCl_length (n k j : ℕ) : (checkCl n k j).length = checkLen n := by
  simp [checkCl, andCl, xorCl, eqCl, checkLen, List.length_flatMap, List.map_const',
    List.sum_replicate]
  omega

theorem serClauses_append (A B : CNF) : serClauses (A ++ B) = serClauses A ++ serClauses B := by
  simp [serClauses]

theorem serClauses_flatMap {α : Type} (l : List α) (f : α → CNF) :
    serClauses (l.flatMap f) = l.flatMap (fun a => serClauses (f a)) := by
  simp [serClauses, List.flatMap_assoc]

theorem rawRound_eq (n k : ℕ) (F : CNF) :
    rawRound n F.length (serClauses F) k = serRound (isoForm n k F) := by
  have e1 : k * (n + n - 1) + n + k * (n + 1) = n + k * n + k + k * (2 * n - 1) := by
    rw [show 2 * n - 1 = n + n - 1 by omega]
    ring
  have e2 : ((List.range k).flatMap (checkCl n k)).length = k * checkLen n := by
    simp [List.length_flatMap, checkCl_length, List.map_const', List.sum_replicate]
  simp only [rawRound, serRound, isoForm, isoPinList, serCNF, List.length_append, e2,
    List.flatMap_append, List.length_map, List.length_range, e1]
  rw [show k * n + k = k * (n + 1) by ring]
  simp [serClauses, List.flatMap_assoc, Nat.add_comm]

inductive TR : Type
  | n | m | g | e | h | c | t | w | z | l | u | x | k | p | y | j | q | r | a | b | d | f | i | v
  | o | s
  deriving DecidableEq

instance : Fintype TR :=
  ⟨{.n, .m, .g, .e, .h, .c, .t, .w, .z, .l, .u, .x, .k, .p, .y, .j, .q, .r, .a, .b, .d, .f, .i,
    .v, .o, .s}, fun ρ => by cases ρ <;> simp⟩

namespace Cmd

def pinB : Cmd TR (Fin 3) := .push 1 .v

def andB : Cmd TR (Fin 3) :=
  chain (plus .b .q .i) [plus .d .a .i,
    pushCl 1 .w .z .l .b true .d false .i false,
    pushCl 1 .w .z .l .b false .i true .r false,
    pushCl 1 .w .z .l .b false .i true .r true,
    pushCl 1 .w .z .l .b false .d true .r false,
    pushCl 1 .w .z .l .b false .d true .r true,
    .clr .b, .clr .d]

def xorA : Cmd TR (Fin 3) :=
  chain (plus .b .q .e) [.add .b .i, .addC .b 1,
    .ifZ .i (mov .d .q) (chain (plus .d .q .e) [.add .d .i]),
    plus .f .q .i, .addC .f 1]

def xorC : Cmd TR (Fin 3) :=
  chain (pushCl 1 .w .z .l .b true .d false .f true)
    [pushCl 1 .w .z .l .b true .d true .f false,
     pushCl 1 .w .z .l .b false .d false .f false,
     pushCl 1 .w .z .l .b false .d true .f true,
     .clr .b, .clr .d, .clr .f]

def xorB : Cmd TR (Fin 3) := .seq xorA xorC

def eqB : Cmd TR (Fin 3) :=
  chain (.ifZ .e (mov .b .q) (chain (plus .b .q .e) [.add .b .e]))
    [pushCl 1 .w .z .l .b false .r true .z false,
     pushCl 1 .w .z .l .b false .r true .z true,
     pushCl 1 .w .z .l .b true .r false .z false,
     pushCl 1 .w .z .l .b true .r false .z true,
     .clr .b]

theorem eval_pinB (s : St TR (Fin 3)) : eval pinB s = prep s 1 [s.regs .v] := rfl

theorem eval_andB (s : St TR (Fin 3)) (hw : s.regs .w = 1) (hzr : s.regs .z = 0)
    (hl : s.regs .l = 3) (hb : s.regs .b = 0) (hd : s.regs .d = 0) :
    eval andB s = prep s 1 (serClauses (andCl (s.regs .q + s.regs .i) (s.regs .a + s.regs .i)
      (s.regs .i) (s.regs .r))) := by
  refine St.eq_of (fun ρ => ?_) (fun κ => ?_) ?_ ?_
  · simp only [andB, pushCl, chain, plus, mov, eval, prep, Function.update_apply]
    split_ifs <;> subst_vars <;> simp_all
  · by_cases hx : κ = 1
    · subst hx
      simp [andB, pushCl, chain, plus, mov, eval, prep, serClauses, andCl, serClause, bitNat,
        hw, hzr, hl]
    · simp [andB, pushCl, chain, plus, mov, eval, prep, hx]
  all_goals simp [andB, pushCl, chain, plus, mov, eval, prep]

theorem eval_xorA (s : St TR (Fin 3)) :
    eval xorA s = { s with regs := (Function.update (Function.update (Function.update s.regs .b
      (s.regs .q + s.regs .e + s.regs .i + 1)) .d
        (if s.regs .i = 0 then s.regs .q else s.regs .q + s.regs .e + s.regs .i)) .f
          (s.regs .q + s.regs .i + 1)) } := by
  by_cases hi : s.regs .i = 0
  · refine St.eq_of (fun ρ => ?_) (fun κ => ?_) ?_ ?_ <;>
      simp [xorA, chain, plus, mov, eval, hi, Function.update_apply]
  · refine St.eq_of (fun ρ => ?_) (fun κ => ?_) ?_ ?_ <;>
      simp [xorA, chain, plus, mov, eval, hi, Function.update_apply]

theorem eval_xorC (s : St TR (Fin 3)) (hw : s.regs .w = 1) (hzr : s.regs .z = 0)
    (hl : s.regs .l = 3) :
    eval xorC s = prep { s with
      regs := Function.update (Function.update (Function.update s.regs .b 0) .d 0) .f 0 } 1
        (serClauses (xorCl (s.regs .b) (s.regs .d) (s.regs .f))) := by
  refine St.eq_of (fun ρ => ?_) (fun κ => ?_) ?_ ?_
  · simp only [xorC, pushCl, chain, eval, prep, Function.update_apply]
  · by_cases hx : κ = 1
    · subst hx
      simp [xorC, pushCl, chain, eval, prep, serClauses, xorCl, serClause, bitNat, hw, hzr, hl]
    · simp [xorC, pushCl, chain, eval, prep, hx]
  all_goals simp [xorC, pushCl, chain, eval, prep]

theorem eval_xorB (s : St TR (Fin 3)) (hw : s.regs .w = 1) (hzr : s.regs .z = 0)
    (hl : s.regs .l = 3) (hb : s.regs .b = 0) (hd : s.regs .d = 0) (hf : s.regs .f = 0) :
    eval xorB s = prep s 1 (serClauses (xorCl (s.regs .q + s.regs .e + s.regs .i + 1)
      (if s.regs .i = 0 then s.regs .q else s.regs .q + s.regs .e + s.regs .i)
      (s.regs .q + s.regs .i + 1))) := by
  show eval xorC (eval xorA s) = _
  rw [eval_xorA, eval_xorC _ (by simp [hw]) (by simp [hzr]) (by simp [hl])]
  refine St.eq_of (fun ρ => ?_) (fun κ => ?_) rfl rfl
  · simp only [prep, Function.update_apply]
    split_ifs <;> subst_vars <;> simp_all
  · simp [prep]

theorem eval_eqB (s : St TR (Fin 3)) (hw : s.regs .w = 1) (hzr : s.regs .z = 0)
    (hl : s.regs .l = 3) (hb : s.regs .b = 0) :
    eval eqB s = prep s 1 (serClauses (eqCl
      (if s.regs .e = 0 then s.regs .q else s.regs .q + s.regs .e + s.regs .e) (s.regs .r) 0)) := by
  by_cases he : s.regs .e = 0
  · refine St.eq_of (fun ρ => ?_) (fun κ => ?_) ?_ ?_
    · simp only [eqB, pushCl, chain, plus, mov, eval, prep, Function.update_apply]
      split_ifs <;> subst_vars <;> simp_all
    · by_cases hx : κ = 1
      · subst hx
        simp [eqB, pushCl, chain, plus, mov, eval, prep, serClauses, eqCl, serClause, bitNat,
          hw, hzr, hl, he]
      · simp [eqB, pushCl, chain, plus, mov, eval, prep, hx, he]
    all_goals simp [eqB, pushCl, chain, plus, mov, eval, prep, he]
  · refine St.eq_of (fun ρ => ?_) (fun κ => ?_) ?_ ?_
    · simp only [eqB, pushCl, chain, plus, mov, eval, prep, Function.update_apply]
      split_ifs <;> subst_vars <;> simp_all
    · by_cases hx : κ = 1
      · subst hx
        simp [eqB, pushCl, chain, plus, mov, eval, prep, serClauses, eqCl, serClause, bitNat,
          hw, hzr, hl, he]
      · simp [eqB, pushCl, chain, plus, mov, eval, prep, hx, he]
    all_goals simp [eqB, pushCl, chain, plus, mov, eval, prep, he]

end Cmd

theorem checkCl_ser (N K J : ℕ) : serClauses (checkCl N K J) =
    (List.range N).flatMap (fun i => serClauses (andCl (J * (N + N - 1) + N + K * (N + 1) + i)
      (J * N + N + i) i (K * (N + 1) - K + N + J))) ++
    ((List.range (N - 1)).flatMap (fun i => serClauses (xorCl
      (J * (N + N - 1) + N + K * (N + 1) + (N - 1) + i + 1)
      (if i = 0 then J * (N + N - 1) + N + K * (N + 1)
        else J * (N + N - 1) + N + K * (N + 1) + (N - 1) + i)
      (J * (N + N - 1) + N + K * (N + 1) + i + 1))) ++
    serClauses (eqCl (if N - 1 = 0 then J * (N + N - 1) + N + K * (N + 1)
      else J * (N + N - 1) + N + K * (N + 1) + (N - 1) + (N - 1))
      (K * (N + 1) - K + N + J) 0)) := by
  set Q := J * (N + N - 1) + N + K * (N + 1) with hQ
  have hP : ∀ i, prodVar N K J i = Q + i := by
    intro i
    simp only [prodVar, hQ]
    rw [show 2 * N - 1 = N + N - 1 by omega]
    ring
  have hR : rhsVar N K J = K * (N + 1) - K + N + J := by
    simp only [rhsVar]
    have : K * (N + 1) = K * N + K := by ring
    omega
  have hC : ∀ i, coefVar N J i = J * N + N + i := by
    intro i
    simp only [coefVar]
    ring
  have hA : ∀ i, andCl (prodVar N K J i) (coefVar N J i) i (rhsVar N K J) =
      andCl (Q + i) (J * N + N + i) i (K * (N + 1) - K + N + J) := by
    intro i
    rw [hP, hC, hR]
  have hX : ∀ i, xorCl (sumVar N K J (i + 1)) (sumVar N K J i) (prodVar N K J (i + 1)) =
      xorCl (Q + (N - 1) + i + 1) (if i = 0 then Q else Q + (N - 1) + i) (Q + i + 1) := by
    intro i
    have e1 : sumVar N K J (i + 1) = Q + (N - 1) + i + 1 := by
      simp only [sumVar, Nat.add_one_ne_zero, ↓reduceIte, hP]
      omega
    have e2 : sumVar N K J i = if i = 0 then Q else Q + (N - 1) + i := by
      unfold sumVar
      split_ifs <;> simp [hP]
      omega
    have e3 : prodVar N K J (i + 1) = Q + i + 1 := by
      rw [hP]
      omega
    rw [e1, e2, e3]
  have hE : eqCl (sumVar N K J (N - 1)) (rhsVar N K J) 0 =
      eqCl (if N - 1 = 0 then Q else Q + (N - 1) + (N - 1)) (K * (N + 1) - K + N + J) 0 := by
    have e1 : sumVar N K J (N - 1) = if N - 1 = 0 then Q else Q + (N - 1) + (N - 1) := by
      unfold sumVar
      split_ifs <;> simp [hP]
      omega
    rw [e1, hR]
  simp only [checkCl, hA, hX, hE, serClauses_append, serClauses_flatMap, List.append_assoc]

namespace Cmd

def ckA : Cmd TR (Fin 3) :=
  chain (times .q .j .g .t) [.add .q .n, .add .q .p, mov .r .p, .sub .r .k, .add .r .n,
    .add .r .j, times .a .j .n .t, .add .a .n]

def ckB : Cmd TR (Fin 3) :=
  chain eqB [mov .i .e, mov .s .e, .rep .s (.seq (.subC .i 1) xorB), mov .i .n, mov .s .n,
    .rep .s (.seq (.subC .i 1) andB)]

def ckC : Cmd TR (Fin 3) := chain (.clr .q) [.clr .r, .clr .a, .clr .i]

def checkB : Cmd TR (Fin 3) := chain ckA [ckB, ckC]

theorem eval_ckA (s : St TR (Fin 3)) (ht : s.regs .t = 0) :
    eval ckA s = { s with regs := (Function.update (Function.update (Function.update s.regs .q
      (s.regs .j * s.regs .g + s.regs .n + s.regs .p)) .r
        (s.regs .p - s.regs .k + s.regs .n + s.regs .j)) .a
          (s.regs .j * s.regs .n + s.regs .n)) } := by
  have t1 := eval_times (R := TR) (Q := Fin 3) (r := .q) (a := .j) (b := .g) (c := .t)
    (by decide) (by decide) (by decide) (by decide)
  have t2 := eval_times (R := TR) (Q := Fin 3) (r := .a) (a := .j) (b := .n) (c := .t)
    (by decide) (by decide) (by decide) (by decide)
  refine St.eq_of (fun ρ => ?_) (fun κ => ?_) ?_ ?_
  · cases ρ <;> simp [ckA, chain, mov, eval, t1, t2, ht]
  all_goals simp [ckA, chain, mov, eval, t1, t2]

def xorP (Q E : ℕ) (st : St TR (Fin 3)) : Prop :=
  st.regs .w = 1 ∧ st.regs .z = 0 ∧ st.regs .l = 3 ∧ st.regs .b = 0 ∧ st.regs .d = 0 ∧
    st.regs .f = 0 ∧ st.regs .q = Q ∧ st.regs .e = E

def andP (Q A Rv : ℕ) (st : St TR (Fin 3)) : Prop :=
  st.regs .w = 1 ∧ st.regs .z = 0 ∧ st.regs .l = 3 ∧ st.regs .b = 0 ∧ st.regs .d = 0 ∧
    st.regs .q = Q ∧ st.regs .a = A ∧ st.regs .r = Rv

def xorX (Q E j : ℕ) : List ℕ :=
  serClauses (xorCl (Q + E + j + 1) (if j = 0 then Q else Q + E + j) (Q + j + 1))

def andX (Q A Rv j : ℕ) : List ℕ := serClauses (andCl (Q + j) (A + j) j Rv)

theorem checkCl_ser' (N K J : ℕ) : serClauses (checkCl N K J) =
    (List.range N).flatMap (andX (J * (N + N - 1) + N + K * (N + 1)) (J * N + N)
      (K * (N + 1) - K + N + J)) ++
    ((List.range (N - 1)).flatMap (xorX (J * (N + N - 1) + N + K * (N + 1)) (N - 1)) ++
    serClauses (eqCl (if N - 1 = 0 then J * (N + N - 1) + N + K * (N + 1)
      else J * (N + N - 1) + N + K * (N + 1) + (N - 1) + (N - 1))
      (K * (N + 1) - K + N + J) 0)) := by
  rw [checkCl_ser]
  rfl

theorem xor_hb (Q E : ℕ) (st : St TR (Fin 3)) (h : xorP Q E st) :
    eval xorB st = prep st 1 (xorX Q E (st.regs .i)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  rw [eval_xorB st h1 h2 h3 h4 h5 h6, h7, h8]
  rfl

theorem and_hb (Q A Rv : ℕ) (st : St TR (Fin 3)) (h : andP Q A Rv st) :
    eval andB st = prep st 1 (andX Q A Rv (st.regs .i)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  rw [eval_andB st h1 h2 h3 h4 h5, h6, h7, h8]
  rfl

theorem eval_xor_loop (Q E : ℕ) (st : St TR (Fin 3)) (h : xorP Q E st)
    (hi : st.regs .i = st.regs .s) :
    eval (.rep .s (.seq (.subC .i 1) xorB)) st = { st with
      regs := Function.update (Function.update st.regs .s 0) .i 0
      lists := Function.update st.lists 1
        ((List.range (st.regs .s)).flatMap (xorX Q E) ++ st.lists 1) } := by
  have := eval_rep_idx xorB .s .i (by decide) 1 (xorP Q E) (xorX Q E) 0
    (fun s k h => by simpa [xorP] using h) (fun s k h => by simpa [xorP] using h)
    (fun s l h => h) (xor_hb Q E) st h (by simpa using hi)
  simpa using this

theorem eval_and_loop (Q A Rv : ℕ) (st : St TR (Fin 3)) (h : andP Q A Rv st)
    (hi : st.regs .i = st.regs .s) :
    eval (.rep .s (.seq (.subC .i 1) andB)) st = { st with
      regs := Function.update (Function.update st.regs .s 0) .i 0
      lists := Function.update st.lists 1
        ((List.range (st.regs .s)).flatMap (andX Q A Rv) ++ st.lists 1) } := by
  have := eval_rep_idx andB .s .i (by decide) 1 (andP Q A Rv) (andX Q A Rv) 0
    (fun s k h => by simpa [andP] using h) (fun s k h => by simpa [andP] using h)
    (fun s l h => h) (and_hb Q A Rv) st h (by simpa using hi)
  simpa using this

def ckP (N K : ℕ) (st : St TR (Fin 3)) : Prop :=
  st.regs .n = N ∧ st.regs .g = N + N - 1 ∧ st.regs .e = N - 1 ∧ st.regs .k = K ∧
    st.regs .p = K * (N + 1) ∧ st.regs .w = 1 ∧ st.regs .z = 0 ∧ st.regs .l = 3 ∧
    st.regs .q = 0 ∧ st.regs .r = 0 ∧ st.regs .a = 0 ∧ st.regs .b = 0 ∧ st.regs .d = 0 ∧
    st.regs .f = 0 ∧ st.regs .i = 0 ∧ st.regs .t = 0 ∧ st.regs .s = 0

theorem eval_checkB (N K : ℕ) (s : St TR (Fin 3)) (hs : ckP N K s) :
    eval checkB s = prep s 1 (serClauses (checkCl N K (s.regs .j))) := by
  obtain ⟨hn, hg, he, hk, hp, hw, hzr, hl, hq, hr, ha, hb, hd, hf, hi, ht, hs0⟩ := hs
  show eval ckC (eval (.rep .s (.seq (.subC .i 1) andB)) (eval (mov .s .n) (eval (mov .i .n)
    (eval (.rep .s (.seq (.subC .i 1) xorB)) (eval (mov .s .e) (eval (mov .i .e)
      (eval eqB (eval ckA s)))))))) = _
  rw [eval_ckA s ht]
  rw [eval_eqB _ (by simp [hw]) (by simp [hzr]) (by simp [hl]) (by simp [hb])]
  rw [eval_mov (r := TR.i) (a := TR.e) (by decide)]
  rw [eval_mov (r := TR.s) (a := TR.e) (by decide)]
  rw [eval_xor_loop (s.regs .j * s.regs .g + s.regs .n + s.regs .p) (s.regs .e) _
    (by simp [xorP, prep, hw, hzr, hl, hb, hd, hf]) (by simp)]
  rw [eval_mov (r := TR.i) (a := TR.n) (by decide)]
  rw [eval_mov (r := TR.s) (a := TR.n) (by decide)]
  rw [eval_and_loop (s.regs .j * s.regs .g + s.regs .n + s.regs .p)
    (s.regs .j * s.regs .n + s.regs .n) (s.regs .p - s.regs .k + s.regs .n + s.regs .j) _
    (by simp [andP, prep, hw, hzr, hl, hb, hd]) (by simp)]
  refine St.eq_of (fun ρ => ?_) (fun κ => ?_) ?_ ?_
  · cases ρ <;> simp [ckC, chain, eval, prep, hq, hr, ha, hi, hs0]
  · by_cases hx : κ = 1
    · subst hx
      simp [ckC, chain, eval, prep, checkCl_ser', hn, hg, he, hk, hp]
    · simp [ckC, chain, eval, prep, hx]
  all_goals simp [ckC, chain, eval, prep]

def trA : Cmd TR (Fin 3) :=
  chain (mov .k .x) [.addC .k 1, times .p .k .h .t, mov .y .p, plus .v .n .p]

def trB : Cmd TR (Fin 3) :=
  chain (.rep .y (.seq (.subC .v 1) pinB)) [.clr .v, .push 1 .p, mov .j .k, mov .y .k,
    .rep .y (.seq (.subC .j 1) checkB), .copy 0 1]

def trC : Cmd TR (Fin 3) :=
  chain (times .v .k .c .t) [.add .v .m, .push 1 .v, .clr .v, times .v .k .g .t, .add .v .n,
    .add .v .p, .push 1 .v, .clr .v, .clr .k, .clr .p, .clr .y, .clr .j]

def roundB : Cmd TR (Fin 3) := chain trA [trB, trC]

def trV (N Mm : ℕ) : TR → ℕ
  | .n => N
  | .m => Mm
  | .g => N + N - 1
  | .e => N - 1
  | .h => N + 1
  | .c => checkLen N
  | .w => 1
  | .l => 3
  | .u => 80
  | _ => 0

def trP (N Mm : ℕ) (st : St TR (Fin 3)) : Prop :=
  ∀ ρ, ρ ≠ .u → ρ ≠ .x → ρ ≠ .o → st.regs ρ = trV N Mm ρ

theorem eval_trA (N Mm : ℕ) (s : St TR (Fin 3)) (hs : trP N Mm s) :
    eval trA s = { s with regs := (Function.update (Function.update (Function.update
      (Function.update s.regs .k (s.regs .x + 1)) .p ((s.regs .x + 1) * (N + 1))) .y
        ((s.regs .x + 1) * (N + 1))) .v (N + (s.regs .x + 1) * (N + 1))) } := by
  have t1 := eval_times (R := TR) (Q := Fin 3) (r := .p) (a := .k) (b := .h) (c := .t)
    (by decide) (by decide) (by decide) (by decide)
  have hh := hs .h (by decide) (by decide) (by decide)
  have ht := hs .t (by decide) (by decide) (by decide)
  have hn := hs .n (by decide) (by decide) (by decide)
  simp only [trV] at hh ht hn
  refine St.eq_of (fun ρ => ?_) (fun κ => ?_) ?_ ?_
  · cases ρ <;> simp [trA, chain, mov, plus, eval, t1, hh, ht, hn]
  all_goals simp [trA, chain, mov, plus, eval, t1]

theorem eval_trB (N K : ℕ) (s : St TR (Fin 3)) (hs : ckP N K s) (hy : s.regs .y = K * (N + 1))
    (hv : s.regs .v = N + K * (N + 1)) :
    eval trB s = { s with
      regs := Function.update (Function.update (Function.update s.regs .y 0) .j 0) .v 0
      lists := Function.update s.lists 1 (s.lists 0 ++
        ((List.range K).flatMap (fun j => serClauses (checkCl N K j)) ++
          K * (N + 1) :: (List.range (K * (N + 1))).map (N + ·)) ++ s.lists 1) } := by
  show eval (.copy 0 1) (eval (.rep .y (.seq (.subC .j 1) checkB)) (eval (mov .y .k)
    (eval (mov .j .k) (eval (.push 1 .p) (eval (.clr .v)
      (eval (.rep .y (.seq (.subC .v 1) pinB)) s)))))) = _
  rw [eval_rep_idx pinB .y .v (by decide) 1 (fun _ => True) (fun v => [v]) N
    (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => trivial)
    (fun st _ => eval_pinB st) s trivial (by rw [hv, hy])]
  rw [eval_mov (r := TR.j) (a := TR.k) (by decide)]
  rw [eval_mov (r := TR.y) (a := TR.k) (by decide)]
  rw [eval_rep_idx checkB .y .j (by decide) 1 (ckP N K) (fun j => serClauses (checkCl N K j)) 0
    (fun st k h => by simpa [ckP] using h) (fun st k h => by simpa [ckP] using h)
    (fun st l h => h) (fun st h => eval_checkB N K st h) _ (by simpa [ckP, eval] using hs)
    (by simp)]
  refine St.eq_of (fun ρ => ?_) (fun κ => ?_) ?_ ?_
  · cases ρ <;> simp [eval, hs.2.2.2.1]
  · by_cases hx : κ = 1
    · subst hx
      simp [eval, hs.2.2.2.1, hs.2.2.2.2.1, hy, flatMap_single_map]
    · simp [eval, hx]
  all_goals simp [eval]

theorem trP_facts (N Mm : ℕ) (s : St TR (Fin 3)) (hs : trP N Mm s) :
    s.regs .n = N ∧ s.regs .m = Mm ∧ s.regs .g = N + N - 1 ∧ s.regs .e = N - 1 ∧
      s.regs .h = N + 1 ∧ s.regs .c = checkLen N ∧ s.regs .w = 1 ∧ s.regs .z = 0 ∧
      s.regs .l = 3 ∧ s.regs .k = 0 ∧ s.regs .p = 0 ∧ s.regs .y = 0 ∧ s.regs .j = 0 ∧
      s.regs .q = 0 ∧ s.regs .r = 0 ∧ s.regs .a = 0 ∧ s.regs .b = 0 ∧ s.regs .d = 0 ∧
      s.regs .f = 0 ∧ s.regs .i = 0 ∧ s.regs .v = 0 ∧ s.regs .t = 0 ∧ s.regs .s = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩ <;> exact hs _ (by decide) (by decide) (by decide)

theorem eval_roundB (N Mm : ℕ) (s : St TR (Fin 3)) (hs : trP N Mm s) :
    eval roundB s = prep s 1 (rawRound N Mm (s.lists 0) (s.regs .x + 1)) := by
  obtain ⟨hn, hm, hg, he, hh, hc, hw, hzr, hl, hk, hp, hy, hj, hq, hr, ha, hb, hd, hf, hi, hv,
    ht, hs0⟩ := trP_facts N Mm s hs
  show eval trC (eval trB (eval trA s)) = _
  rw [eval_trA N Mm s hs]
  rw [eval_trB N (s.regs .x + 1) _ (by simp [ckP, hn, hg, he, hw, hzr, hl, hq, hr, ha, hb, hd, hf,
    hi, ht, hs0]) (by simp) (by simp)]
  have t1 := eval_times (R := TR) (Q := Fin 3) (r := .v) (a := .k) (b := .c) (c := .t)
    (by decide) (by decide) (by decide) (by decide)
  have t2 := eval_times (R := TR) (Q := Fin 3) (r := .v) (a := .k) (b := .g) (c := .t)
    (by decide) (by decide) (by decide) (by decide)
  refine St.eq_of (fun ρ => ?_) (fun κ => ?_) ?_ ?_
  · cases ρ <;> simp [trC, chain, eval, t1, t2, prep, hk, hp, hy, hj, hv, ht]
  · by_cases hx : κ = 1
    · subst hx
      simp [trC, chain, eval, t1, t2, prep, rawRound, hn, hm, hg, hc]
    · simp [trC, chain, eval, t1, t2, prep, hx]
  all_goals simp [trC, chain, eval, t1, t2, prep]

def outerB : Cmd TR (Fin 3) :=
  chain (mov .x .h) [mov .o .h, .rep .o (.seq (.subC .x 1) roundB)]

theorem eval_outerB (N Mm : ℕ) (s : St TR (Fin 3)) (hs : trP N Mm s) (hx : s.regs .x = 0)
    (ho : s.regs .o = 0) :
    eval outerB s = prep s 1 ((List.range (N + 1)).flatMap
      (fun κ => rawRound N Mm (s.lists 0) (κ + 1))) := by
  have hh := (trP_facts N Mm s hs).2.2.2.2.1
  show eval (.rep .o (.seq (.subC .x 1) roundB)) (eval (mov .o .h) (eval (mov .x .h) s)) = _
  have s2 : eval (mov .o .h) (eval (mov .x .h) s) = { s with regs :=
      (Function.update (Function.update s.regs .x (N + 1)) .o (N + 1)) } := by
    rw [eval_mov (by decide), eval_mov (by decide)]
    simp [hh]
  rw [s2]
  rw [eval_rep_idx roundB .o .x (by decide) 1 (fun st => trP N Mm st ∧ st.lists 0 = s.lists 0)
    (fun κ => rawRound N Mm (s.lists 0) (κ + 1)) 0
    (fun st k h => ⟨fun ρ h1 h2 h3 => by simpa [h3] using h.1 ρ h1 h2 h3, h.2⟩)
    (fun st k h => ⟨fun ρ h1 h2 h3 => by simpa [h2] using h.1 ρ h1 h2 h3, h.2⟩)
    (fun st l h => ⟨h.1, by simpa using h.2⟩)
    (fun st h => by rw [eval_roundB N Mm st h.1, h.2])
    ({ s with regs := (Function.update (Function.update s.regs .x (N + 1)) .o (N + 1)) })
    ⟨fun ρ h1 h2 h3 => by simpa [h2, h3] using hs ρ h1 h2 h3, rfl⟩ (by simp)]
  refine St.eq_of (fun ρ => ?_) (fun κ => ?_) rfl rfl
  · by_cases h : ρ = .x
    · subst h
      simp [prep, hx]
    · by_cases h' : ρ = .o
      · subst h'
        simp [prep, ho]
      · simp [prep, h, h']
  · by_cases h : κ = 1
    · subst h
      simp [prep]
    · simp [prep, h]

def trInit : Cmd TR (Fin 3) :=
  chain (.pop .n 0) [.pop .m 0, plus .g .n .n, .subC .g 1, mov .e .n, .subC .e 1, mov .h .n,
    .addC .h 1, mov .c .n, .add .c .n, .add .c .n, .add .c .n, .add .c .n, .add .c .e,
    .add .c .e, .add .c .e, .add .c .e, .addC .c 4, setC .w 1, setC .l 3, setC .u 80]

def trFin : Cmd TR (Fin 3) := chain (setC .b 80) [times .v .b .h .t, .push 1 .v]

def trPre : Cmd TR (Fin 3) := chain trInit [.rep .u outerB, trFin]

theorem trInit_regs (l : List ℕ) :
    (eval trInit (load 0 (encNats l))).regs = trV (l.headD 0) (l.tail.headD 0) := by
  funext ρ
  cases ρ <;> simp [trInit, chain, eval, plus, mov, setC, load, parse_encNats, trV, checkLen]

theorem trInit_lists (l : List ℕ) :
    (eval trInit (load 0 (encNats l))).lists 0 = l.tail.tail ∧
      (eval trInit (load 0 (encNats l))).lists 1 = [] := by
  constructor <;> simp [trInit, chain, eval, plus, mov, setC, load, parse_encNats]

def trBlock (N Mm : ℕ) (body : List ℕ) : List ℕ :=
  (List.range 80).flatMap (fun _ => (List.range (N + 1)).flatMap
    (fun κ => rawRound N Mm body (κ + 1)))

theorem trPre_lists (l : List ℕ) :
    (eval trPre (load 0 (encNats l))).lists 1 =
      80 * (l.headD 0 + 1) ::
        trBlock (l.headD 0) (l.tail.headD 0) l.tail.tail := by
  have r0 := trInit_regs l
  obtain ⟨l0, l1⟩ := trInit_lists l
  show (eval trFin (eval (.rep .u outerB) (eval trInit (load 0 (encNats l))))).lists 1 = _
  generalize eval trInit (load 0 (encNats l)) = s₀ at r0 l0 l1 ⊢
  generalize l.headD 0 = N at r0 ⊢
  generalize l.tail.headD 0 = Mm at r0 ⊢
  have hP : trP N Mm s₀ := fun ρ _ _ _ => by rw [r0]
  have hu : s₀.regs .u = 80 := by rw [r0]; rfl
  have e1 : eval (.rep .u outerB) s₀ = { s₀ with
      regs := Function.update s₀.regs .u 0
      lists := Function.update s₀.lists 1 ((List.range (s₀.regs .u)).flatMap
        (fun _ => (List.range (N + 1)).flatMap (fun κ => rawRound N Mm l.tail.tail (κ + 1))) ++
          s₀.lists 1) } :=
    eval_rep_prep outerB .u 1
      (fun st => trP N Mm st ∧ st.regs .x = 0 ∧ st.regs .o = 0 ∧ st.lists 0 = l.tail.tail)
      (fun _ => (List.range (N + 1)).flatMap (fun κ => rawRound N Mm l.tail.tail (κ + 1)))
      (fun st k h => ⟨fun ρ h1 h2 h3 => by simpa [h1] using h.1 ρ h1 h2 h3, by simpa using h.2.1,
        by simpa using h.2.2.1, h.2.2.2⟩)
      (fun st k h => ⟨h.1, h.2.1, h.2.2.1, by simpa using h.2.2.2⟩)
      (fun st h => by rw [eval_outerB N Mm st h.1 h.2.1 h.2.2.1, h.2.2.2]) s₀
      ⟨hP, by rw [r0]; rfl, by rw [r0]; rfl, l0⟩
  have t1 := eval_times (R := TR) (Q := Fin 3) (r := .v) (a := .b) (b := .h) (c := .t)
    (by decide) (by decide) (by decide) (by decide)
  rw [e1, hu]
  simp [trFin, chain, eval, t1, setC, l1, trBlock, r0, trV]

end Cmd

theorem flatMap_range_mul (a b : ℕ) (f : ℕ → List ℕ) :
    (List.range (a * b)).flatMap f =
      (List.range a).flatMap (fun i => (List.range b).flatMap (fun j => f (i * b + j))) := by
  induction a with
  | zero => simp
  | succ a ih =>
      rw [Nat.succ_mul, List.range_add, List.flatMap_append, ih, List.range_succ,
        List.flatMap_append]
      simp [List.flatMap_map]

theorem flatMap_congr_mem {α β : Type} (l : List α) (f g : α → List β)
    (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.flatMap_cons]
      rw [h a (by simp), ih (fun b hb => h b (by simp [hb]))]

theorem serRounds_eq (n : ℕ) (F : CNF) :
    serRounds (roundList n F) = 80 * (n + 1) :: Cmd.trBlock n F.length (serClauses F) := by
  simp only [serRounds, roundList, roundCount, List.length_map, List.length_range,
    List.flatMap_map, Cmd.trBlock]
  congr 1
  rw [flatMap_range_mul]
  refine flatMap_congr_mem _ _ _ (fun i _ => flatMap_congr_mem _ _ _ (fun j hj => ?_))
  rw [List.mem_range] at hj
  simp only [roundOf, rand_mod i n j hj, rawRound_eq]

theorem roundList_spec (n : ℕ) (F : CNF) :
    (Cmd.eval Cmd.trPre (Cmd.load 0 (encNats (n :: serCNF F)))).lists 1 =
      serRounds (roundList n F) := by
  rw [Cmd.trPre_lists, serRounds_eq]
  rfl

namespace Cmd

section TimesCost

variable {R Q : Type} [DecidableEq R] [DecidableEq Q]

theorem times_cost_loop {r a c : R} (hra : r ≠ a) (hcr : c ≠ r) (hca : c ≠ a) (s : St R Q) :
    ∀ n X, repCost (eval (.add r a)) (cost (.add r a)) c n
      { s with regs := Function.update (Function.update s.regs c n) r X } =
        n * (4 * s.regs a + 3) + 1
  | 0, _ => by simp [repCost]
  | n + 1, X => by
      have e1 : eval (.add r a) ({ s with regs := (Function.update
          (Function.update (Function.update s.regs c (n + 1)) r X) c n) } : St R Q) =
          { s with regs := Function.update (Function.update s.regs c n) r (X + s.regs a) } := by
        refine St.eq_of (fun x => ?_) (fun _ => rfl) rfl rfl
        upd_fin
      have e2 : cost (.add r a) ({ s with regs := (Function.update
          (Function.update (Function.update s.regs c (n + 1)) r X) c n) } : St R Q) =
          4 * s.regs a + 2 := by
        simp [cost, Ne.symm hra, Ne.symm hca]
      simp only [repCost]
      rw [e1, e2, times_cost_loop hra hcr hca s n (X + s.regs a)]
      ring

theorem cost_times_eq {r a b c : R} (hcb : c ≠ b) (hra : r ≠ a) (hcr : c ≠ r) (hca : c ≠ a)
    (s : St R Q) : cost (times r a b c) s = 2 * s.regs c + 4 * s.regs b + 3 +
      (2 * s.regs r + 1) + (s.regs b * (4 * s.regs a + 3) + 1) := by
  have h0 : eval (.clr r) (eval (mov c b) s) =
      { s with regs := Function.update (Function.update s.regs c (s.regs b)) r 0 } := by
    rw [eval_mov hcb]
    rfl
  have h1 : cost (.clr r) (eval (mov c b) s) = 2 * s.regs r + 1 := by
    rw [eval_mov hcb, cost_clr]
    simp [Ne.symm hcr]
  rw [times, cost_seq, cost_seq, cost_mov_eq hcb, h1, h0, cost_rep]
  have e : (({ s with regs := Function.update (Function.update s.regs c (s.regs b)) r 0 } :
      St R Q).regs c) = s.regs b := by
    simp [hcr]
  rw [e, times_cost_loop hra hcr hca s]
  ring

end TimesCost

theorem cost_pinB (s : St TR (Fin 3)) : cost pinB s = 1 + (4 * s.regs .v + 2) := rfl

theorem cost_andB (s : St TR (Fin 3)) (hw : s.regs .w = 1) (hzr : s.regs .z = 0)
    (hl : s.regs .l = 3) (hb : s.regs .b = 0) (hd : s.regs .d = 0) :
    cost andB s ≤ 100 * (s.regs .q + s.regs .a + s.regs .i + s.regs .r) + 300 := by
  simp [andB, pushCl, chain, plus, mov, cost, eval, hw, hzr, hl, hb, hd]
  omega

theorem cost_xorB (s : St TR (Fin 3)) (hw : s.regs .w = 1) (hzr : s.regs .z = 0)
    (hl : s.regs .l = 3) (hb : s.regs .b = 0) (hd : s.regs .d = 0) (hf : s.regs .f = 0) :
    cost xorB s ≤ 100 * (s.regs .q + s.regs .e + s.regs .i) + 300 := by
  show cost xorA s + cost xorC (eval xorA s) ≤ _
  rw [eval_xorA]
  by_cases hi : s.regs .i = 0
  · simp [xorA, xorC, pushCl, chain, plus, mov, cost, eval, hw, hzr, hl, hb, hd, hf, hi]
    omega
  · simp [xorA, xorC, pushCl, chain, plus, mov, cost, eval, hw, hzr, hl, hb, hd, hf, hi]
    omega

theorem cost_eqB (s : St TR (Fin 3)) (hw : s.regs .w = 1) (hzr : s.regs .z = 0)
    (hl : s.regs .l = 3) (hb : s.regs .b = 0) :
    cost eqB s ≤ 100 * (s.regs .q + s.regs .e + s.regs .r) + 300 := by
  by_cases he : s.regs .e = 0
  · simp [eqB, pushCl, chain, plus, mov, cost, eval, hw, hzr, hl, hb, he]
    omega
  · simp [eqB, pushCl, chain, plus, mov, cost, eval, hw, hzr, hl, hb, he]
    omega


def ckQ (N K J : ℕ) (st : St TR (Fin 3)) : Prop :=
  st.regs .q = J * (N + N - 1) + N + K * (N + 1) ∧ st.regs .r = K * (N + 1) - K + N + J ∧
    st.regs .a = J * N + N ∧ st.regs .e = N - 1 ∧ st.regs .n = N ∧ st.regs .w = 1 ∧
    st.regs .z = 0 ∧ st.regs .l = 3 ∧ st.regs .b = 0 ∧ st.regs .d = 0 ∧ st.regs .f = 0 ∧
    st.regs .i = 0 ∧ st.regs .s = 0

theorem ckA_arith (N K J P : ℕ) (hN : N + 1 ≤ P) (hK : K ≤ P) (hJ : J < K) :
    (N + N - 1) * (4 * J + 3) ≤ 8 * P ^ 2 + 6 * P ∧ N * (4 * J + 3) ≤ 4 * P ^ 2 + 3 * P ∧
      K * (N + 1) ≤ P ^ 2 ∧ P ≤ P ^ 2 := by
  have a1 := Nat.mul_le_mul (show N + N - 1 ≤ 2 * P by omega)
    (show 4 * J + 3 ≤ 4 * P + 3 by omega)
  have a2 := Nat.mul_le_mul (show N ≤ P by omega) (show 4 * J + 3 ≤ 4 * P + 3 by omega)
  have a3 := Nat.mul_le_mul hK hN
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

theorem tri_ckA (N K J P : ℕ) (hN : N + 1 ≤ P) (hK : K ≤ P) (hJ : J < K) :
    Tri (fun s => ckP N K s ∧ s.regs .j = J) (ckQ N K J) ckA (100 * P ^ 2) := by
  intro s ⟨hs, hj⟩
  obtain ⟨hn, hg, he, hk, hp, hw, hzr, hl, hq, hr, ha, hb, hd, hf, hi, ht, hs0⟩ := hs
  have t1 := eval_times (R := TR) (Q := Fin 3) (r := .q) (a := .j) (b := .g) (c := .t)
    (by decide) (by decide) (by decide) (by decide)
  have c1 := cost_times_eq (R := TR) (Q := Fin 3) (r := .q) (a := .j) (b := .g) (c := .t)
    (by decide) (by decide) (by decide) (by decide)
  have c2 := cost_times_eq (R := TR) (Q := Fin 3) (r := .a) (a := .j) (b := .n) (c := .t)
    (by decide) (by decide) (by decide) (by decide)
  have t2 := eval_times (R := TR) (Q := Fin 3) (r := .a) (a := .j) (b := .n) (c := .t)
    (by decide) (by decide) (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · rw [eval_ckA s ht]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [hn, hg, he, hk, hp, hw, hzr, hl, hb, hd, hf, hi, hj, hs0]
  · obtain ⟨h1, h2, h3, h4⟩ := ckA_arith N K J P hN hK hJ
    simp [ckA, chain, cost, eval, mov, c1, c2, t1, t2, hn, hg, hk, hp, hq, hr, ha, ht, hj]
    omega

def ckX (Q A Rv N : ℕ) (st : St TR (Fin 3)) : Prop :=
  xorP Q (N - 1) st ∧ st.regs .a = A ∧ st.regs .r = Rv ∧ st.regs .n = N

def ckY (Q A Rv N : ℕ) (st : St TR (Fin 3)) : Prop :=
  andP Q A Rv st ∧ st.regs .e = N - 1 ∧ st.regs .f = 0 ∧ st.regs .n = N

theorem tri_ckB (N K J Q A Rv : ℕ) (hQ : Q = J * (N + N - 1) + N + K * (N + 1))
    (hR : Rv = K * (N + 1) - K + N + J) (hA : A = J * N + N) :
    Tri (ckQ N K J) (ckQ N K J) ckB
      (100 * (Q + (N - 1) + Rv) + 300 + ((4 * (N - 1) + 3) + ((4 * (N - 1) + 3) +
        (((N - 1) * (100 * (Q + (N - 1) + (N - 1)) + 300 + 1 + 1) + 1) + ((4 * N + 3) +
          ((4 * N + 3) + (N * (100 * (Q + A + N + Rv) + 300 + 1 + 1) + 1))))))) := by
  subst hQ hR hA
  have T1 : Tri (ckQ N K J) (ckQ N K J) eqB (100 * ((J * (N + N - 1) + N + K * (N + 1)) +
      (N - 1) + (K * (N + 1) - K + N + J)) + 300) := by
    intro s hs
    obtain ⟨hq, hr, ha, he, hn, hw, hzr, hl, hb, hd, hf, hi, hs0⟩ := hs
    refine ⟨?_, ?_⟩
    · rw [eval_eqB s hw hzr hl hb]
      exact ⟨hq, hr, ha, he, hn, hw, hzr, hl, hb, hd, hf, hi, hs0⟩
    · have := cost_eqB s hw hzr hl hb
      rw [hq, he, hr] at this
      exact this
  have T2 : Tri (ckQ N K J) (fun s => ckX (J * (N + N - 1) + N + K * (N + 1)) (J * N + N)
      (K * (N + 1) - K + N + J) N s ∧ s.regs .i = N - 1 ∧ s.regs .s = 0) (mov .i .e)
      (4 * (N - 1) + 3) := by
    intro s hs
    obtain ⟨hq, hr, ha, he, hn, hw, hzr, hl, hb, hd, hf, hi, hs0⟩ := hs
    refine ⟨?_, ?_⟩
    · rw [eval_mov (by decide)]
      simp [ckX, xorP, hq, hr, ha, he, hn, hw, hzr, hl, hb, hd, hf, hs0]
    · rw [cost_mov_eq (by decide), hi, he]
      omega
  have T3 : Tri (fun s => ckX (J * (N + N - 1) + N + K * (N + 1)) (J * N + N)
      (K * (N + 1) - K + N + J) N s ∧ s.regs .i = N - 1 ∧ s.regs .s = 0)
      (fun s => ckX (J * (N + N - 1) + N + K * (N + 1)) (J * N + N)
        (K * (N + 1) - K + N + J) N s ∧ s.regs .i = N - 1 ∧ s.regs .s = N - 1) (mov .s .e)
      (4 * (N - 1) + 3) := by
    intro s ⟨hs, hi, hs0⟩
    refine ⟨?_, ?_⟩
    · rw [eval_mov (by decide)]
      obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, ha, hr, hn⟩ := hs
      simp [ckX, xorP, h1, h2, h3, h4, h5, h6, h7, h8, ha, hr, hn, hi]
    · rw [cost_mov_eq (by decide), hs0, hs.1.2.2.2.2.2.2.2]
      omega
  have T4 : Tri (fun s => ckX (J * (N + N - 1) + N + K * (N + 1)) (J * N + N)
      (K * (N + 1) - K + N + J) N s ∧ s.regs .i = N - 1 ∧ s.regs .s = N - 1)
      (fun s => ckX (J * (N + N - 1) + N + K * (N + 1)) (J * N + N)
        (K * (N + 1) - K + N + J) N s ∧ s.regs .i = 0 ∧ s.regs .s = 0)
      (.rep .s (.seq (.subC .i 1) xorB))
      ((N - 1) * (100 * ((J * (N + N - 1) + N + K * (N + 1)) + (N - 1) + (N - 1)) + 300 + 1 +
        1) + 1) := by
    intro s ⟨hs, hi, hs1⟩
    refine ⟨?_, ?_⟩
    · rw [eval_xor_loop _ _ s hs.1 (by omega)]
      obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, ha, hr, hn⟩ := hs
      simp [ckX, xorP, h1, h2, h3, h4, h5, h6, h7, h8, ha, hr, hn]
    · have := cost_rep_idx xorB .s .i (by decide) 1
        (xorP (J * (N + N - 1) + N + K * (N + 1)) (N - 1))
        (xorX (J * (N + N - 1) + N + K * (N + 1)) (N - 1)) 0
        (fun s k h => by simpa [xorP] using h) (fun s k h => by simpa [xorP] using h)
        (fun s l h => h) (xor_hb _ _)
        (100 * ((J * (N + N - 1) + N + K * (N + 1)) + (N - 1) + (N - 1)) + 300) (N - 1)
        (fun st h hlt => by
          have := cost_xorB st h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
          rw [h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2] at this
          omega) s hs.1 (by omega) (by omega)
      rw [hs1] at this
      exact this
  have T5 : Tri (fun s => ckX (J * (N + N - 1) + N + K * (N + 1)) (J * N + N)
      (K * (N + 1) - K + N + J) N s ∧ s.regs .i = 0 ∧ s.regs .s = 0)
      (fun s => ckY (J * (N + N - 1) + N + K * (N + 1)) (J * N + N)
        (K * (N + 1) - K + N + J) N s ∧ s.regs .i = N ∧ s.regs .s = 0) (mov .i .n)
      (4 * N + 3) := by
    intro s ⟨hs, hi, hs0⟩
    obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, ha, hr, hn⟩ := hs
    refine ⟨?_, ?_⟩
    · rw [eval_mov (by decide)]
      simp [ckY, andP, h1, h2, h3, h4, h5, h6, h7, h8, ha, hr, hn, hs0]
    · rw [cost_mov_eq (by decide), hi, hn]
      omega
  have T6 : Tri (fun s => ckY (J * (N + N - 1) + N + K * (N + 1)) (J * N + N)
      (K * (N + 1) - K + N + J) N s ∧ s.regs .i = N ∧ s.regs .s = 0)
      (fun s => ckY (J * (N + N - 1) + N + K * (N + 1)) (J * N + N)
        (K * (N + 1) - K + N + J) N s ∧ s.regs .i = N ∧ s.regs .s = N) (mov .s .n)
      (4 * N + 3) := by
    intro s ⟨hs, hi, hs0⟩
    refine ⟨?_, ?_⟩
    · rw [eval_mov (by decide)]
      obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, he, hf, hn⟩ := hs
      simp [ckY, andP, h1, h2, h3, h4, h5, h6, h7, h8, he, hf, hn, hi]
    · rw [cost_mov_eq (by decide), hs0, hs.2.2.2]
      omega
  have T7 : Tri (fun s => ckY (J * (N + N - 1) + N + K * (N + 1)) (J * N + N)
      (K * (N + 1) - K + N + J) N s ∧ s.regs .i = N ∧ s.regs .s = N) (ckQ N K J)
      (.rep .s (.seq (.subC .i 1) andB))
      (N * (100 * ((J * (N + N - 1) + N + K * (N + 1)) + (J * N + N) + N +
        (K * (N + 1) - K + N + J)) + 300 + 1 + 1) + 1) := by
    intro s ⟨hs, hi, hs1⟩
    refine ⟨?_, ?_⟩
    · rw [eval_and_loop _ _ _ s hs.1 (by omega)]
      obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, he, hf, hn⟩ := hs
      simp [ckQ, h1, h2, h3, h4, h5, h6, h7, h8, he, hf, hn]
    · have := cost_rep_idx andB .s .i (by decide) 1
        (andP (J * (N + N - 1) + N + K * (N + 1)) (J * N + N) (K * (N + 1) - K + N + J))
        (andX (J * (N + N - 1) + N + K * (N + 1)) (J * N + N) (K * (N + 1) - K + N + J)) 0
        (fun s k h => by simpa [andP] using h) (fun s k h => by simpa [andP] using h)
        (fun s l h => h) (and_hb _ _ _)
        (100 * ((J * (N + N - 1) + N + K * (N + 1)) + (J * N + N) + N +
          (K * (N + 1) - K + N + J)) + 300) N
        (fun st h hlt => by
          have := cost_andB st h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
          rw [h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2] at this
          omega) s hs.1 (by omega) (by omega)
      rw [hs1] at this
      exact this
  exact T1.seq (T2.seq (T3.seq (T4.seq (T5.seq (T6.seq T7)))))

theorem tri_ckC (N K J : ℕ) : Tri (ckQ N K J) (fun _ => True) ckC
    (2 * (J * (N + N - 1) + N + K * (N + 1)) + 2 * (K * (N + 1) - K + N + J) +
      2 * (J * N + N) + 4) := by
  intro s hs
  obtain ⟨hq, hr, ha, -, -, -, -, -, -, -, -, hi, -⟩ := hs
  refine ⟨trivial, ?_⟩
  simp [ckC, chain, cost, eval, hq, hr, ha, hi]
  omega

theorem check_arith (N P Q Rv A : ℕ) (hN : N + 1 ≤ P) (hQ : Q ≤ 4 * P ^ 2) (hR : Rv ≤ 3 * P ^ 2)
    (hA : A ≤ 2 * P ^ 2) :
    100 * P ^ 2 + ((100 * (Q + (N - 1) + Rv) + 300 + ((4 * (N - 1) + 3) + ((4 * (N - 1) + 3) +
      (((N - 1) * (100 * (Q + (N - 1) + (N - 1)) + 300 + 1 + 1) + 1) + ((4 * N + 3) +
        ((4 * N + 3) + (N * (100 * (Q + A + N + Rv) + 300 + 1 + 1) + 1))))))) +
          (2 * Q + 2 * Rv + 2 * A + 4)) ≤ 5000 * P ^ 3 := by
  have hP : 1 ≤ P := by omega
  have p2 : P ≤ P ^ 2 := by nlinarith
  have p3 : P ^ 2 ≤ P ^ 3 := pow_mono_le hP (by norm_num)
  have k1 := Nat.mul_le_mul (show N - 1 ≤ P by omega)
    (show 100 * (Q + (N - 1) + (N - 1)) + 300 + 1 + 1 ≤ 100 * (4 * P ^ 2 + 2 * P) + 302 by
      omega)
  have k2 := Nat.mul_le_mul (show N ≤ P by omega)
    (show 100 * (Q + A + N + Rv) + 300 + 1 + 1 ≤ 100 * (9 * P ^ 2 + P) + 302 by omega)
  have e1 : P * (100 * (4 * P ^ 2 + 2 * P) + 302) = 400 * P ^ 3 + 200 * (P * P) + 302 * P := by
    ring
  have e2 : P * (100 * (9 * P ^ 2 + P) + 302) = 900 * P ^ 3 + 100 * (P * P) + 302 * P := by ring
  have e4 : P * P = P ^ 2 := by ring
  omega

theorem cost_checkB (N K P : ℕ) (s : St TR (Fin 3)) (hs : ckP N K s) (hj : s.regs .j < K)
    (hN : N + 1 ≤ P) (hK : K ≤ P) : cost checkB s ≤ 5000 * P ^ 3 := by
  set J := s.regs .j with hJ
  have T := (tri_ckA N K J P hN hK hj).seq ((tri_ckB N K J _ _ _ rfl rfl rfl).seq
    (tri_ckC N K J))
  have hb := (T s ⟨hs, rfl⟩).2
  have q1 : J * (N + N - 1) + N + K * (N + 1) ≤ 4 * P ^ 2 := by
    have := Nat.mul_le_mul (show J ≤ P by omega) (show N + N - 1 ≤ 2 * P by omega)
    have := Nat.mul_le_mul hK hN
    nlinarith
  have q2 : K * (N + 1) - K + N + J ≤ 3 * P ^ 2 := by
    have := Nat.mul_le_mul hK hN
    have e4 : P * P = P ^ 2 := by ring
    have : P ≤ P ^ 2 := by nlinarith
    omega
  have q3 : J * N + N ≤ 2 * P ^ 2 := by
    have := Nat.mul_le_mul (show J ≤ P by omega) (show N ≤ P by omega)
    nlinarith
  have := check_arith N P _ _ _ hN q1 q2 q3
  exact le_trans hb this

def trQ (N Mm K P : ℕ) (st : St TR (Fin 3)) : Prop :=
  ckP N K st ∧ st.regs .m = Mm ∧ st.regs .c = checkLen N ∧ st.regs .h = N + 1 ∧
    (encNats (st.lists 0)).length ≤ P

theorem trQ_regs (N Mm K P : ℕ) (st : St TR (Fin 3)) (ρ : TR) (k : ℕ)
    (hr : ρ = .y ∨ ρ = .j ∨ ρ = .v) (h : trQ N Mm K P st) :
    trQ N Mm K P { st with regs := Function.update st.regs ρ k } := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  rcases hr with rfl | rfl | rfl <;> exact ⟨by simpa [ckP] using h1, by simpa using h2,
    by simpa using h3, by simpa using h4, h5⟩

theorem trQ_lists (N Mm K P : ℕ) (st : St TR (Fin 3)) (l : List ℕ) (h : trQ N Mm K P st) :
    trQ N Mm K P { st with lists := Function.update st.lists 1 l } := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, h2, h3, h4, by simpa using h5⟩

theorem tri_trA (N Mm X P : ℕ) (hX : X < N + 1) (hN : N + 1 ≤ P) :
    Tri (fun s => trP N Mm s ∧ s.regs .x = X ∧ (encNats (s.lists 0)).length ≤ P)
      (fun s => trQ N Mm (X + 1) P s ∧ s.regs .y = (X + 1) * (N + 1) ∧
        s.regs .v = N + (X + 1) * (N + 1) ∧ s.regs .j = 0) trA (50 * P ^ 2) := by
  intro s ⟨hs, hx, hl⟩
  obtain ⟨hn, hm, hg, he, hh, hc, hw, hzr, hl3, hk, hp, hy, hj, hq, hr, ha, hb, hd, hf, hi, hv,
    ht, hs0⟩ := trP_facts N Mm s hs
  have t1 := eval_times (R := TR) (Q := Fin 3) (r := .p) (a := .k) (b := .h) (c := .t)
    (by decide) (by decide) (by decide) (by decide)
  have c1 := cost_times_eq (R := TR) (Q := Fin 3) (r := .p) (a := .k) (b := .h) (c := .t)
    (by decide) (by decide) (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · rw [eval_trA N Mm s hs]
    simp [trQ, ckP, hx, hn, hm, hg, he, hh, hc, hw, hzr, hl3, hq, hr, ha, hb, hd, hf, hi, ht,
      hl, hj, hs0]
  · have k1 := Nat.mul_le_mul hN (show 4 * (X + 1) + 3 ≤ 4 * P + 3 by omega)
    have k2 := Nat.mul_le_mul (show X + 1 ≤ P by omega) hN
    have e1 : P * (4 * P + 3) = 4 * P ^ 2 + 3 * P := by ring
    have e2 : P * P = P ^ 2 := by ring
    have p2 : P ≤ P ^ 2 := by nlinarith
    simp [trA, chain, cost, eval, mov, plus, c1, t1, hx, hk, hh, hp, hy, ht, hv, hn]
    omega

theorem tri_pins (N Mm K P : ℕ) :
    Tri (fun s => trQ N Mm K P s ∧ s.regs .y = K * (N + 1) ∧ s.regs .v = N + K * (N + 1) ∧
        s.regs .j = 0)
      (fun s => trQ N Mm K P s ∧ s.regs .y = 0 ∧ s.regs .v = N ∧ s.regs .j = 0)
      (.rep .y (.seq (.subC .v 1) pinB))
      (K * (N + 1) * (1 + (4 * (N + K * (N + 1)) + 2) + 1 + 1) + 1) := by
  intro s ⟨hs, hy, hv, hj⟩
  refine ⟨?_, ?_⟩
  · rw [eval_rep_idx pinB .y .v (by decide) 1 (fun _ => True) (fun v => [v]) N
      (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => trivial)
      (fun st _ => eval_pinB st) s trivial (by rw [hv, hy])]
    refine ⟨trQ_lists _ _ _ _ _ _ (trQ_regs _ _ _ _ _ .v N (by simp)
      (trQ_regs _ _ _ _ _ .y 0 (by simp) hs)), by simp, by simp, by simp [hj]⟩
  · have := cost_rep_idx pinB .y .v (by decide) 1 (fun _ => True) (fun v => [v]) N
      (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => trivial)
      (fun st _ => eval_pinB st) (1 + (4 * (N + K * (N + 1)) + 2)) (K * (N + 1))
      (fun st _ hlt => by rw [cost_pinB]; omega) s trivial (by rw [hv, hy]) (by omega)
    rw [hy] at this
    exact this

def trS (N Mm K P y v j : ℕ) (st : St TR (Fin 3)) : Prop :=
  trQ N Mm K P st ∧ st.regs .y = y ∧ st.regs .v = v ∧ st.regs .j = j

theorem tri_clrv (N Mm K P : ℕ) :
    Tri (trS N Mm K P 0 N 0) (trS N Mm K P 0 0 0) (.clr .v) (2 * N + 1) := by
  intro s ⟨hs, hy, hv, hj⟩
  refine ⟨⟨trQ_regs _ _ _ _ _ .v 0 (by simp) hs, ?_, ?_, ?_⟩, ?_⟩
  · simpa [eval] using hy
  · simp [eval]
  · simpa [eval] using hj
  · rw [cost_clr, hv]

theorem tri_pushp (N Mm K P : ℕ) :
    Tri (trS N Mm K P 0 0 0) (trS N Mm K P 0 0 0) (.push 1 .p)
      (1 + (4 * (K * (N + 1)) + 2)) := by
  intro s h
  refine ⟨?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := h
    exact ⟨trQ_lists _ _ _ _ _ _ h1, h2, h3, h4⟩
  · show 1 + (4 * s.regs .p + 2) ≤ _
    rw [h.1.1.2.2.2.2.1]

theorem tri_movj (N Mm K P : ℕ) :
    Tri (trS N Mm K P 0 0 0) (trS N Mm K P 0 0 K) (mov .j .k) (4 * K + 3) := by
  intro s ⟨hs, hy, hv, hj⟩
  refine ⟨?_, ?_⟩
  · rw [eval_mov (by decide)]
    refine ⟨trQ_regs _ _ _ _ _ .j _ (by simp) hs, by simpa using hy, by simpa using hv, ?_⟩
    simpa using hs.1.2.2.2.1
  · rw [cost_mov_eq (by decide), hj, hs.1.2.2.2.1]
    omega

theorem tri_movy (N Mm K P : ℕ) :
    Tri (trS N Mm K P 0 0 K) (trS N Mm K P K 0 K) (mov .y .k) (4 * K + 3) := by
  intro s ⟨hs, hy, hv, hj⟩
  refine ⟨?_, ?_⟩
  · rw [eval_mov (by decide)]
    refine ⟨trQ_regs _ _ _ _ _ .y _ (by simp) hs, ?_, by simpa using hv, by simpa using hj⟩
    simpa using hs.1.2.2.2.1
  · rw [cost_mov_eq (by decide), hy, hs.1.2.2.2.1]
    omega

theorem tri_checks (N Mm K P : ℕ) (hN : N + 1 ≤ P) (hK : K ≤ P) :
    Tri (trS N Mm K P K 0 K) (trS N Mm K P 0 0 0) (.rep .y (.seq (.subC .j 1) checkB))
      (K * (5000 * P ^ 3 + 1 + 1) + 1) := by
  intro s ⟨hs, hy, hv, hj⟩
  have hPc : ∀ (st : St TR (Fin 3)) (k : ℕ), (trQ N Mm K P st ∧ st.regs .v = 0) →
      (trQ N Mm K P { st with regs := Function.update st.regs .y k } ∧
        ({ st with regs := Function.update st.regs .y k } : St TR (Fin 3)).regs .v = 0) :=
    fun st k h => ⟨trQ_regs _ _ _ _ _ .y k (by simp) h.1, by simpa using h.2⟩
  have hPi : ∀ (st : St TR (Fin 3)) (k : ℕ), (trQ N Mm K P st ∧ st.regs .v = 0) →
      (trQ N Mm K P { st with regs := Function.update st.regs .j k } ∧
        ({ st with regs := Function.update st.regs .j k } : St TR (Fin 3)).regs .v = 0) :=
    fun st k h => ⟨trQ_regs _ _ _ _ _ .j k (by simp) h.1, by simpa using h.2⟩
  have hPo : ∀ (st : St TR (Fin 3)) (l : List ℕ), (trQ N Mm K P st ∧ st.regs .v = 0) →
      (trQ N Mm K P { st with lists := Function.update st.lists 1 l } ∧
        ({ st with lists := Function.update st.lists 1 l } : St TR (Fin 3)).regs .v = 0) :=
    fun st l h => ⟨trQ_lists _ _ _ _ _ _ h.1, h.2⟩
  have hb : ∀ st : St TR (Fin 3), (trQ N Mm K P st ∧ st.regs .v = 0) →
      eval checkB st = prep st 1 ((fun j => serClauses (checkCl N K j)) (st.regs .j)) :=
    fun st h => eval_checkB N K st h.1.1
  refine ⟨?_, ?_⟩
  · rw [eval_rep_idx checkB .y .j (by decide) 1 _ (fun j => serClauses (checkCl N K j)) 0
      hPc hPi hPo hb s ⟨hs, hv⟩ (by rw [hy, hj]; simp)]
    refine ⟨trQ_lists _ _ _ _ _ _ (trQ_regs _ _ _ _ _ .j 0 (by simp)
      (trQ_regs _ _ _ _ _ .y 0 (by simp) hs)), by simp, by simpa using hv, by simp⟩
  · have := cost_rep_idx checkB .y .j (by decide) 1 _ (fun j => serClauses (checkCl N K j)) 0
      hPc hPi hPo hb (5000 * P ^ 3) K
      (fun st h hlt => cost_checkB N K P st h.1.1 (by omega) hN hK) s ⟨hs, hv⟩
      (by rw [hy, hj]; simp) (by omega)
    rw [hy] at this
    exact this

theorem tri_copy (N Mm K P : ℕ) :
    Tri (trS N Mm K P 0 0 0) (trS N Mm K P 0 0 0) (.copy 0 1) (4 * P + 2) := by
  intro s h
  refine ⟨?_, ?_⟩
  · obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7, h8⟩ := h
    exact ⟨⟨h1, h2, h3, h4, by simpa [eval] using h5⟩, h6, h7, h8⟩
  · have := h.1.2.2.2.2
    show 2 * (encNats (s.lists 0)).length + 1 + (2 * (encNats (s.lists 0)).length + 1) ≤ _
    omega

theorem checkLen_le (N P : ℕ) (hN : N + 1 ≤ P) : checkLen N ≤ 13 * P := by
  unfold checkLen
  omega

theorem tri_trC (N Mm K P : ℕ) (hN : N + 1 ≤ P) (hK : K ≤ P) (hM : Mm + 1 ≤ P) :
    Tri (trS N Mm K P 0 0 0) (fun _ => True) trC (600 * P ^ 2) := by
  intro s ⟨hs, hy, hv, hj⟩
  obtain ⟨⟨hn, hg, he, hk, hp, hw, hzr, hl, hq, hr, ha, hb, hd, hf, hi, ht, -⟩, hm, hc, hh,
    -⟩ := hs
  have t1 := eval_times (R := TR) (Q := Fin 3) (r := .v) (a := .k) (b := .c) (c := .t)
    (by decide) (by decide) (by decide) (by decide)
  have c1 := cost_times_eq (R := TR) (Q := Fin 3) (r := .v) (a := .k) (b := .c) (c := .t)
    (by decide) (by decide) (by decide) (by decide)
  have t2 := eval_times (R := TR) (Q := Fin 3) (r := .v) (a := .k) (b := .g) (c := .t)
    (by decide) (by decide) (by decide) (by decide)
  have c2 := cost_times_eq (R := TR) (Q := Fin 3) (r := .v) (a := .k) (b := .g) (c := .t)
    (by decide) (by decide) (by decide) (by decide)
  refine ⟨trivial, ?_⟩
  have hL := checkLen_le N P hN
  have k1 := Nat.mul_le_mul hL (show 4 * K + 3 ≤ 4 * P + 3 by omega)
  have k2 := Nat.mul_le_mul hK hL
  have k3 := Nat.mul_le_mul (show N + N - 1 ≤ 2 * P by omega) (show 4 * K + 3 ≤ 4 * P + 3 by omega)
  have k4 := Nat.mul_le_mul hK (show N + N - 1 ≤ 2 * P by omega)
  have k5 := Nat.mul_le_mul hK hN
  have e1 : 13 * P * (4 * P + 3) = 52 * P ^ 2 + 39 * P := by ring
  have e2 : P * (13 * P) = 13 * P ^ 2 := by ring
  have e3 : 2 * P * (4 * P + 3) = 8 * P ^ 2 + 6 * P := by ring
  have e4 : P * (2 * P) = 2 * P ^ 2 := by ring
  have e5 : P * P = P ^ 2 := by ring
  have p2 : P ≤ P ^ 2 := by nlinarith
  simp [trC, chain, cost, eval, c1, t1, c2, t2, hn, hg, hk, hp, hm, hc, hv, ht, hy, hj]
  omega

theorem round_arith (N P K : ℕ) (hN : N + 1 ≤ P) (hK : K ≤ P) :
    50 * P ^ 2 + ((K * (N + 1) * (1 + (4 * (N + K * (N + 1)) + 2) + 1 + 1) + 1 +
      (2 * N + 1 + (1 + (4 * (K * (N + 1)) + 2) + (4 * K + 3 + (4 * K + 3 +
        (K * (5000 * P ^ 3 + 1 + 1) + 1 + (4 * P + 2))))))) + 600 * P ^ 2) ≤ 6000 * P ^ 4 := by
  have hP : 1 ≤ P := by omega
  have a1 : K * (N + 1) ≤ P ^ 2 := by
    have := Nat.mul_le_mul hK hN
    nlinarith
  have a2 := Nat.mul_le_mul a1 (show 1 + (4 * (N + K * (N + 1)) + 2) + 1 + 1 ≤
    4 * (P + P ^ 2) + 5 by omega)
  have a3 := Nat.mul_le_mul hK (le_refl (5000 * P ^ 3 + 1 + 1))
  have e1 : P ^ 2 * (4 * (P + P ^ 2) + 5) = 4 * P ^ 3 + 4 * P ^ 4 + 5 * P ^ 2 := by ring
  have e2 : P * (5000 * P ^ 3 + 1 + 1) = 5000 * P ^ 4 + 2 * P := by ring
  have p2 : P ≤ P ^ 2 := by nlinarith
  have p3 : P ^ 2 ≤ P ^ 3 := pow_mono_le hP (by norm_num)
  have p4 : P ^ 3 ≤ P ^ 4 := pow_mono_le hP (by norm_num)
  omega

theorem tri_roundB (N Mm X P : ℕ) (hX : X < N + 1) (hN : N + 1 ≤ P) (hM : Mm + 1 ≤ P) :
    Tri (fun s => trP N Mm s ∧ s.regs .x = X ∧ (encNats (s.lists 0)).length ≤ P)
      (fun _ => True) roundB (6000 * P ^ 4) := by
  have hK : X + 1 ≤ P := by omega
  have T := (tri_trA N Mm X P hX hN).seq (((tri_pins N Mm (X + 1) P).seq
    ((tri_clrv N Mm (X + 1) P).seq ((tri_pushp N Mm (X + 1) P).seq
      ((tri_movj N Mm (X + 1) P).seq ((tri_movy N Mm (X + 1) P).seq
        ((tri_checks N Mm (X + 1) P hN hK).seq (tri_copy N Mm (X + 1) P))))))).seq
          (tri_trC N Mm (X + 1) P hN hK hM))
  intro s hs
  exact ⟨trivial, le_trans (T s hs).2 (round_arith N P (X + 1) hN hK)⟩

theorem tri_outerB (N Mm P : ℕ) (L : List ℕ) (hN : N + 1 ≤ P) (hM : Mm + 1 ≤ P)
    (hL : (encNats L).length ≤ P) :
    Tri (fun s => trP N Mm s ∧ s.regs .x = 0 ∧ s.regs .o = 0 ∧ s.lists 0 = L)
      (fun s => trP N Mm s ∧ s.regs .x = 0 ∧ s.regs .o = 0 ∧ s.lists 0 = L) outerB
      (4 * (N + 1) + 3 + (4 * (N + 1) + 3 + ((N + 1) * (6000 * P ^ 4 + 1 + 1) + 1))) := by
  intro s ⟨hs, hx, ho, hl⟩
  have hh := (trP_facts N Mm s hs).2.2.2.2.1
  refine ⟨?_, ?_⟩
  · rw [eval_outerB N Mm s hs hx ho]
    exact ⟨hs, hx, ho, by simpa [prep] using hl⟩
  · have hPc : ∀ (st : St TR (Fin 3)) (k : ℕ), (trP N Mm st ∧ st.lists 0 = L) →
        (trP N Mm { st with regs := Function.update st.regs .o k } ∧
          ({ st with regs := Function.update st.regs .o k } : St TR (Fin 3)).lists 0 = L) :=
      fun st k h => ⟨fun ρ h1 h2 h3 => by simpa [h3] using h.1 ρ h1 h2 h3, h.2⟩
    have hPi : ∀ (st : St TR (Fin 3)) (k : ℕ), (trP N Mm st ∧ st.lists 0 = L) →
        (trP N Mm { st with regs := Function.update st.regs .x k } ∧
          ({ st with regs := Function.update st.regs .x k } : St TR (Fin 3)).lists 0 = L) :=
      fun st k h => ⟨fun ρ h1 h2 h3 => by simpa [h2] using h.1 ρ h1 h2 h3, h.2⟩
    have hPo : ∀ (st : St TR (Fin 3)) (l : List ℕ), (trP N Mm st ∧ st.lists 0 = L) →
        (trP N Mm { st with lists := Function.update st.lists 1 l } ∧
          ({ st with lists := Function.update st.lists 1 l } : St TR (Fin 3)).lists 0 = L) :=
      fun st l h => ⟨h.1, by simpa using h.2⟩
    have hb : ∀ st : St TR (Fin 3), (trP N Mm st ∧ st.lists 0 = L) →
        eval roundB st = prep st 1 ((fun κ => rawRound N Mm L (κ + 1)) (st.regs .x)) :=
      fun st h => by rw [eval_roundB N Mm st h.1, h.2]
    have s2 : eval (mov .o .h) (eval (mov .x .h) s) = { s with regs :=
        (Function.update (Function.update s.regs .x (N + 1)) .o (N + 1)) } := by
      rw [eval_mov (by decide), eval_mov (by decide)]
      simp [hh]
    have c2 := cost_rep_idx roundB .o .x (by decide) 1 _ (fun κ => rawRound N Mm L (κ + 1)) 0
      hPc hPi hPo hb (6000 * P ^ 4) (N + 1)
      (fun st h hlt => (tri_roundB N Mm (st.regs .x) P (by omega) hN hM st
        ⟨h.1, rfl, by rw [h.2]; exact hL⟩).2)
      ({ s with regs := (Function.update (Function.update s.regs .x (N + 1)) .o (N + 1)) })
      ⟨fun ρ h1 h2 h3 => by simpa [h2, h3] using hs ρ h1 h2 h3, by simpa using hl⟩
      (by simp) (by simp)
    have e : cost outerB s = cost (mov .x .h) s + (cost (mov .o .h) (eval (mov .x .h) s) +
        cost (.rep .o (.seq (.subC .x 1) roundB)) (eval (mov .o .h) (eval (mov .x .h) s))) :=
      rfl
    have c1 : cost (mov .o .h) (eval (mov .x .h) s) = 4 * (N + 1) + 3 := by
      rw [cost_mov_eq (by decide), eval_mov (by decide)]
      simp [ho, hh]
    have hO : ({ s with regs := (Function.update (Function.update s.regs .x (N + 1)) .o
        (N + 1)) } : St TR (Fin 3)).regs .o = N + 1 := by simp
    rw [hO] at c2
    rw [e, c1, s2, cost_mov_eq (by decide), hx, hh]
    omega

theorem trInit_cost (l : List ℕ) (P : ℕ) (hD : l.headD 0 + 1 ≤ P)
    (hN : l.tail.headD 0 + 1 ≤ P) : cost trInit (load 0 (encNats l)) ≤ 200 * P := by
  simp [trInit, chain, cost, eval, plus, mov, setC, load, parse_encNats] at hD hN ⊢
  omega

theorem trFin_cost (N Mm P : ℕ) (s : St TR (Fin 3)) (hs : trP N Mm s) (hN : N + 1 ≤ P) :
    cost trFin s ≤ 1000 * P := by
  obtain ⟨-, -, -, -, hh, -, -, -, -, -, -, -, -, -, -, -, hb, -, -, -, hv, ht, -⟩ :=
    trP_facts N Mm s hs
  have t1 := eval_times (R := TR) (Q := Fin 3) (r := .v) (a := .b) (b := .h) (c := .t)
    (by decide) (by decide) (by decide) (by decide)
  have c1 := cost_times_eq (R := TR) (Q := Fin 3) (r := .v) (a := .b) (b := .h) (c := .t)
    (by decide) (by decide) (by decide) (by decide)
  simp [trFin, chain, cost, eval, setC, c1, t1, hh, hb, hv, ht]
  omega

theorem trPre_arith (N P : ℕ) (hN : N + 1 ≤ P) :
    200 * P + ((80 * (4 * (N + 1) + 3 + (4 * (N + 1) + 3 + ((N + 1) * (6000 * P ^ 4 + 1 + 1) +
      1)) + 1) + 1) + 1000 * P) ≤ 10 ^ 6 * P ^ 5 := by
  have hP : 1 ≤ P := by omega
  have a1 := Nat.mul_le_mul hN (le_refl (6000 * P ^ 4 + 1 + 1))
  have e1 : P * (6000 * P ^ 4 + 1 + 1) = 6000 * P ^ 5 + 2 * P := by ring
  have p5 : P ≤ P ^ 5 := by simpa using pow_mono_le hP (show 1 ≤ 5 by norm_num)
  omega

theorem trPre_cost (l : List ℕ) :
    cost trPre (load 0 (encNats l)) ≤ 10 ^ 6 * ((encNats l).length + 1) ^ 5 := by
  set P := (encNats l).length + 1 with hP
  have hD : l.headD 0 + 1 ≤ P := by
    have := headD_le_encNats l
    omega
  have hN : l.tail.headD 0 + 1 ≤ P := by
    have := headD_le_encNats l.tail
    have := encNats_tail_le l
    omega
  have hL : (encNats l.tail.tail).length ≤ P := by
    have := encNats_tail_le l
    have := encNats_tail_le l.tail
    omega
  have c1 := trInit_cost l P hD hN
  have r0 := trInit_regs l
  obtain ⟨l0, -⟩ := trInit_lists l
  have e : cost trPre (load 0 (encNats l)) = cost trInit (load 0 (encNats l)) +
      (cost (.rep .u outerB) (eval trInit (load 0 (encNats l))) +
        cost trFin (eval (.rep .u outerB) (eval trInit (load 0 (encNats l))))) := rfl
  generalize eval trInit (load 0 (encNats l)) = s₁ at r0 l0 e
  generalize l.headD 0 = N at r0 hD
  generalize l.tail.headD 0 = Mm at r0 hN
  generalize l.tail.tail = L at l0 hL
  have hs : trP N Mm s₁ := fun ρ _ _ _ => by rw [r0]
  have hx : s₁.regs .x = 0 := by rw [r0]; rfl
  have ho : s₁.regs .o = 0 := by rw [r0]; rfl
  have hu : s₁.regs .u = 80 := by rw [r0]; rfl
  have hPr : ∀ (st : St TR (Fin 3)) (k : ℕ),
      (trP N Mm st ∧ st.regs .x = 0 ∧ st.regs .o = 0 ∧ st.lists 0 = L) →
      (trP N Mm { st with regs := Function.update st.regs .u k } ∧
        ({ st with regs := Function.update st.regs .u k } : St TR (Fin 3)).regs .x = 0 ∧
        ({ st with regs := Function.update st.regs .u k } : St TR (Fin 3)).regs .o = 0 ∧
        ({ st with regs := Function.update st.regs .u k } : St TR (Fin 3)).lists 0 = L) :=
    fun st k h => ⟨fun ρ h1 h2 h3 => by simpa [h1] using h.1 ρ h1 h2 h3, by simpa using h.2.1,
      by simpa using h.2.2.1, h.2.2.2⟩
  have hPo : ∀ (st : St TR (Fin 3)) (l' : List ℕ),
      (trP N Mm st ∧ st.regs .x = 0 ∧ st.regs .o = 0 ∧ st.lists 0 = L) →
      (trP N Mm { st with lists := Function.update st.lists 1 l' } ∧
        ({ st with lists := Function.update st.lists 1 l' } : St TR (Fin 3)).regs .x = 0 ∧
        ({ st with lists := Function.update st.lists 1 l' } : St TR (Fin 3)).regs .o = 0 ∧
        ({ st with lists := Function.update st.lists 1 l' } : St TR (Fin 3)).lists 0 = L) :=
    fun st l' h => ⟨h.1, h.2.1, h.2.2.1, by simpa using h.2.2.2⟩
  have hb : ∀ st : St TR (Fin 3),
      (trP N Mm st ∧ st.regs .x = 0 ∧ st.regs .o = 0 ∧ st.lists 0 = L) →
      eval outerB st = prep st 1 ((fun _ => (List.range (N + 1)).flatMap
        (fun κ => rawRound N Mm L (κ + 1))) (st.regs .u)) :=
    fun st h => by rw [eval_outerB N Mm st h.1 h.2.1 h.2.2.1, h.2.2.2]
  have c2 := cost_rep_prep_lt outerB .u 1 _ (fun _ => (List.range (N + 1)).flatMap
      (fun κ => rawRound N Mm L (κ + 1))) hPr hPo hb _ 80
    (fun st h _ => (tri_outerB N Mm P L hD hN hL st h).2) s₁ ⟨hs, hx, ho, l0⟩ (by omega)
  rw [hu] at c2
  have e2 := eval_rep_prep outerB .u 1 _ (fun _ => (List.range (N + 1)).flatMap
      (fun κ => rawRound N Mm L (κ + 1))) hPr hPo hb s₁ ⟨hs, hx, ho, l0⟩
  have hs2 : trP N Mm (eval (.rep .u outerB) s₁) := by
    rw [e2]
    exact fun ρ h1 h2 h3 => by simpa [h1] using hs ρ h1 h2 h3
  have c3 := trFin_cost N Mm P _ hs2 hD
  rw [e]
  have := trPre_arith N P hD
  omega

theorem WF_trPre : WF trPre := by
  simp [trPre, trInit, outerB, roundB, trA, trB, trC, checkB, ckA, ckB, ckC, eqB, xorB, xorA,
    xorC, andB, pinB, pushCl, chain, plus, mov, setC, times, trFin, WF, touches]

theorem NoOutput_trPre : NoOutput trPre := by
  simp [trPre, trInit, outerB, roundB, trA, trB, trC, checkB, ckA, ckB, ckC, eqB, xorB, xorA,
    xorC, andB, pinB, pushCl, chain, plus, mov, setC, times, trFin, NoOutput]

theorem not_touchesL_trPre : ¬ touchesL 2 trPre := by
  simp [trPre, trInit, outerB, roundB, trA, trB, trC, checkB, ckA, ckB, ckC, eqB, xorB, xorA,
    xorC, andB, pinB, pushCl, chain, plus, mov, setC, times, trFin, touchesL]

end Cmd

theorem roundList_polyMap :
    PolyMap (fun p : ℕ × CNF => p.1 :: serCNF p.2) serRounds (fun p => roundList p.1 p.2) :=
  PolyMap.of_pre Cmd.trPre Cmd.WF_trPre (q := 0) (o := 1) (t := 2) (by decide) (by decide)
    TR.a Cmd.not_touchesL_trPre Cmd.NoOutput_trPre _ _ Cmd.trPre_cost
    (fun p => roundList_spec p.1 p.2)

section CleanMath

def litSer (x : Lit) : List ℕ := [x.1, bitNat x.2]

def keepF : Clause → Clause
  | [] => []
  | x :: xs => if x ∈ xs then keepF xs else x :: keepF xs

def tautF : Clause → Bool
  | [] => false
  | x :: xs => decide ((x.1, !x.2) ∈ xs) || tautF xs

def cleanG (G : CNF) : CNF := (G.map List.dedup).filter (fun c => !tauto c)

theorem keepF_eq : ∀ c : Clause, keepF c = c.dedup
  | [] => rfl
  | x :: xs => by
      by_cases h : x ∈ xs
      · simp [keepF, h, List.dedup_cons_of_mem h, keepF_eq xs]
      · simp [keepF, h, List.dedup_cons_of_notMem h, keepF_eq xs]

theorem tautF_any : ∀ c : Clause,
    tautF c = c.any (fun l => c.contains (l.1, !l.2))
  | [] => rfl
  | x :: xs => by
      rw [tautF, tautF_any xs]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_cons, List.contains_cons,
        List.any_eq_true, List.contains_iff_mem, beq_iff_eq]
      constructor
      · rintro (h | ⟨l, hl, h⟩)
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨l, hl, Or.inr h⟩
      · rintro (h | ⟨l, hl, h⟩)
        · rcases h with h | h
          · exact absurd (congrArg Prod.snd h) (by cases x.2 <;> simp)
          · exact Or.inl h
        · rcases h with h | h
          · left
            rw [← h]
            simpa using hl
          · exact Or.inr ⟨l, hl, h⟩

theorem tautF_eq (c : Clause) : tautF c = tauto c.dedup := by
  rw [tautF_any, tauto]
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_true, List.mem_dedup]

def clOut (c : Clause) : List ℕ := if tautF c then [] else serClause (keepF c)

theorem clean_ser (G : CNF) :
    G.flatMap clOut = (cleanG G).flatMap serClause ∧
      (G.filter (fun c => !tautF c)).length = (cleanG G).length := by
  induction G with
  | nil => simp [cleanG]
  | cons c G ih =>
      obtain ⟨h1, h2⟩ := ih
      by_cases h : tautF c = true
      · have h' : tauto c.dedup = true := by rw [← tautF_eq]; exact h
        simp [cleanG, clOut, h, h'] at h1 h2 ⊢
        exact ⟨h1, h2⟩
      · have h' : tauto c.dedup = false := by rw [← tautF_eq]; simpa using h
        simp [cleanG, clOut, h, h', keepF_eq] at h1 h2 ⊢
        exact ⟨h1, h2⟩

end CleanMath

inductive CR : Type
  | m | l | r | v | b | p | q | e | f | d | g | h | k | c | x | u | t | w
  deriving DecidableEq

instance : Fintype CR :=
  ⟨{.m, .l, .r, .v, .b, .p, .q, .e, .f, .d, .g, .h, .k, .c, .x, .u, .t, .w}, fun ρ => by
    cases ρ <;> simp⟩

namespace Cmd

def scanB : Cmd CR (Fin 7) :=
  chain (.pop .p 3) [.pop .q 3, cmpEq .e .p .v .t 1 0, cmpEq .f .q .b .t 1 0,
    .ifZ .e (.addC .t 0) (.ifZ .f (setC .g 1) (setC .d 1)), .clr .p, .clr .q, .clr .e, .clr .f]

def scanStep (x y : Lit) (dg : ℕ × ℕ) : ℕ × ℕ :=
  (if x = y then 1 else dg.1, if (x.1, !x.2) = y then 1 else dg.2)

theorem eval_scanB (s : St CR (Fin 7)) (x y : Lit) (rest : List ℕ)
    (h3 : s.lists 3 = litSer y ++ rest) (hv : s.regs .v = x.1) (hb : s.regs .b = bitNat x.2)
    (hp : s.regs .p = 0) (hq : s.regs .q = 0) (he : s.regs .e = 0) (hf : s.regs .f = 0)
    (ht : s.regs .t = 0) :
    eval scanB s = { s with
      regs := (Function.update (Function.update s.regs .d (scanStep x y (s.regs .d, s.regs .g)).1)
        .g (scanStep x y (s.regs .d, s.regs .g)).2)
      lists := Function.update s.lists 3 rest } := by
  have c1 := eval_cmpEq (R := CR) (Q := Fin 7) (r := .e) (a := .p) (b := .v) (t := .t)
    (by decide) (by decide) (by decide) 1 0
  have c2 := eval_cmpEq (R := CR) (Q := Fin 7) (r := .f) (a := .q) (b := .b) (t := .t)
    (by decide) (by decide) (by decide) 1 0
  obtain ⟨y1, y2⟩ := y
  obtain ⟨x1, x2⟩ := x
  simp only at hv hb
  by_cases e1 : y1 = x1
  · subst e1
    cases x2 <;> cases y2 <;>
      refine St.eq_of (fun ρ => ?_) (fun κ => ?_) ?_ ?_ <;>
      simp [scanB, chain, eval, c1, c2, setC, scanStep, litSer, bitNat, h3, hv, hb] <;>
      cases ρ <;> simp [hp, hq, he, hf, ht]
  · have e1' : ¬ x1 = y1 := fun h => e1 h.symm
    refine St.eq_of (fun ρ => ?_) (fun κ => ?_) ?_ ?_ <;>
      simp [scanB, chain, eval, c1, c2, setC, scanStep, litSer, h3, hv, hb, e1, e1']
    cases ρ <;> simp [hp, hq, he, hf, ht]


theorem comp_ne (z : Lit) : ((z.1, !z.2) = z) = False := by
  apply propext
  constructor
  · intro h
    have := congrArg Prod.snd h
    cases hzr : z.2 <;> simp_all
  · intro h
    exact h.elim

theorem scan_loop (x : Lit) : ∀ (ys : List Lit) (s : St CR (Fin 7)) (rest : List ℕ),
    s.lists 3 = ys.flatMap litSer ++ rest → s.regs .w = ys.length → s.regs .v = x.1 →
    s.regs .b = bitNat x.2 → s.regs .p = 0 → s.regs .q = 0 → s.regs .e = 0 → s.regs .f = 0 →
    s.regs .t = 0 →
    repSem (eval scanB) .w ys.length s = { s with
      regs := (Function.update (Function.update (Function.update s.regs .w 0) .d
        (if x ∈ ys then 1 else s.regs .d)) .g (if (x.1, !x.2) ∈ ys then 1 else s.regs .g))
      lists := Function.update s.lists 3 rest }
  | [], s, rest, h3, hw, _, _, _, _, _, _, _ => by
      refine St.eq_of (fun ρ => ?_) (fun κ => ?_) rfl rfl
      · cases ρ <;> simp [repSem, hw]
      · by_cases hk : κ = 3
        · subst hk
          simpa [repSem] using h3
        · simp [repSem, hk]
  | y :: ys, s, rest, h3, hw, hv, hb, hp, hq, he, hf, ht => by
      show repSem (eval scanB) .w ys.length
        (eval scanB { s with regs := Function.update s.regs .w ys.length }) = _
      rw [eval_scanB _ x y (ys.flatMap litSer ++ rest) (by simpa using h3) (by simpa using hv)
        (by simpa using hb) (by simpa using hp) (by simpa using hq) (by simpa using he)
        (by simpa using hf) (by simpa using ht)]
      rw [scan_loop x ys _ rest (by simp) (by simp) (by simpa using hv) (by simpa using hb)
        (by simpa using hp) (by simpa using hq) (by simpa using he) (by simpa using hf)
        (by simpa using ht)]
      refine St.eq_of (fun ρ => ?_) (fun κ => ?_) rfl rfl
      · cases ρ <;> simp [scanStep] <;>
          by_cases h1 : x = y <;> by_cases h2 : (x.1, !x.2) = y <;>
            by_cases h3' : x ∈ ys <;> by_cases h4 : (x.1, !x.2) ∈ ys <;>
              simp [h1, h2, h3', h4, comp_ne]
      · by_cases hk : κ = 3
        · subst hk
          simp
        · simp [hk]

theorem eval_scan_loop (x : Lit) (ys : List Lit) (s : St CR (Fin 7)) (rest : List ℕ)
    (h3 : s.lists 3 = ys.flatMap litSer ++ rest) (hw : s.regs .w = ys.length)
    (hv : s.regs .v = x.1) (hb : s.regs .b = bitNat x.2) (hp : s.regs .p = 0)
    (hq : s.regs .q = 0) (he : s.regs .e = 0) (hf : s.regs .f = 0) (ht : s.regs .t = 0) :
    eval (.rep .w scanB) s = { s with
      regs := (Function.update (Function.update (Function.update s.regs .w 0) .d
        (if x ∈ ys then 1 else s.regs .d)) .g (if (x.1, !x.2) ∈ ys then 1 else s.regs .g))
      lists := Function.update s.lists 3 rest } := by
  rw [eval_rep, hw]
  exact scan_loop x ys s rest h3 hw hv hb hp hq he hf ht

def litA : Cmd CR (Fin 7) :=
  chain (.subC .r 1) [.pop .v 0, .pop .b 0, mov .u .v, .addC .u 1, mov .t .u, .sub .t .x,
    .ifZ .t (.addC .t 0) (mov .x .u), .clr .t, .clr .u, setL 0 3, mov .w .r]

def litC : Cmd CR (Fin 7) :=
  chain (.wipe 3) [.ifZ .d (chain (.push 1 .v) [.push 1 .b, .addC .k 1]) (.addC .t 0),
    .ifZ .g (.addC .t 0) (setC .h 1), .clr .d, .clr .g, .clr .v, .clr .b]

def litB : Cmd CR (Fin 7) := chain litA [.rep .w scanB, litC]

theorem litB_eq (s : St CR (Fin 7)) :
    eval litB s = eval litC (eval (.rep .w scanB) (eval litA s)) := rfl

def LZ (s : St CR (Fin 7)) : Prop :=
  s.regs .v = 0 ∧ s.regs .b = 0 ∧ s.regs .p = 0 ∧ s.regs .q = 0 ∧ s.regs .e = 0 ∧
    s.regs .f = 0 ∧ s.regs .d = 0 ∧ s.regs .g = 0 ∧ s.regs .t = 0 ∧ s.regs .u = 0 ∧
    s.regs .w = 0 ∧ s.lists 3 = []

theorem eval_litB (s : St CR (Fin 7)) (x : Lit) (xs : List Lit) (rest : List ℕ) (hzr : LZ s)
    (h0 : s.lists 0 = litSer x ++ (xs.flatMap litSer ++ rest)) (hr : s.regs .r = xs.length + 1) :
    eval litB s = { s with
      regs := (Function.update (Function.update (Function.update (Function.update s.regs .r
        xs.length) .x (max (s.regs .x) (x.1 + 1))) .k (s.regs .k + if x ∈ xs then 0 else 1)) .h
          (if (x.1, !x.2) ∈ xs then 1 else s.regs .h))
      lists := (Function.update (Function.update s.lists 0 (xs.flatMap litSer ++ rest)) 1
        (if x ∈ xs then s.lists 1 else (litSer x).reverse ++ s.lists 1)) } := by
  obtain ⟨hv, hb, hp, hq, he, hf, hd, hg, ht, hu, hw, h3⟩ := hzr
  have eA : eval litA s = { s with
      regs := (Function.update (Function.update (Function.update (Function.update
        (Function.update s.regs .r xs.length) .v x.1) .b (bitNat x.2)) .x
          (max (s.regs .x) (x.1 + 1))) .w xs.length)
      lists := (Function.update (Function.update s.lists 0 (xs.flatMap litSer ++ rest)) 3
        (xs.flatMap litSer ++ rest)) } := by
    by_cases hm : x.1 + 1 ≤ s.regs .x
    · have hzr : x.1 + 1 - s.regs .x = 0 := by omega
      have hm' : max (s.regs .x) (x.1 + 1) = s.regs .x := by omega
      refine St.eq_of (fun ρ => ?_) (fun κ => ?_) ?_ ?_
      · cases ρ <;> simp [litA, chain, mov, setL, eval, h0, hr, hzr, hm', litSer, ht, hu]
      · by_cases k0 : κ = 0
        · subst k0
          simp [litA, chain, mov, setL, eval, h0, hzr, litSer]
        · by_cases k3 : κ = 3
          · subst k3
            simp [litA, chain, mov, setL, eval, h0, hzr, litSer]
          · simp [litA, chain, mov, setL, eval, h0, hzr, litSer, k0, k3]
      all_goals simp [litA, chain, mov, setL, eval, h0, hzr, litSer]
    · have hzr : x.1 + 1 - s.regs .x ≠ 0 := by omega
      have hm' : max (s.regs .x) (x.1 + 1) = x.1 + 1 := by omega
      refine St.eq_of (fun ρ => ?_) (fun κ => ?_) ?_ ?_
      · cases ρ <;> simp [litA, chain, mov, setL, eval, h0, hr, hzr, hm', litSer, ht, hu]
      · by_cases k0 : κ = 0
        · subst k0
          simp [litA, chain, mov, setL, eval, h0, hzr, litSer]
        · by_cases k3 : κ = 3
          · subst k3
            simp [litA, chain, mov, setL, eval, h0, hzr, litSer]
          · simp [litA, chain, mov, setL, eval, h0, hzr, litSer, k0, k3]
      all_goals simp [litA, chain, mov, setL, eval, h0, hzr, litSer]
  rw [litB_eq, eA]
  rw [eval_scan_loop x xs _ rest (by simp) (by simp) (by simp) (by simp) (by simp [hp])
    (by simp [hq]) (by simp [he]) (by simp [hf]) (by simp [ht])]
  by_cases h1 : x ∈ xs <;> by_cases h2 : (x.1, !x.2) ∈ xs <;>
    refine St.eq_of (fun ρ => ?_) (fun κ => ?_) ?_ ?_ <;>
    simp [litC, chain, setC, eval, h1, h2, hd, hg] <;>
    first
      | (cases ρ <;> simp [hv, hb, hw, hd, hg])
      | (by_cases k0 : κ = 0 <;> by_cases k1 : κ = 1 <;> by_cases k3 : κ = 3 <;>
          simp_all [litSer, bitNat])


def maxF (m : ℕ) (c : Clause) : ℕ := c.foldl (fun a y => max a (y.1 + 1)) m

theorem LZ_upd (s : St CR (Fin 7)) (ρ : CR) (k : ℕ)
    (hρ : ρ ∈ [CR.m, .l, .r, .x, .k, .h, .c]) (h : LZ s) :
    LZ { s with regs := Function.update s.regs ρ k } := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hρ
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  rcases hρ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4,
      by simpa using h5, by simpa using h6, by simpa using h7, by simpa using h8,
      by simpa using h9, by simpa using h10, by simpa using h11, h12⟩

theorem lit_loop : ∀ (c : Clause) (s : St CR (Fin 7)) (rest : List ℕ), LZ s →
    s.lists 0 = c.flatMap litSer ++ rest → s.regs .r = c.length → s.regs .l = c.length →
    repSem (eval litB) .l c.length s = { s with
      regs := (Function.update (Function.update (Function.update (Function.update
        (Function.update s.regs .l 0) .r 0) .x (maxF (s.regs .x) c)) .k
          (s.regs .k + (keepF c).length)) .h (if tautF c then 1 else s.regs .h))
      lists := (Function.update (Function.update s.lists 0 rest) 1
        (((keepF c).flatMap litSer).reverse ++ s.lists 1)) }
  | [], s, rest, _, h0, hr, hl => by
      refine St.eq_of (fun ρ => ?_) (fun κ => ?_) rfl rfl
      · cases ρ <;> simp [repSem, maxF, keepF, tautF, hr, hl]
      · by_cases k0 : κ = 0
        · subst k0
          simpa [repSem] using h0
        · by_cases k1 : κ = 1
          · subst k1
            simp [repSem, keepF]
          · simp [repSem, k0, k1]
  | x :: xs, s, rest, hzr, h0, hr, hl => by
      show repSem (eval litB) .l xs.length
        (eval litB { s with regs := Function.update s.regs .l xs.length }) = _
      rw [eval_litB _ x xs rest (LZ_upd s .l _ (by simp) hzr) (by simpa using h0)
        (by simpa using hr)]
      rw [lit_loop xs _ rest ?_ (by simp) (by simp) (by simp)]
      rotate_left
      · obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩ := hzr
        exact ⟨by simpa using g1, by simpa using g2, by simpa using g3, by simpa using g4,
          by simpa using g5, by simpa using g6, by simpa using g7, by simpa using g8,
          by simpa using g9, by simpa using g10, by simpa using g11, by simpa using g12⟩
      refine St.eq_of (fun ρ => ?_) (fun κ => ?_) rfl rfl
      · cases ρ <;> simp [maxF, keepF, tautF] <;>
          by_cases h1 : x ∈ xs <;> by_cases h2 : (x.1, !x.2) ∈ xs <;>
            by_cases h3 : tautF xs = true <;> simp [h1, h2, h3] <;> omega
      · by_cases k0 : κ = 0
        · subst k0
          simp
        · by_cases k1 : κ = 1
          · subst k1
            by_cases h1 : x ∈ xs <;> simp [keepF, h1]
          · simp [k0, k1]

def clT : Cmd CR (Fin 7) :=
  chain (.ifZ .h (chain (.push 2 .k) [.copy 1 2, .addC .c 1]) (.addC .t 0))
    [.wipe 1, .clr .h, .clr .k, .clr .r]

def clB : Cmd CR (Fin 7) := chain (.pop .l 0) [mov .r .l, .rep .l litB, clT]

def CZ (s : St CR (Fin 7)) : Prop :=
  LZ s ∧ s.lists 1 = [] ∧ s.regs .h = 0 ∧ s.regs .k = 0 ∧ s.regs .r = 0

theorem eval_clB (s : St CR (Fin 7)) (c : Clause) (rest : List ℕ) (hs : CZ s)
    (h0 : s.lists 0 = serClause c ++ rest) :
    eval clB s = { s with
      regs := (Function.update (Function.update (Function.update s.regs .l 0) .x
        (maxF (s.regs .x) c)) .c (s.regs .c + if tautF c then 0 else 1))
      lists := (Function.update (Function.update s.lists 0 rest) 2
        ((clOut c).reverse ++ s.lists 2)) } := by
  obtain ⟨hzr, h1, hh, hk, hr⟩ := hs
  have h0' : s.lists 0 = c.length :: (c.flatMap litSer ++ rest) := by
    rw [h0]
    rfl
  have e1 : eval (mov .r .l) (eval (.pop .l 0) s) = { s with
      regs := (Function.update (Function.update s.regs .l c.length) .r c.length)
      lists := Function.update s.lists 0 (c.flatMap litSer ++ rest) } := by
    rw [eval_mov (by decide)]
    refine St.eq_of (fun ρ => ?_) (fun κ => ?_) rfl rfl
    · cases ρ <;> simp [eval, h0']
    · by_cases k0 : κ = 0
      · subst k0
        simp [eval, h0']
      · simp [eval, k0]
  show eval (.clr .r) (eval (.clr .k) (eval (.clr .h) (eval (.wipe 1)
    (eval (.ifZ .h (chain (.push 2 .k) [.copy 1 2, .addC .c 1]) (.addC .t 0))
      (eval (.rep .l litB) (eval (mov .r .l) (eval (.pop .l 0) s))))))) = _
  rw [e1, eval_rep]
  have hzr' : LZ { s with
      regs := (Function.update (Function.update s.regs .l c.length) .r c.length)
      lists := Function.update s.lists 0 (c.flatMap litSer ++ rest) } := by
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩ := hzr
    exact ⟨by simpa using g1, by simpa using g2, by simpa using g3, by simpa using g4,
      by simpa using g5, by simpa using g6, by simpa using g7, by simpa using g8,
      by simpa using g9, by simpa using g10, by simpa using g11, by simpa using g12⟩
  simp only [Function.update_self, Function.update_of_ne (show CR.l ≠ CR.r by decide)]
  rw [lit_loop c _ rest hzr' (by simp) (by simp) (by simp)]
  by_cases ht : tautF c = true
  · refine St.eq_of (fun ρ => ?_) (fun κ => ?_) ?_ ?_
    · cases ρ <;> simp [eval, h1, ht, hh, hk, hr]
    · by_cases k0 : κ = 0
      · subst k0
        simp [eval, h1, ht]
      · by_cases k1 : κ = 1
        · subst k1
          simp [eval, h1, ht]
        · by_cases k2 : κ = 2
          · subst k2
            simp [eval, h1, ht, clOut]
          · simp [eval, h1, ht, k0, k1, k2]
    all_goals simp [eval, h1, ht]
  · refine St.eq_of (fun ρ => ?_) (fun κ => ?_) ?_ ?_
    · cases ρ <;> simp [eval, chain, h1, ht, hh, hk, hr]
    · by_cases k0 : κ = 0
      · subst k0
        simp [eval, chain, h1, ht, hh]
      · by_cases k1 : κ = 1
        · subst k1
          simp [eval, chain, h1, ht, hh]
        · by_cases k2 : κ = 2
          · subst k2
            simp [eval, chain, ht, hh, hk, h1, clOut, serClause]
            rfl
          · simp [eval, chain, h1, ht, hh, k0, k1, k2]
    all_goals simp [eval, chain, h1, ht, hh]


def cPreA : Cmd CR (Fin 7) := chain (.pop .m 0) [.rep .m clB]

def cPre : Cmd CR (Fin 7) := chain cPreA [revL 2 4 5 .t, .push 4 .c, .push 4 .x]

def clStep (c : Clause) (g : List ℕ × ℕ × ℕ) : List ℕ × ℕ × ℕ :=
  ((clOut c).reverse ++ g.1, g.2.1 + (if tautF c then 0 else 1), maxF g.2.2 c)

theorem clStep_fold : ∀ (G : CNF) (o : List ℕ) (K m : ℕ),
    G.foldl (fun g c => clStep c g) (o, K, m) =
      ((G.flatMap clOut).reverse ++ o, K + (G.filter (fun c => !tautF c)).length,
        (G.flatMap (fun c => c.map fun l => l.1 + 1)).foldl max m)
  | [], o, K, m => by simp
  | c :: G, o, K, m => by
      rw [List.foldl_cons, clStep, clStep_fold G]
      by_cases h : tautF c = true
      · simp [h, maxF, List.foldl_map, List.foldl_append]
      · simp [h, maxF, List.foldl_map, List.foldl_append]
        omega

theorem CZ_upd_m (s : St CR (Fin 7)) (k : ℕ) (h : CZ s) :
    CZ { s with regs := Function.update s.regs .m k } := by
  obtain ⟨hzr, h1, h2, h3, h4⟩ := h
  exact ⟨LZ_upd s .m k (by simp) hzr, h1, by simpa using h2, by simpa using h3, by simpa using h4⟩

theorem clean_loop (G : CNF) (s : St CR (Fin 7)) (hs : CZ s)
    (h0 : s.lists 0 = G.flatMap serClause) (hm : s.regs .m = G.length) :
    let s' := eval (.rep .m clB) s
    s'.lists 2 = (G.flatMap clOut).reverse ++ s.lists 2 ∧
      s'.regs .c = s.regs .c + (G.filter (fun c => !tautF c)).length ∧
      s'.regs .x = (G.flatMap (fun c => c.map fun l => l.1 + 1)).foldl max (s.regs .x) := by
  have key := rep_stream clB .m 0 serClause CZ (fun st => (st.lists 2, st.regs .c, st.regs .x))
    clStep (fun st k h => CZ_upd_m st k h) (fun st k => by simp)
    (fun st c rest h hq => by
      rw [eval_clB st c rest h hq]
      obtain ⟨⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩, h1, h2, h3, h4⟩ := h
      refine ⟨⟨⟨by simpa using g1, by simpa using g2, by simpa using g3, by simpa using g4,
        by simpa using g5, by simpa using g6, by simpa using g7, by simpa using g8,
        by simpa using g9, by simpa using g10, by simpa using g11, by simpa using g12⟩,
        by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4⟩,
        by simp, by simp [clStep]⟩) G s [] hs (by simp [h0])
  obtain ⟨-, -, hG⟩ := key
  rw [clStep_fold] at hG
  simp only [eval_rep, hm]
  simp only [Prod.mk.injEq] at hG
  exact ⟨hG.1, hG.2.1, hG.2.2⟩

theorem varCount_eq (G : CNF) :
    (G.flatMap (fun c => c.map fun l => l.1 + 1)).foldl max 0 = varCount G := rfl

theorem cPre_lists (G : CNF) :
    (eval cPre (load 0 (encNats (serCNF G)))).lists 4 = varCount G :: serCNF (cleanG G) := by
  have e1 : eval (.pop .m 0) (load 0 (encNats (serCNF G)) : St CR (Fin 7)) =
      { (load 0 (encNats (serCNF G)) : St CR (Fin 7)) with
        regs := Function.update (fun _ => 0) .m G.length
        lists := Function.update (Function.update (fun _ => []) 0 (serCNF G)) 0
          (G.flatMap serClause) } := by
    refine St.eq_of (fun ρ => ?_) (fun κ => ?_) rfl rfl
    · simp [eval, load, parse_encNats, serCNF]
    · simp [eval, load, parse_encNats, serCNF]
  have hs : CZ (eval (.pop .m 0) (load 0 (encNats (serCNF G)) : St CR (Fin 7))) := by
    rw [e1]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> simp
  obtain ⟨l2, lc, lx⟩ := clean_loop G _ hs (by rw [e1]; simp) (by rw [e1]; simp)
  show (eval (.push 4 .x) (eval (.push 4 .c) (eval (revL 2 4 5 .t)
    (eval (.rep .m clB) (eval (.pop .m 0) (load 0 (encNats (serCNF G))))))) ).lists 4 = _
  rw [eval_revL (by decide) (by decide)]
  generalize eval (.rep .m clB) (eval (.pop .m 0) (load 0 (encNats (serCNF G)) :
    St CR (Fin 7))) = s₂ at l2 lc lx
  have r0 : ∀ ρ, (eval (.pop .m 0) (load 0 (encNats (serCNF G)) : St CR (Fin 7))).regs ρ =
      if ρ = .m then G.length else 0 := by
    intro ρ
    rw [e1]
    by_cases h : ρ = .m <;> simp [h]
  have l20 : (eval (.pop .m 0) (load 0 (encNats (serCNF G)) : St CR (Fin 7))).lists 2 = [] := by
    rw [e1]
    simp
  rw [l20] at l2
  rw [r0] at lc lx
  obtain ⟨hA, hB⟩ := clean_ser G
  simp [eval, l2, lc, lx, varCount_eq, serCNF, hA, hB]


def SQ (M P Qb Eb Fb : ℕ) (s : St CR (Fin 7)) : Prop :=
  (encNats (s.lists 3)).length ≤ M ∧ s.regs .v ≤ M ∧ s.regs .b ≤ M ∧ s.regs .d ≤ 1 ∧
    s.regs .g ≤ 1 ∧ s.regs .p ≤ P ∧ s.regs .q ≤ Qb ∧ s.regs .e ≤ Eb ∧ s.regs .f ≤ Fb ∧
    s.regs .t = 0

def SC (M : ℕ) : St CR (Fin 7) → Prop := SQ M 0 0 0 0

theorem tri_sc1 (M : ℕ) : Tri (SQ M 0 0 0 0) (SQ M M 0 0 0) (.pop .p 3) (2 * M + 2) := by
  intro s ⟨h3, hv, hb, hd, hg, hp, hq, he, hf, ht⟩
  have a1 := headD_le_encNats (s.lists 3)
  have a3 := encNats_tail_le (s.lists 3)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp [eval, cost] at a1 ⊢ <;> omega

theorem tri_sc2 (M : ℕ) : Tri (SQ M M 0 0 0) (SQ M M M 0 0) (.pop .q 3) (2 * M + 2) := by
  intro s ⟨h3, hv, hb, hd, hg, hp, hq, he, hf, ht⟩
  have a1 := headD_le_encNats (s.lists 3)
  have a3 := encNats_tail_le (s.lists 3)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp [eval, cost] at a1 ⊢ <;> omega

theorem tri_sc3 (M : ℕ) :
    Tri (SQ M M M 0 0) (SQ M M M 1 0) (cmpEq .e .p .v .t 1 0) (32 * (M + 1)) := by
  intro s ⟨h3, hv, hb, hd, hg, hp, hq, he, hf, ht⟩
  refine ⟨?_, cost_cmpEq (by decide) (by decide) (by decide) 1 0 s (by omega) hp hv (by omega)⟩
  rw [eval_cmpEq (by decide) (by decide) (by decide)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> (try split_ifs) <;> omega

theorem tri_sc4 (M : ℕ) :
    Tri (SQ M M M 1 0) (SQ M M M 1 1) (cmpEq .f .q .b .t 1 0) (32 * (M + 1)) := by
  intro s ⟨h3, hv, hb, hd, hg, hp, hq, he, hf, ht⟩
  refine ⟨?_, cost_cmpEq (by decide) (by decide) (by decide) 1 0 s (by omega) hq hb (by omega)⟩
  rw [eval_cmpEq (by decide) (by decide) (by decide)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> (try split_ifs) <;> omega

theorem tri_sc5 (M : ℕ) :
    Tri (SQ M M M 1 1) (SQ M M M 1 1)
      (.ifZ .e (.addC .t 0) (.ifZ .f (setC .g 1) (setC .d 1))) 8 := by
  intro s ⟨h3, hv, hb, hd, hg, hp, hq, he, hf, ht⟩
  by_cases e0 : s.regs .e = 0
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp [eval, cost, e0] <;> omega
  · by_cases f0 : s.regs .f = 0
    · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
        simp [eval, cost, setC, e0, f0] <;> omega
    · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
        simp [eval, cost, setC, e0, f0] <;> omega

theorem tri_sc6 (M : ℕ) : Tri (SQ M M M 1 1) (SQ M 0 M 1 1) (.clr .p) (2 * M + 1) := by
  intro s ⟨h3, hv, hb, hd, hg, hp, hq, he, hf, ht⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp [eval, cost] <;> omega

theorem tri_sc7 (M : ℕ) : Tri (SQ M 0 M 1 1) (SQ M 0 0 1 1) (.clr .q) (2 * M + 1) := by
  intro s ⟨h3, hv, hb, hd, hg, hp, hq, he, hf, ht⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp [eval, cost] <;> omega

theorem tri_sc8 (M : ℕ) : Tri (SQ M 0 0 1 1) (SQ M 0 0 0 1) (.clr .e) 3 := by
  intro s ⟨h3, hv, hb, hd, hg, hp, hq, he, hf, ht⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp [eval, cost] <;> omega

theorem tri_sc9 (M : ℕ) : Tri (SQ M 0 0 0 1) (SQ M 0 0 0 0) (.clr .f) 3 := by
  intro s ⟨h3, hv, hb, hd, hg, hp, hq, he, hf, ht⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp [eval, cost] <;> omega

theorem tri_scanB (M : ℕ) : Tri (SC M) (SC M) scanB (200 * M + 200) :=
  ((tri_sc1 M).seq ((tri_sc2 M).seq ((tri_sc3 M).seq ((tri_sc4 M).seq ((tri_sc5 M).seq
    ((tri_sc6 M).seq ((tri_sc7 M).seq ((tri_sc8 M).seq (tri_sc9 M))))))))).mono
    (fun _ h => h) (fun _ h => h) (by omega)

theorem SC_down (M : ℕ) (s : St CR (Fin 7)) (k : ℕ) (h : SC M s) :
    SC M { s with regs := Function.update s.regs .w k } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  show SQ M 0 0 0 0 _
  exact ⟨h1, by simpa using h2, by simpa using h3, by simpa using h4, by simpa using h5,
    by simpa using h6, by simpa using h7, by simpa using h8, by simpa using h9, by simpa using h10⟩

theorem tri_scanLoop (M : ℕ) :
    Tri (fun s => SC M s ∧ s.regs .w ≤ M) (SC M) (.rep .w scanB)
      (M * (200 * M + 200 + 1) + 1) := by
  have h := Tri.rep (N := M) (I := fun s => SC M s ∧ s.regs .w ≤ M) (.w : CR)
    (b := scanB) (B := 200 * M + 200)
    (fun s hs => by
      obtain ⟨h1, h2⟩ := tri_scanB M s hs.1
      refine ⟨⟨h1, ?_⟩, h2⟩
      rw [eval_regs .w scanB (by simp [scanB, chain, cmpEq, cmpLe, minus, mov, setC, touches])]
      exact hs.2)
    (by simp [scanB, chain, cmpEq, cmpLe, minus, mov, setC, touches])
    (fun s k hs hk => ⟨SC_down M s k hs.1, by simp; omega⟩) (fun s hs => hs.2)
  exact h.mono (fun _ h => h) (fun _ h => h.1) le_rfl


def LP (M : ℕ) (s : St CR (Fin 7)) : Prop :=
  (encNats (s.lists 0)).length ≤ M ∧ s.lists 3 = [] ∧ s.regs .v = 0 ∧ s.regs .b = 0 ∧
    s.regs .p = 0 ∧ s.regs .q = 0 ∧ s.regs .e = 0 ∧ s.regs .f = 0 ∧ s.regs .d = 0 ∧
    s.regs .g = 0 ∧ s.regs .t = 0 ∧ s.regs .u = 0 ∧ s.regs .w = 0 ∧ s.regs .r ≤ M ∧
    s.regs .x ≤ M + 1 ∧ s.regs .h ≤ 1

def LF (M K EL : ℕ) (s : St CR (Fin 7)) : Prop :=
  (encNats (s.lists 0)).length ≤ M ∧ s.regs .r ≤ M ∧ s.regs .x ≤ M + 1 ∧ s.regs .h ≤ 1 ∧
    s.regs .u = 0 ∧ s.regs .k = K ∧ (encNats (s.lists 1)).length = EL

theorem tri_litA (M K EL : ℕ) :
    Tri (fun s => LP M s ∧ s.regs .k = K ∧ (encNats (s.lists 1)).length = EL)
      (fun s => SC M s ∧ s.regs .w ≤ M ∧ LF M K EL s) litA (40 * M + 40) := by
  intro s ⟨⟨h0, h3, hv, hb, hp, hq, he, hf, hd, hg, ht, hu, hw, hr, hx, hh⟩, hk, hE⟩
  obtain ⟨A, B, T, hA, hB, hT, hc⟩ : ∃ A B T, (s.lists 0).headD 0 = A ∧
      (s.lists 0).tail.headD 0 = B ∧ (s.lists 0).tail.tail = T ∧
      A + B + (encNats T).length ≤ (encNats (s.lists 0)).length := by
    refine ⟨_, _, _, rfl, rfl, rfl, ?_⟩
    rcases hl : s.lists 0 with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp [encNats_nil]
    · simp [encNats_cons_length, encNats_nil]
    · simp [encNats_cons_length]
      omega
  have hA' : (s.lists 0).head?.getD 0 = A := by simpa using hA
  have hB' : (s.lists 0)[1]?.getD 0 = B := by simpa using hB
  by_cases hm : A + 1 ≤ s.regs .x
  · have hzr : A + 1 - s.regs .x = 0 := by omega
    refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
      simp [litA, chain, mov, setL, eval, cost, hzr, h3, hA', hB', hT, hp, hq, he, hf, hd, hg, ht,
        hu, hw, hk, hE, encNats_nil] <;> omega
  · have hzr : A + 1 - s.regs .x ≠ 0 := by omega
    refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
      simp [litA, chain, mov, setL, eval, cost, hzr, h3, hA', hB', hT, hp, hq, he, hf, hd, hg, ht,
        hu, hw, hk, hE, encNats_nil] <;> omega

theorem tri_scanLoopF (M K EL : ℕ) :
    Tri (fun s => SC M s ∧ s.regs .w ≤ M ∧ LF M K EL s)
      (fun s => SC M s ∧ s.regs .w = 0 ∧ LF M K EL s)
      (.rep .w scanB) (M * (200 * M + 200 + 1) + 1) := by
  intro s ⟨hs, hw, h0, hr, hx, hh, hu, hk, hE⟩
  obtain ⟨g1, g2⟩ := tri_scanLoop M s ⟨hs, hw⟩
  have nt : ∀ ρ ∈ [CR.r, .x, .h, .u, .k], ¬ touches ρ (.rep .w scanB) := by
    intro ρ hρ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hρ
    rcases hρ with rfl | rfl | rfl | rfl | rfl <;>
      simp [scanB, chain, cmpEq, cmpLe, minus, mov, setC, touches]
  have nl : ∀ i : Fin 7, i ≠ 3 → ¬ touchesL i (.rep .w scanB) := by
    intro i hi
    simp [scanB, chain, cmpEq, cmpLe, minus, mov, setC, touchesL, Ne.symm hi]
  have hw0 : (eval (.rep .w scanB) s).regs .w = 0 := by
    rw [eval_rep]
    rcases h : s.regs .w with _ | n
    · simp [repSem, h]
    · exact repSem_counter scanB .w
        (by simp [scanB, chain, cmpEq, cmpLe, minus, mov, setC, touches]) n s
  refine ⟨⟨g1, hw0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, g2⟩
  · rw [eval_lists 0 _ (nl 0 (by decide))]
    exact h0
  · rw [eval_regs CR.r _ (nt .r (by simp))]
    exact hr
  · rw [eval_regs CR.x _ (nt .x (by simp))]
    exact hx
  · rw [eval_regs CR.h _ (nt .h (by simp))]
    exact hh
  · rw [eval_regs CR.u _ (nt .u (by simp))]
    exact hu
  · rw [eval_regs CR.k _ (nt .k (by simp))]
    exact hk
  · rw [eval_lists 1 _ (nl 1 (by decide))]
    exact hE

theorem tri_litC (M K EL : ℕ) :
    Tri (fun s => SC M s ∧ s.regs .w = 0 ∧ LF M K EL s)
      (fun s => LP M s ∧ ((s.regs .k = K ∧ (encNats (s.lists 1)).length = EL) ∨
        (s.regs .k = K + 1 ∧ (encNats (s.lists 1)).length ≤ EL + 2 * M + 2))) litC
      (20 * M + 40) := by
  intro s ⟨⟨h3, hv, hb, hd, hg, hp, hq, he, hf, ht⟩, hw, h0, hr, hx, hh, hu, hk, hE⟩
  have hp' : s.regs .p = 0 := by omega
  have hq' : s.regs .q = 0 := by omega
  have he' : s.regs .e = 0 := by omega
  have hf' : s.regs .f = 0 := by omega
  by_cases d0 : s.regs .d = 0 <;> by_cases g0 : s.regs .g = 0
  · refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, Or.inr ⟨?_, ?_⟩⟩,
      ?_⟩ <;> simp [litC, chain, setC, eval, cost, d0, g0, hp', hq', he', hf', ht, hu, hk, hE,
        encNats_cons_length] <;> omega
  · refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, Or.inr ⟨?_, ?_⟩⟩,
      ?_⟩ <;> simp [litC, chain, setC, eval, cost, d0, g0, hp', hq', he', hf', ht, hu, hk, hE,
        encNats_cons_length] <;> omega
  · refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, Or.inl ⟨?_, ?_⟩⟩,
      ?_⟩ <;> simp [litC, chain, setC, eval, cost, d0, g0, hp', hq', he', hf', ht, hu, hk, hE] <;>
      omega
  · refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, Or.inl ⟨?_, ?_⟩⟩,
      ?_⟩ <;> simp [litC, chain, setC, eval, cost, d0, g0, hp', hq', he', hf', ht, hu, hk, hE] <;>
      omega

theorem tri_litB (M K EL : ℕ) :
    Tri (fun s => LP M s ∧ s.regs .k = K ∧ (encNats (s.lists 1)).length = EL)
      (fun s => LP M s ∧ ((s.regs .k = K ∧ (encNats (s.lists 1)).length = EL) ∨
        (s.regs .k = K + 1 ∧ (encNats (s.lists 1)).length ≤ EL + 2 * M + 2))) litB
      (300 * (M + 1) ^ 2) :=
  ((tri_litA M K EL).seq ((tri_scanLoopF M K EL).seq (tri_litC M K EL))).mono
    (fun _ h => h) (fun _ h => h) (by nlinarith)


theorem LP_upd_l (M : ℕ) (s : St CR (Fin 7)) (k : ℕ) (h : LP M s) :
    LP M { s with regs := Function.update s.regs .l k } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := h
  exact ⟨h1, h2, by simpa using h3, by simpa using h4, by simpa using h5, by simpa using h6,
    by simpa using h7, by simpa using h8, by simpa using h9, by simpa using h10,
    by simpa using h11, by simpa using h12, by simpa using h13, by simpa using h14,
    by simpa using h15, by simpa using h16⟩

theorem tri_litLoop (M L₀ : ℕ) (hL : L₀ ≤ M) :
    Tri (fun s => LP M s ∧ s.regs .k = 0 ∧ s.lists 1 = [] ∧ s.regs .l = L₀)
      (fun s => LP M s ∧ s.regs .k ≤ M ∧ (encNats (s.lists 1)).length ≤ (2 * M + 2) * M ∧
        s.regs .l = 0) (.rep .l litB) (L₀ * (300 * (M + 1) ^ 2 + 1) + 1) := by
  intro s ⟨hs, hk, h1, hl⟩
  let I : ℕ → St CR (Fin 7) → Prop := fun j st => LP M st ∧ st.regs .k + j ≤ L₀ ∧
    (encNats (st.lists 1)).length ≤ (2 * M + 2) * st.regs .k
  have step : ∀ j st, I (j + 1) st →
      I j (eval litB { st with regs := Function.update st.regs .l j }) ∧
        cost litB { st with regs := Function.update st.regs .l j } ≤ 300 * (M + 1) ^ 2 := by
    rintro j st ⟨g1, g2, g3⟩
    obtain ⟨⟨r1, r2⟩, r3⟩ := tri_litB M (st.regs .k) (encNats (st.lists 1)).length
      { st with regs := Function.update st.regs .l j } ⟨LP_upd_l M st j g1, by simp, rfl⟩
    refine ⟨⟨r1, ?_, ?_⟩, r3⟩
    · rcases r2 with ⟨e1, -⟩ | ⟨e1, -⟩ <;> rw [e1] <;> omega
    · rcases r2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1, e2]
        exact g3
      · rw [e1]
        nlinarith
  have hI : I L₀ s := ⟨hs, by omega, by simp [h1, hk, encNats_nil]⟩
  refine ⟨?_, ?_⟩
  · have fin := repSem_induct (eval litB) .l I (fun j st h => (step j st h).1) L₀ s hI
    rw [eval_rep, hl]
    obtain ⟨f1, f2, f3⟩ := fin
    refine ⟨f1, by omega, le_trans f3 (Nat.mul_le_mul_left _ (by omega)), ?_⟩
    rcases L₀ with _ | n
    · simpa [repSem] using hl
    · exact repSem_counter litB .l (by simp [litB, litA, litC, scanB, chain, cmpEq, cmpLe, minus,
        mov, setC, setL, touches]) n s
  · rw [cost_rep, hl]
    exact repCost_le (eval litB) (cost litB) .l I (300 * (M + 1) ^ 2) step L₀ s hI

def CP (M C : ℕ) (s : St CR (Fin 7)) : Prop :=
  CZ s ∧ (encNats (s.lists 0)).length ≤ M ∧ s.regs .x ≤ M + 1 ∧ s.regs .l = 0 ∧ s.regs .c = C

theorem clB_arith (M : ℕ) : (2 * M + 2) * M ≤ 2 * (M + 1) ^ 2 ∧
    M * (300 * (M + 1) ^ 2 + 1) ≤ 301 * (M + 1) ^ 3 ∧ (M + 1) ^ 2 ≤ (M + 1) ^ 3 ∧
      M + 1 ≤ (M + 1) ^ 2 := by
  refine ⟨by nlinarith, by nlinarith, pow_mono_le (by omega) (by norm_num), by nlinarith⟩

theorem clB_eval (s : St CR (Fin 7)) :
    eval clB s = eval clT (eval (.rep .l litB) (eval (mov .r .l) (eval (.pop .l 0) s))) := rfl

theorem clB_cost (s : St CR (Fin 7)) :
    cost clB s = cost (.pop .l 0) s + (cost (mov .r .l) (eval (.pop .l 0) s) +
      (cost (.rep .l litB) (eval (mov .r .l) (eval (.pop .l 0) s)) +
        cost clT (eval (.rep .l litB) (eval (mov .r .l) (eval (.pop .l 0) s))))) := rfl

theorem tri_clB (M C : ℕ) :
    Tri (CP M C) (fun s => CP M (s.regs .c) s ∧ s.regs .c ≤ C + 1) clB
      (400 * (M + 1) ^ 3 + 400 * (M + 1) ^ 2) := by
  intro s ⟨⟨⟨hv, hb, hp, hq, he, hf, hd, hg, ht, hu, hw, h3⟩, h1, hh, hk, hr⟩, h0, hx, hl, hc⟩
  have a1 := headD_le_encNats (s.lists 0)
  have a3 := encNats_tail_le (s.lists 0)
  obtain ⟨s₂, e2, c12, g1, g2, g3, g4, g5⟩ : ∃ s₂, eval (mov .r .l) (eval (.pop .l 0) s) = s₂ ∧
      cost (.pop .l 0) s + cost (mov .r .l) (eval (.pop .l 0) s) ≤ 6 * M + 6 ∧ LP M s₂ ∧
      s₂.regs .k = 0 ∧ s₂.lists 1 = [] ∧ s₂.regs .l ≤ M ∧ s₂.regs .c = C := by
    refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [cost_mov_eq (by decide)]
      simp [eval, cost, hr, hl] at a1 ⊢
      omega
    · rw [eval_mov (by decide)]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [eval, hv, hb, hp, hq, he, hf, hd, hg, ht, hu, hw, h3, hx, hh] at a1 a3 ⊢ <;> omega
    · rw [eval_mov (by decide)]
      simp [eval, hk]
    · rw [eval_mov (by decide)]
      simp [eval, h1]
    · rw [eval_mov (by decide)]
      simp [eval] at a1 ⊢
      omega
    · rw [eval_mov (by decide)]
      simp [eval, hc]
  obtain ⟨⟨q1, q2, q3, q4⟩, q5⟩ := tri_litLoop M (s₂.regs .l) g4 s₂ ⟨g1, g2, g3, rfl⟩
  have qc : (eval (.rep .l litB) s₂).regs .c = C := by
    rw [eval_regs CR.c _ (by simp [litB, litA, litC, scanB, chain, cmpEq, cmpLe, minus, mov, setC,
      setL, touches])]
    exact g5
  rw [clB_eval, clB_cost, e2]
  have hL := Nat.mul_le_mul_right (300 * (M + 1) ^ 2 + 1) g4
  generalize eval (.rep .l litB) s₂ = s₃ at q1 q2 q3 q4 q5 qc ⊢
  obtain ⟨r0, r3, rv, rb, rp, rq, re, rf, rd, rg, rt, ru, rw, rr, rx, rh⟩ := q1
  obtain ⟨k1, k2, k3, k4⟩ := clB_arith M
  have ct : cost clT s₃ ≤ 6 * ((2 * M + 2) * M) + 8 * M + 20 := by
    by_cases h0' : s₃.regs .h = 0 <;> simp [clT, eval, cost, chain, h0'] <;> omega
  have post : CP M ((eval clT s₃).regs .c) (eval clT s₃) ∧ (eval clT s₃).regs .c ≤ C + 1 := by
    by_cases h0' : s₃.regs .h = 0
    · refine ⟨⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_,
        rfl⟩, ?_⟩ <;> simp [clT, eval, chain, h0', rv, rb, rp, rq, re, rf, rd, rg, rt, ru, rw, r3,
          rx, q4, qc]
      omega
    · refine ⟨⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_,
        rfl⟩, ?_⟩ <;> simp [clT, eval, chain, h0', rv, rb, rp, rq, re, rf, rd, rg, rt, ru, rw, r3,
          rx, q4, qc]
      omega
  exact ⟨post, by omega⟩


theorem CP_upd_m (M C : ℕ) (s : St CR (Fin 7)) (k : ℕ) (h : CP M C s) :
    CP M C { s with regs := Function.update s.regs .m k } := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨CZ_upd_m s k h1, h2, by simpa using h3, by simpa using h4, by simpa using h5⟩

theorem tri_clLoop (M m₀ : ℕ) :
    Tri (fun s => CP M 0 s ∧ s.regs .m = m₀) (fun s => ∃ C, CP M C s ∧ C ≤ m₀) (.rep .m clB)
      (m₀ * (400 * (M + 1) ^ 3 + 400 * (M + 1) ^ 2 + 1) + 1) := by
  intro s ⟨hs, hm⟩
  let I : ℕ → St CR (Fin 7) → Prop := fun j st => ∃ C, CP M C st ∧ C + j ≤ m₀
  have step : ∀ j st, I (j + 1) st →
      I j (eval clB { st with regs := Function.update st.regs .m j }) ∧
        cost clB { st with regs := Function.update st.regs .m j } ≤
          400 * (M + 1) ^ 3 + 400 * (M + 1) ^ 2 := by
    rintro j st ⟨C, hC, hj⟩
    obtain ⟨⟨r1, r2⟩, r3⟩ := tri_clB M C _ (CP_upd_m M C st j hC)
    exact ⟨⟨_, r1, by omega⟩, r3⟩
  have hI : I m₀ s := ⟨0, hs, by omega⟩
  refine ⟨?_, ?_⟩
  · rw [eval_rep, hm]
    obtain ⟨C, h1, h2⟩ := repSem_induct (eval clB) .m I (fun j st h => (step j st h).1) m₀ s hI
    exact ⟨C, h1, by omega⟩
  · rw [cost_rep, hm]
    exact repCost_le (eval clB) (cost clB) .m I _ step m₀ s hI

theorem WF_cPreA : WF cPreA := by
  simp [cPreA, clB, clT, litB, litA, litC, scanB, chain, cmpEq, cmpLe, minus, mov, setC, setL,
    WF, touches]

theorem WF_cPre : WF cPre := by
  simp [cPre, cPreA, clB, clT, litB, litA, litC, scanB, chain, cmpEq, cmpLe, minus, mov, setC,
    setL, revL, rev, WF, touches, touchesL]

theorem NoOutput_cPre : NoOutput cPre := by
  simp [cPre, cPreA, clB, clT, litB, litA, litC, scanB, chain, cmpEq, cmpLe, minus, mov, setC,
    setL, revL, rev, NoOutput]

theorem not_touchesL_cPre : ¬ touchesL 6 cPre := by
  simp [cPre, cPreA, clB, clT, litB, litA, litC, scanB, chain, cmpEq, cmpLe, minus, mov, setC,
    setL, revL, rev, touchesL]

theorem cPreA_cost (l : List ℕ) (M : ℕ) (hM : (encNats l).length ≤ M) :
    cost cPreA (load 0 (encNats l)) ≤ 1000 * (M + 1) ^ 4 ∧
      ∃ C, CP M C (eval cPreA (load 0 (encNats l))) ∧ C ≤ M := by
  have a1 := headD_le_encNats l
  have a3 := encNats_tail_le l
  have s1 : CP M 0 (eval (Cmd.pop CR.m 0) (load 0 (encNats l) : St CR (Fin 7))) ∧
      (eval (Cmd.pop CR.m 0) (load 0 (encNats l) : St CR (Fin 7))).regs .m = l.headD 0 := by
    refine ⟨⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩,
      ?_⟩ <;> simp [eval, load, parse_encNats]
    omega
  obtain ⟨⟨C, hC, hCm⟩, c2⟩ := tri_clLoop M (l.headD 0) _ s1
  have e : cost cPreA (load 0 (encNats l)) = cost (Cmd.pop CR.m 0) (load 0 (encNats l)) +
      cost (Cmd.rep CR.m clB) (eval (Cmd.pop CR.m 0) (load 0 (encNats l))) := rfl
  refine ⟨?_, C, hC, by omega⟩
  rw [e]
  have k1 := Nat.mul_le_mul_right (400 * (M + 1) ^ 3 + 400 * (M + 1) ^ 2 + 1)
    (show l.headD 0 ≤ M by omega)
  have k2 : M * (400 * (M + 1) ^ 3 + 400 * (M + 1) ^ 2 + 1) ≤ 801 * (M + 1) ^ 4 := by
    have : (M + 1) ^ 2 ≤ (M + 1) ^ 3 := pow_mono_le (by omega) (by norm_num)
    nlinarith
  have k3 : M + 1 ≤ (M + 1) ^ 4 := by
    simpa using pow_mono_le (show 1 ≤ M + 1 by omega) (show 1 ≤ 4 by norm_num)
  refine le_trans (Nat.add_le_add (show _ ≤ 2 * M + 2 by
    simp [cost, load, parse_encNats] at a1 ⊢
    omega) c2) ?_
  omega

theorem cPre_arith (M W B : ℕ) (hB : B ≤ 1000 * (M + 1) ^ 4) :
    B + (8 * (M + W * B + 1) ^ 2 + (1 + (4 * M + 2) + (1 + (4 * (M + 1) + 2)))) ≤
      10 ^ 7 * (W + 1) ^ 2 * (M + 1) ^ 8 := by
  have hP : 1 ≤ M + 1 := by omega
  have p4 : (M + 1) ^ 4 ≤ (M + 1) ^ 8 := pow_mono_le hP (by norm_num)
  have p1 : M + 1 ≤ (M + 1) ^ 4 := by simpa using pow_mono_le hP (show 1 ≤ 4 by norm_num)
  have w1 : 1 ≤ (W + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have a1 : M + W * B + 1 ≤ 1001 * (W + 1) * (M + 1) ^ 4 := by
    have := Nat.mul_le_mul (show W ≤ W + 1 by omega) hB
    nlinarith
  have a2 := Nat.pow_le_pow_left a1 2
  have e2 : (1001 * (W + 1) * (M + 1) ^ 4) ^ 2 = 1002001 * (W + 1) ^ 2 * (M + 1) ^ 8 := by ring
  have a3 : (M + 1) ^ 4 ≤ (W + 1) ^ 2 * (M + 1) ^ 8 :=
    le_trans p4 (Nat.le_mul_of_pos_left _ (by omega))
  nlinarith

theorem cPre_cost (l : List ℕ) :
    cost cPre (load 0 (encNats l)) ≤
      10 ^ 7 * (wt cPreA + 1) ^ 2 * ((encNats l).length + 1) ^ 8 := by
  set M := (encNats l).length with hM
  obtain ⟨c1, C, hC, hCM⟩ := cPreA_cost l M le_rfl
  have hsz := size_eval cPreA WF_cPreA (wt cPreA) le_rfl (load 0 (encNats l))
  have h0 : St.size (load 0 (encNats l) : St CR (Fin 7)) = M := by
    rw [size_load, parse_encNats]
  have nl : ∀ i : Fin 7, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 3 →
      (eval cPreA (load 0 (encNats l))).lists i = [] := by
    intro i h0' h1 h2 h3'
    rw [eval_lists i cPreA (by simp [cPreA, clB, clT, litB, litA, litC, scanB, chain, cmpEq,
      cmpLe, minus, mov, setC, setL, touchesL, Ne.symm h0', Ne.symm h1, Ne.symm h2, Ne.symm h3'])]
    exact load_lists_ne h0' _
  have l4 := nl 4 (by decide) (by decide) (by decide) (by decide)
  have l5 := nl 5 (by decide) (by decide) (by decide) (by decide)
  have e : cost cPre (load 0 (encNats l)) = cost cPreA (load 0 (encNats l)) +
      (cost (revL 2 4 5 .t) (eval cPreA (load 0 (encNats l))) +
        (cost (.push 4 .c) (eval (revL 2 4 5 .t) (eval cPreA (load 0 (encNats l)))) +
          cost (.push 4 .x) (eval (.push 4 .c) (eval (revL 2 4 5 .t)
            (eval cPreA (load 0 (encNats l))))))) := rfl
  rw [e]
  have harith := cPre_arith M (wt cPreA) _ c1
  generalize cost cPreA (load 0 (encNats l)) = B at harith hsz ⊢
  generalize eval cPreA (load 0 (encNats l)) = s₂ at hC hsz l4 l5 ⊢
  rw [h0] at hsz
  have hL2 := lists_le_size s₂ 2
  obtain ⟨⟨⟨hv, hb, hp, hq, he, hf, hd, hg, ht, hu, hw, h3⟩, -, -, -, -⟩, -, hx, -, hc⟩ := hC
  have cr := cost_revL (q := (2 : Fin 7)) (q' := 4) (t := 5) (by decide) (by decide) CR.t s₂
    (M := M + wt cPreA * B) (by omega) (by omega) (by rw [l4]; simp [encNats_nil])
    (by rw [l5]; simp [encNats_nil])
  have r1 : (eval (revL 2 4 5 .t) s₂).regs .c = s₂.regs .c := by
    rw [eval_revL (by decide) (by decide)]
    simp
  have r2 : (eval (revL 2 4 5 .t) s₂).regs .x = s₂.regs .x := by
    rw [eval_revL (by decide) (by decide)]
    simp
  have cp1 : cost (.push 4 .c) (eval (revL 2 4 5 .t) s₂) = 1 + (4 * s₂.regs .c + 2) := by
    rw [← r1]
    rfl
  have cp2 : cost (.push 4 .x) (eval (.push 4 .c) (eval (revL 2 4 5 .t) s₂)) =
      1 + (4 * s₂.regs .x + 2) := by
    rw [← r2]
    rfl
  rw [cp1, cp2]
  omega

end Cmd

theorem clean_polyMap :
    PolyMap serCNF (fun p : ℕ × CNF => p.1 :: serCNF p.2) (fun G => (varCount G, cleanG G)) :=
  PolyMap.of_pre Cmd.cPre Cmd.WF_cPre (q := 0) (o := 4) (t := 6) (by decide) (by decide) CR.t
    Cmd.not_touchesL_cPre Cmd.NoOutput_cPre _ _ Cmd.cPre_cost (fun G => Cmd.cPre_lists G)

theorem spares_one (l : Lit) : (spares [l]).getD 0 0 = (if l.1 = 0 then 1 else 0) ∧
    (spares [l]).getD 1 0 = (if l.1 ≤ 1 then 2 else 1) := by
  obtain ⟨v, b⟩ := l
  rcases v with _ | _ | _ | _ | v <;> simp [spares]

def spareVal (v₁ v₂ : ℕ) : ℕ :=
  if (if v₁ = 0 then 1 else 0) + (if v₂ = 0 then 1 else 0) = 0 then 0
    else if (if v₁ = 1 then 1 else 0) + (if v₂ = 1 then 1 else 0) = 0 then 1 else 2

theorem spares_two (l₁ l₂ : Lit) : (spares [l₁, l₂])[0]?.getD 0 = spareVal l₁.1 l₂.1 := by
  obtain ⟨v, b⟩ := l₁
  obtain ⟨w, c⟩ := l₂
  rcases v with _ | _ | _ | _ | v <;> rcases w with _ | _ | _ | _ | w <;> simp [spares, spareVal]

def splitFold (n : ℕ) (cs : CNF) : ℕ × CNF :=
  cs.foldl (fun acc c => (acc.1 + auxCount c, acc.2 ++ splitWide acc.1 c)) (n, [])

theorem norm3_eq (G : CNF) : norm3 G = splitFold (max (varCount G) 3) (cleanG G) := rfl

theorem norm3_polyMap_of_split
    (h : PolyMap (fun p : ℕ × CNF => p.1 :: serCNF p.2) (fun p : ℕ × CNF => p.1 :: serCNF p.2)
      (fun p => splitFold (max p.1 3) p.2)) :
    PolyMap serCNF (fun p : ℕ × CNF => p.1 :: serCNF p.2) norm3 :=
  (clean_polyMap.comp h).congr (fun G => by simp [norm3_eq])

end B0016.Poly
