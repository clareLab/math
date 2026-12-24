module

public import B0015.Registers.Remap

@[expose] public section

namespace B0015.Poly

open B0015.Statements B0015 Cmd

namespace Cmd

def rb : Cmd ℕ ℕ → ℕ
  | .emit _ => 0
  | .put r | .clr r | .addC r _ | .subC r _ | .push _ r | .pop r _ => r + 1
  | .add r r' | .sub r r' => max (r + 1) (r' + 1)
  | .wipe _ | .copy _ _ | .app _ _ | .outL _ => 0
  | .seq c₁ c₂ | .ifNil _ c₁ c₂ | .eachBit c₁ c₂ => max (rb c₁) (rb c₂)
  | .rep r b | .each r _ b => max (r + 1) (rb b)
  | .ifZ r c₁ c₂ => max (r + 1) (max (rb c₁) (rb c₂))

def lb : Cmd ℕ ℕ → ℕ
  | .emit _ | .put _ | .clr _ | .addC _ _ | .subC _ _ | .add _ _ | .sub _ _ => 0
  | .push q _ | .pop _ q | .wipe q | .outL q => q + 1
  | .copy q q' | .app q q' => max (q + 1) (q' + 1)
  | .seq c₁ c₂ | .ifZ _ c₁ c₂ | .eachBit c₁ c₂ => max (lb c₁) (lb c₂)
  | .rep _ b => lb b
  | .each _ q b => max (q + 1) (lb b)
  | .ifNil q c₁ c₂ => max (q + 1) (max (lb c₁) (lb c₂))

theorem remap_mod_self : ∀ (c : Cmd ℕ ℕ) (K K' : ℕ), rb c ≤ K → lb c ≤ K' →
    remap (fun j => j % K) (fun q => q % K') c = c
  | .emit _, _, _, _, _ => rfl
  | .put r, K, _, h, _ | .clr r, K, _, h, _ | .addC r _, K, _, h, _ | .subC r _, K, _, h, _ => by
      simp only [rb] at h
      simp only [remap, Nat.mod_eq_of_lt (show r < K by omega)]
  | .add r r', K, _, h, _ | .sub r r', K, _, h, _ => by
      simp only [rb, max_le_iff] at h
      simp only [remap, Nat.mod_eq_of_lt (show r < K by omega),
        Nat.mod_eq_of_lt (show r' < K by omega)]
  | .push q r, K, K', h, h' | .pop r q, K, K', h, h' => by
      simp only [rb, lb] at h h'
      simp only [remap, Nat.mod_eq_of_lt (show r < K by omega),
        Nat.mod_eq_of_lt (show q < K' by omega)]
  | .wipe q, _, K', _, h' | .outL q, _, K', _, h' => by
      simp only [lb] at h'
      simp only [remap, Nat.mod_eq_of_lt (show q < K' by omega)]
  | .copy q q', _, K', _, h' | .app q q', _, K', _, h' => by
      simp only [lb, max_le_iff] at h'
      simp only [remap, Nat.mod_eq_of_lt (show q < K' by omega),
        Nat.mod_eq_of_lt (show q' < K' by omega)]
  | .seq c₁ c₂, K, K', h, h' => by
      simp only [rb, lb, max_le_iff] at h h'
      simp only [remap, remap_mod_self c₁ K K' h.1 h'.1, remap_mod_self c₂ K K' h.2 h'.2]
  | .eachBit c₁ c₂, K, K', h, h' => by
      simp only [rb, lb, max_le_iff] at h h'
      simp only [remap, remap_mod_self c₁ K K' h.1 h'.1, remap_mod_self c₂ K K' h.2 h'.2]
  | .ifNil q c₁ c₂, K, K', h, h' => by
      simp only [rb, lb, max_le_iff] at h h'
      simp only [remap, remap_mod_self c₁ K K' h.1 h'.2.1, remap_mod_self c₂ K K' h.2 h'.2.2,
        Nat.mod_eq_of_lt (show q < K' by omega)]
  | .ifZ r c₁ c₂, K, K', h, h' => by
      simp only [rb, lb, max_le_iff] at h h'
      simp only [remap, remap_mod_self c₁ K K' h.2.1 h'.1, remap_mod_self c₂ K K' h.2.2 h'.2,
        Nat.mod_eq_of_lt (show r < K by omega)]
  | .rep r b, K, K', h, h' => by
      simp only [rb, lb, max_le_iff] at h h'
      simp only [remap, remap_mod_self b K K' h.2 h', Nat.mod_eq_of_lt (show r < K by omega)]
  | .each r q b, K, K', h, h' => by
      simp only [rb, lb, max_le_iff] at h h'
      simp only [remap, remap_mod_self b K K' h.2 h'.2, Nat.mod_eq_of_lt (show r < K by omega),
        Nat.mod_eq_of_lt (show q < K' by omega)]

def toFin (c : Cmd ℕ ℕ) : Cmd (Fin (rb c + 1)) (Fin (lb c + 3)) :=
  remap (fun j => (⟨j % (rb c + 1), Nat.mod_lt _ (by omega)⟩ : Fin (rb c + 1)))
    (fun q => (⟨q % (lb c + 3), Nat.mod_lt _ (by omega)⟩ : Fin (lb c + 3))) c

theorem remap_toFin (c : Cmd ℕ ℕ) : remap Fin.val Fin.val (toFin c) = c := by
  rw [toFin, remap_remap]
  exact remap_mod_self c _ _ (by omega) (by omega)

section Grow

variable {R Q : Type} [DecidableEq R] [DecidableEq Q]

theorem enc_upd_le (L : Q → List ℕ) (q q' : Q) (l : List ℕ) (B : ℕ)
    (h : q' = q → (encNats l).length ≤ (encNats (L q)).length + B) :
    (encNats (Function.update L q' l q)).length ≤ (encNats (L q)).length + B := by
  by_cases e : q = q'
  · subst e
    simp only [Function.update_self]
    exact h rfl
  · rw [Function.update_of_ne e]
    omega

theorem lists_le_cost (q : Q) : ∀ (c : Cmd R Q), WF c → ∀ (s : St R Q),
    (encNats ((eval c s).lists q)).length ≤ (encNats (s.lists q)).length + cost c s
  | .emit _, _, _ | .put _, _, _ | .clr _, _, _ | .addC _ _, _, _ | .subC _ _, _, _
  | .add _ _, _, _ | .sub _ _, _, _ => by simp only [eval]; omega
  | .push q' r, _, s => by
      refine enc_upd_le _ _ _ _ _ (fun e => ?_)
      subst e
      rw [encNats_cons_length]
      simp only [cost]
      omega
  | .pop r q', _, s => by
      refine enc_upd_le _ _ _ _ _ (fun e => ?_)
      subst e
      have := encNats_tail_le (s.lists q')
      omega
  | .wipe q', _, s => by
      refine enc_upd_le _ _ _ _ _ (fun _ => ?_)
      simp [encNats_nil]
  | .copy q₁ q₂, _, s => by
      refine enc_upd_le _ _ _ _ _ (fun e => ?_)
      subst e
      rw [encNats_append, List.length_append]
      simp only [cost]
      omega
  | .app q₁ q₂, _, s => by
      simp only [eval, cost]
      by_cases e2 : q = q₂
      · subst e2
        simp only [Function.update_self]
        rw [encNats_append, List.length_append]
        omega
      · rw [Function.update_of_ne e2]
        by_cases e1 : q = q₁
        · subst e1
          simp [encNats_nil]
        · rw [Function.update_of_ne e1]
          omega
  | .outL q', _, s => by
      refine enc_upd_le _ _ _ _ _ (fun _ => ?_)
      simp [encNats_nil]
  | .seq c₁ c₂, hc, s => by
      have h1 := lists_le_cost q c₁ hc.1 s
      have h2 := lists_le_cost q c₂ hc.2 (eval c₁ s)
      simp only [eval, cost]
      omega
  | .rep r b, hc, s => by
      simp only [eval, cost]
      have key : ∀ n (s : St R Q), (encNats ((repSem (eval b) r n s).lists q)).length ≤
          (encNats (s.lists q)).length + repCost (eval b) (cost b) r n s := by
        intro n
        induction n with
        | zero => intro s; simp [repSem]
        | succ n ih =>
            intro s
            have h1 := ih (eval b { s with regs := Function.update s.regs r n })
            have h2 := lists_le_cost q b hc.1 { s with regs := Function.update s.regs r n }
            simp only [repSem, repCost]
            simp only at h2
            omega
      exact key _ s
  | .each r q' b, hc, s => by
      obtain ⟨hb, hnt⟩ := hc
      simp only [eval, cost]
      by_cases hq : q = q'
      · subst hq
        have key : ∀ (l : List ℕ) (s : St R Q), s.lists q = l →
            (eachSem (eval b) r q l s).lists q = [] := by
          intro l
          induction l with
          | nil => intro s h; simpa [eachSem] using h
          | cons n ns ih =>
              intro s _
              simp only [eachSem]
              exact ih _ (by rw [eval_lists q b hnt]; simp)
        rw [key _ s rfl]
        simp [encNats_nil]
      · have key : ∀ (l : List ℕ) (s : St R Q),
            (encNats ((eachSem (eval b) r q' l s).lists q)).length ≤
              (encNats (s.lists q)).length + eachCost (eval b) (cost b) r q' l s := by
          intro l
          induction l with
          | nil => intro s; simp [eachSem]
          | cons n ns ih =>
              intro s
              set t : St R Q := { s with
                regs := Function.update s.regs r n
                lists := Function.update s.lists q' ns } with ht
              have h1 := ih (eval b t)
              have h2 := lists_le_cost q b hb t
              have h3 : t.lists q = s.lists q := by simp [ht, hq]
              rw [h3] at h2
              simp only [eachSem, eachCost]
              rw [← ht]
              omega
        exact key _ s
  | .ifZ r c₁ c₂, hc, s => by
      have h1 := lists_le_cost q c₁ hc.1 s
      have h2 := lists_le_cost q c₂ hc.2 s
      simp only [eval, cost]
      split_ifs <;> omega
  | .ifNil q' c₁ c₂, hc, s => by
      have h1 := lists_le_cost q c₁ hc.1 s
      have h2 := lists_le_cost q c₂ hc.2 s
      simp only [eval, cost]
      split_ifs <;> omega
  | .eachBit c₀ c₁, hc, s => by
      simp only [eval, cost]
      have key : ∀ (l : List Bool) (s : St R Q),
          (encNats ((bitSem (eval c₀) (eval c₁) l s).lists q)).length ≤
            (encNats (s.lists q)).length +
              bitCost (eval c₀) (eval c₁) (cost c₀) (cost c₁) l s := by
        intro l
        induction l with
        | nil => intro s; simp [bitSem]
        | cons b bs ih =>
            intro s
            simp only [bitSem, bitCost]
            cases b
            · have h1 := ih (eval c₀ { s with inp := bs })
              have h2 := lists_le_cost q c₀ hc.1 { s with inp := bs }
              simp only [Bool.false_eq_true, ite_false] at h1 ⊢
              simp only at h2
              omega
            · have h1 := ih (eval c₁ { s with inp := bs })
              have h2 := lists_le_cost q c₁ hc.2.1 { s with inp := bs }
              simp only [ite_true] at h1 ⊢
              simp only at h2
              omega
      exact key _ s

end Grow

end Cmd

theorem pull_load (K K' : ℕ) (h2 : 2 < K') (x : Word) :
    Cmd.pull Fin.val Fin.val (Cmd.load 2 x : St ℕ ℕ) =
      (Cmd.load (⟨2, h2⟩ : Fin K') x : St (Fin K) (Fin K')) := by
  refine St.ext rfl (funext fun i => ?_) rfl rfl
  simp only [Cmd.pull, Cmd.load, Function.comp, Function.update_apply, Fin.ext_iff]

theorem PolyMap.of_nat {X Y : Type} {sx : X → List ℕ} {sy : Y → List ℕ} {f : X → Y}
    (c : Cmd ℕ ℕ) (hc : Cmd.WF c) (P : Polynomial ℕ)
    (hP : ∀ l, Cmd.cost c (Cmd.load 2 (encNats l)) ≤ P.eval (encNats l).length)
    (hf : ∀ x, Cmd.out (Cmd.eval c (Cmd.load 2 (encNats (sx x)))) = encNats (sy (f x))) :
    PolyMap sx sy f := by
  have e := Cmd.remap_toFin c
  have hw : Cmd.WF (Cmd.toFin c) := Cmd.WF_of_remap Fin.val Fin.val _ (by rw [e]; exact hc)
  have h2 : 2 < Cmd.lb c + 3 := by omega
  refine PolyMap.of_cmd (Cmd.toFin c) hw (q := ⟨2, h2⟩) (t := ⟨0, by omega⟩)
    (by simp [Fin.ext_iff]) (⟨0, by omega⟩ : Fin (Cmd.rb c + 1)) P (fun l => ?_) (fun x => ?_)
  · rw [← pull_load (Cmd.rb c + 1) _ h2, ← Cmd.cost_remap Fin.val Fin.val Fin.val_injective
      Fin.val_injective, e]
    exact hP l
  · rw [← pull_load (Cmd.rb c + 1) _ h2]
    have := Cmd.eval_remap Fin.val Fin.val Fin.val_injective Fin.val_injective (Cmd.toFin c)
      (Cmd.load 2 (encNats (sx x)))
    rw [e] at this
    rw [← this]
    exact hf x

def inL (l : List ℕ) : ℕ → List ℕ := fun q => if q = 0 then l else []

def genProg (g : Gen) : Cmd ℕ ℕ := .seq (g.comp 0 []) (Cmd.emitL 1 0)

theorem load_regInv (l : List ℕ) : RegInv 0 [] [] (Cmd.load 2 (encNats l) : St ℕ ℕ) :=
  ⟨.nil, fun _ _ => rfl, by simp [Cmd.load]⟩

theorem listEnv_load (l : List ℕ) : listEnv (Cmd.load 2 (encNats l)) = inL l := by
  funext q
  simp only [listEnv, Cmd.load, inL, Function.update_apply, parse_encNats]
  split_ifs <;> first | rfl | omega

theorem genProg_out (g : Gen) (l : List ℕ) :
    Cmd.out (Cmd.eval (genProg g) (Cmd.load 2 (encNats l))) = encNats (g.sem (inL l) []) := by
  rw [genProg, Cmd.eval_seq, Gen.comp_eval g 0 [] [] _ (load_regInv l), Cmd.eval_emitL (by omega),
    listEnv_load]
  simp [Cmd.out, Cmd.load]

theorem genProg_cost (g : Gen) (l : List ℕ) (X : ℕ) (hb : g.Bd (inL l) X []) :
    Cmd.cost (genProg g) (Cmd.load 2 (encNats l)) ≤ 7 * (g.A * (X + 1) ^ g.D) + 4 := by
  have hc := Gen.comp_cost g 0 [] [] _ X (load_regInv l) (by rw [listEnv_load]; exact hb)
  have hg := Cmd.lists_le_cost 1 (g.comp 0 []) (Gen.comp_wf g 0 [] (by simp))
    (Cmd.load 2 (encNats l))
  have h0 : (Cmd.eval (g.comp 0 []) (Cmd.load 2 (encNats l))).lists 0 = [] := by
    rw [Gen.comp_eval g 0 [] [] _ (load_regInv l)]
    simp [Cmd.load]
  have h1 : (Cmd.load 2 (encNats l) : St ℕ ℕ).lists 1 = [] := by simp [Cmd.load]
  rw [h1, encNats_nil, List.length_nil] at hg
  rw [genProg, Cmd.cost_seq, Cmd.cost_emitL (by omega), h0, encNats_nil, List.length_nil]
  omega

theorem PolyMap.of_gen {X Y : Type} {sx : X → List ℕ} {sy : Y → List ℕ} {f : X → Y}
    (g : Gen) (Q : Polynomial ℕ) (hb : ∀ l, g.Bd (inL l) (Q.eval (encNats l).length) [])
    (hf : ∀ x, g.sem (inL (sx x)) [] = sy (f x)) : PolyMap sx sy f := by
  refine PolyMap.of_nat (genProg g) ⟨Gen.comp_wf g 0 [] (by simp), Cmd.WF_emitL (by omega)⟩
    (Polynomial.C 7 * (Polynomial.C g.A * (Q + 1) ^ g.D) + Polynomial.C 4) (fun l => ?_)
    (fun x => by rw [genProg_out, hf])
  have := genProg_cost g l _ (hb l)
  simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow] using this

end B0015.Poly
