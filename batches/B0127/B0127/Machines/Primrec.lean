module

public import B0127.Machines.Macros
public import Mathlib.Computability.Primrec.List

@[expose] public section

namespace B0127.Machines

def Computes {n : ℕ} (p : Prog) (f : List.Vector ℕ n → ℕ) (ins : Fin n → ℕ) (o b : ℕ) : Prop :=
  ∀ v : ℕ → ℕ, v o = 0 → (∀ t, b ≤ t → v t = 0) →
    Eval p v (Function.update v o (f (List.Vector.ofFn fun i => v (ins i))))

def Fresh {n : ℕ} (ins : Fin n → ℕ) (o b : ℕ) : Prop :=
  (∀ i, ins i < b) ∧ o < b ∧ ∀ i, ins i ≠ o

theorem eval_seqAll_nil {z : ℕ} {v : ℕ → ℕ} (h : v z = 0) : Eval (Prog.seqAll z []) v v :=
  eval_clear_of_eq_zero h

theorem eval_seqAll_cons {z : ℕ} {p : Prog} {L : List Prog} {u v w : ℕ → ℕ} (h₁ : Eval p u v)
    (h₂ : Eval (Prog.seqAll z L) v w) : Eval (Prog.seqAll z (p :: L)) u w :=
  Eval.seq h₁ h₂

theorem eval_seqAll_append {z : ℕ} {L M : List Prog} {u w : ℕ → ℕ}
    (h : ∃ v, (∀ R x, Eval (Prog.seqAll z R) v x → Eval (Prog.seqAll z (L ++ R)) u x) ∧
      Eval (Prog.seqAll z M) v w) : Eval (Prog.seqAll z (L ++ M)) u w := by
  obtain ⟨v, h₁, h₂⟩ := h
  exact h₁ M w h₂

section Registers

variable {n : ℕ} (b : ℕ)

def setRegs (G : Fin n → ℕ) (L : List (Fin n)) (u : ℕ → ℕ) : ℕ → ℕ :=
  L.foldl (fun (u : ℕ → ℕ) (i : Fin n) => Function.update u (b + (i : ℕ)) (G i)) u

theorem setRegs_of_notMem (G : Fin n → ℕ) : ∀ (L : List (Fin n)) (u : ℕ → ℕ) (t : ℕ),
    (∀ i ∈ L, t ≠ b + i) → setRegs b G L u t = u t
  | [], _, _, _ => rfl
  | i :: L, u, t, h => by
    rw [setRegs, List.foldl_cons, ← setRegs, setRegs_of_notMem G L _ t fun j hj =>
      h j (List.mem_cons_of_mem i hj), Function.update_of_ne (h i List.mem_cons_self)]

theorem setRegs_of_mem (G : Fin n → ℕ) : ∀ (L : List (Fin n)), L.Nodup → ∀ (u : ℕ → ℕ) (i : Fin n),
    i ∈ L → setRegs b G L u (b + i) = G i
  | [], _, _, _, hi => absurd hi List.not_mem_nil
  | j :: L, hL, u, i, hi => by
    rw [setRegs, List.foldl_cons, ← setRegs]
    rcases List.mem_cons.mp hi with rfl | hi
    · rw [setRegs_of_notMem b G L _ _ fun k hk e => (List.nodup_cons.mp hL).1
        (by rw [Fin.ext (by omega : (i : ℕ) = k)]; exact hk), Function.update_self]
    · exact setRegs_of_mem G L (List.nodup_cons.mp hL).2 _ i hi


end Registers

theorem computes_zero (ins : Fin 0 → ℕ) (o b : ℕ) :
    Computes (Prog.clear o) (fun _ => 0) ins o b :=
  fun v _ _ => eval_clear o _ v rfl

theorem computes_succ {ins : Fin 1 → ℕ} {o b : ℕ} (hF : Fresh ins o b) :
    Computes (Prog.seqAll b [Prog.copy (ins 0) o b, .inc o])
      (fun v => Nat.succ v.head) ins o b := by
  intro v hv hb
  have hbo : b ≠ o := Nat.ne_of_gt hF.2.1
  show Eval _ v (Function.update v o (Nat.succ (List.Vector.ofFn fun i => v (ins i)).head))
  have e : Function.update (Function.update v o (v o + v (ins 0))) o
      (Function.update v o (v o + v (ins 0)) o + 1) =
      Function.update v o (Nat.succ (List.Vector.ofFn fun i => v (ins i)).head) := by
    rw [Function.update_self, Function.update_idem, hv, Nat.zero_add, List.Vector.head_ofFn]
  rw [← e]
  refine eval_seqAll_cons (eval_copy (hF.2.2 0) (Nat.ne_of_lt (hF.1 0)) (Nat.ne_of_lt hF.2.1)
    (hb b le_rfl)) (eval_seqAll_cons (Eval.inc o _) (eval_seqAll_nil ?_))
  rw [Function.update_of_ne hbo, Function.update_of_ne hbo]
  exact hb b le_rfl

theorem computes_get {n : ℕ} {ins : Fin n → ℕ} {o b : ℕ} (hF : Fresh ins o b) (i : Fin n) :
    Computes (Prog.seqAll b [Prog.copy (ins i) o b]) (fun v => v.get i) ins o b := by
  intro v hv hb
  have hbo : b ≠ o := Nat.ne_of_gt hF.2.1
  show Eval _ v (Function.update v o ((List.Vector.ofFn fun i => v (ins i)).get i))
  rw [List.Vector.get_ofFn, show v (ins i) = v o + v (ins i) by rw [hv, Nat.zero_add]]
  refine eval_seqAll_cons (eval_copy (hF.2.2 i) (Nat.ne_of_lt (hF.1 i)) (Nat.ne_of_lt hF.2.1)
    (hb b le_rfl)) (eval_seqAll_nil ?_)
  rw [Function.update_of_ne hbo]
  exact hb b le_rfl

theorem eval_seqAll_setRegs {n : ℕ} {z b : ℕ} {G : Fin n → ℕ} {pg : Fin n → Prog}
    {good : (ℕ → ℕ) → Fin n → Prop}
    (hpg : ∀ u i, good u i → Eval (pg i) u (Function.update u (b + i) (G i)))
    (hgood : ∀ u i j, i ≠ j → good u j → good (Function.update u (b + i) (G i)) j) :
    ∀ (L : List (Fin n)), L.Nodup → ∀ u, (∀ i ∈ L, good u i) → ∀ R w,
      Eval (Prog.seqAll z R) (setRegs b G L u) w → Eval (Prog.seqAll z (L.map pg ++ R)) u w
  | [], _, _, _, _, _, h => h
  | i :: L, hL, u, hu, R, w, h =>
    eval_seqAll_cons (hpg u i (hu i List.mem_cons_self))
      (eval_seqAll_setRegs hpg hgood L (List.nodup_cons.mp hL).2 _
        (fun j hj => hgood u i j (fun e => (List.nodup_cons.mp hL).1 (e ▸ hj))
          (hu j (List.mem_cons_of_mem i hj))) R w h)

theorem computes_comp {m n : ℕ} {f : List.Vector ℕ n → ℕ} {g : Fin n → List.Vector ℕ m → ℕ}
    {ins : Fin m → ℕ} {o b : ℕ} (hF : Fresh ins o b) {pg : Fin n → Prog} {pf : Prog}
    (hpg : ∀ i, Computes (pg i) (g i) ins (b + i) (b + n))
    (hpf : Computes pf f (fun i => b + i) o (b + n)) :
    Computes (Prog.seqAll (b + n) ((List.finRange n).map pg ++
      (pf :: (List.finRange n).map fun i => Prog.clear (b + i))))
      (fun a => f (List.Vector.ofFn fun i => g i a)) ins o b := by
  intro v hv hb
  set G : Fin n → ℕ := fun i => g i (List.Vector.ofFn fun j => v (ins j))
  set y := f (List.Vector.ofFn G)
  show Eval _ v (Function.update v o y)
  set u₁ := setRegs b G (List.finRange n) v
  have hu₁ : ∀ i : Fin n, u₁ (b + i) = G i := fun i =>
    setRegs_of_mem b G _ (List.nodup_finRange n) v i (List.mem_finRange i)
  have hu₁' : ∀ t, (t < b ∨ b + n ≤ t) → u₁ t = v t := fun t ht =>
    setRegs_of_notMem b G _ v t fun i _ => by omega
  have hins : ∀ j, ins j < b := hF.1
  have step₁ : ∀ R w, Eval (Prog.seqAll (b + n) R) u₁ w →
      Eval (Prog.seqAll (b + n) ((List.finRange n).map pg ++ R)) v w := by
    refine eval_seqAll_setRegs (good := fun u i => u (b + i) = 0 ∧ (∀ t, b + n ≤ t → u t = 0) ∧
      ∀ j, u (ins j) = v (ins j)) (fun u i hu => ?_) (fun u i j hij hu => ?_) _
      (List.nodup_finRange n) v (fun i _ => ⟨hb _ (by omega), fun t ht => hb t (by omega),
        fun j => rfl⟩)
    · have k := hpg i u hu.1 hu.2.1
      have e : (List.Vector.ofFn fun j => u (ins j)) = List.Vector.ofFn fun j => v (ins j) :=
        congrArg List.Vector.ofFn (funext hu.2.2)
      rwa [e] at k
    · have hne : b + j ≠ b + i := fun e => hij (Fin.ext (by omega)).symm
      refine ⟨by rw [Function.update_of_ne hne]; exact hu.1, fun t ht => ?_, fun k => ?_⟩
      · rw [Function.update_of_ne (by omega)]
        exact hu.2.1 t ht
      · rw [Function.update_of_ne (by have := hins k; omega)]
        exact hu.2.2 k
  have hy : f (List.Vector.ofFn fun i => u₁ (b + i)) = y :=
    congrArg f (congrArg List.Vector.ofFn (funext hu₁))
  have step₂ : Eval pf u₁ (Function.update u₁ o y) := by
    rw [← hy]
    exact hpf u₁ (by rw [hu₁' o (Or.inl hF.2.1)]; exact hv) fun t ht => by
      rw [hu₁' t (Or.inr ht)]; exact hb t (by omega)
  have step₃ : ∀ (L : List (Fin n)) (u : ℕ → ℕ) R w,
      Eval (Prog.seqAll (b + n) R) (setRegs b (fun _ => 0) L u) w →
      Eval (Prog.seqAll (b + n) (L.map (fun i => Prog.clear (b + i)) ++ R)) u w := by
    intro L
    induction L with
    | nil => exact fun u R w h => h
    | cons i L ih => exact fun u R w h => eval_seqAll_cons (eval_clear _ _ u rfl) (ih _ R w h)
  have hfin : setRegs b (fun _ => 0) (List.finRange n) (Function.update u₁ o y) =
      Function.update v o y := by
    funext t
    by_cases ht : b ≤ t ∧ t < b + n
    · have e : t = b + (⟨t - b, by omega⟩ : Fin n) := by show t = b + (t - b); omega
      rw [e, setRegs_of_mem b _ _ (List.nodup_finRange n) _ _ (List.mem_finRange _),
        Function.update_of_ne (by have := hF.2.1; omega), hb _ (by omega)]
    · rw [setRegs_of_notMem b _ _ _ t fun i _ => by omega]
      by_cases hto : t = o
      · rw [hto, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hto, Function.update_of_ne hto, hu₁' t (by omega)]
  refine step₁ _ _ (eval_seqAll_cons step₂ (by
    rw [show (List.finRange n).map (fun i => Prog.clear (b + i)) =
      (List.finRange n).map (fun i => Prog.clear (b + i)) ++ [] from (List.append_nil _).symm]
    exact step₃ _ _ _ _ (by rw [hfin]; exact eval_seqAll_nil (by
      rw [Function.update_of_ne (by have := hF.2.1; omega)]; exact hb _ (by omega)))))

end B0127.Machines
