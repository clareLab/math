module

public import B0015.Registers.Parse

@[expose] public section

namespace B0015.Poly

open B0015.Statements B0015 Cmd

inductive Op : Type
  | add
  | sub
  | mul
  | pair

def Op.ap : Op → ℕ → ℕ → ℕ
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .pair, a, b => Nat.pair a b

inductive Ex : Type
  | num (c : ℕ)
  | bv (i : ℕ)
  | bin (o : Op) (a b : Ex)
  | ifz (c a b : Ex)
  | get (q : ℕ) (a : Ex)
  | idx (q : ℕ) (a : Ex)
  | len (q : ℕ)
  | fold (n z f : Ex)

inductive Gen : Type
  | nil
  | push (a : Ex)
  | app (g h : Gen)
  | loop (n : Ex) (g : Gen)
  | ifz (c : Ex) (g h : Gen)
  | lett (a : Ex) (g : Gen)

def dfold (f : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | n + 1, a => dfold f n (f n a)

def Ex.sem (L : ℕ → List ℕ) : Ex → List ℕ → ℕ
  | .num c, _ => c
  | .bv i, β => β.getD i 0
  | .bin o a b, β => o.ap (a.sem L β) (b.sem L β)
  | .ifz c a b, β => if c.sem L β = 0 then a.sem L β else b.sem L β
  | .get q a, β => (L q).getD (a.sem L β) 0
  | .idx q a, β => (L q).idxOf (a.sem L β)
  | .len q, _ => (L q).length
  | .fold n z f, β => dfold (fun i a => f.sem L (i :: a :: β)) (n.sem L β) (z.sem L β)

def Gen.sem (L : ℕ → List ℕ) : Gen → List ℕ → List ℕ
  | .nil, _ => []
  | .push a, β => [a.sem L β]
  | .app g h, β => g.sem L β ++ h.sem L β
  | .loop n g, β => (List.range (n.sem L β)).flatMap fun i => g.sem L (i :: β)
  | .ifz c g h, β => if c.sem L β = 0 then g.sem L β else h.sem L β
  | .lett a g, β => g.sem L (a.sem L β :: β)

def opC : Op → ℕ → Cmd ℕ ℕ
  | .add, k => .seq (.add k (k + 1)) (.clr (k + 1))
  | .sub, k => .seq (.sub k (k + 1)) (.clr (k + 1))
  | .mul, k => .seq (times (k + 2) k (k + 1) (k + 3))
      (.seq (mov k (k + 2)) (.seq (.clr (k + 1)) (.clr (k + 2))))
  | .pair, k => .seq (cmpLe (k + 2) (k + 1) k (k + 3) 1 0)
      (.seq (.ifZ (k + 2) (.seq (times (k + 3) (k + 1) (k + 1) (k + 4)) (.add (k + 3) k))
        (.seq (.clr (k + 2)) (.seq (times (k + 3) k k (k + 4))
          (.seq (.add (k + 3) k) (.add (k + 3) (k + 1))))))
      (.seq (mov k (k + 3)) (.seq (.clr (k + 1)) (.clr (k + 3)))))

def lenC (q k : ℕ) : Cmd ℕ ℕ :=
  .seq (setL (q + 2) 0) (.seq (.each (k + 1) 0 (.addC k 1)) (.clr (k + 1)))

def findStep (k : ℕ) : Cmd ℕ ℕ :=
  .ifZ (k + 3)
    (.seq (cmpEq (k + 4) (k + 2) (k + 1) (k + 5) 1 0)
      (.seq (.ifZ (k + 4) (.addC k 1) (.addC (k + 3) 1)) (.clr (k + 4))))
    (.emit [])

def searchC (q k : ℕ) : Cmd ℕ ℕ :=
  .seq (setL (q + 2) 0) (.seq (.each (k + 2) 0 (findStep k))
    (.seq (.clr (k + 1)) (.seq (.clr (k + 2)) (.clr (k + 3)))))

def bvC (k : ℕ) : Option ℕ → Cmd ℕ ℕ
  | some r => .add k r
  | none => .emit []

def Ex.comp : Ex → ℕ → List ℕ → Cmd ℕ ℕ
  | .num c, k, _ => .addC k c
  | .bv i, k, bs => bvC k bs[i]?
  | .bin o a b, k, bs => .seq (a.comp k bs) (.seq (b.comp (k + 1) bs) (opC o k))
  | .ifz c a b, k, bs => .seq (c.comp k bs) (.ifZ k (a.comp k bs) (.seq (.clr k) (b.comp k bs)))
  | .get q a, k, bs => .seq (a.comp (k + 1) bs)
      (.seq (getL k (q + 2) (k + 1) (k + 2) 0) (.clr (k + 1)))
  | .idx q a, k, bs => .seq (a.comp (k + 1) bs) (searchC q k)
  | .len q, k, _ => lenC q k
  | .fold n z f, k, bs => .seq (z.comp k bs) (.seq (n.comp (k + 1) bs) (.seq (mov (k + 2) (k + 1))
      (.rep (k + 1) (.seq (.subC (k + 2) 1) (.seq (f.comp (k + 3) ((k + 2) :: k :: bs))
        (.seq (mov k (k + 3)) (.clr (k + 3))))))))

def Gen.comp : Gen → ℕ → List ℕ → Cmd ℕ ℕ
  | .nil, _, _ => .emit []
  | .push a, k, bs => .seq (a.comp k bs) (.seq (.push 1 k) (.clr k))
  | .app g h, k, bs => .seq (h.comp k bs) (g.comp k bs)
  | .loop n g, k, bs => .seq (n.comp k bs) (.seq (mov (k + 1) k)
      (.rep k (.seq (.subC (k + 1) 1) (g.comp (k + 2) ((k + 1) :: bs)))))
  | .ifz c g h, k, bs => .seq (c.comp k bs) (.ifZ k (g.comp k bs) (.seq (.clr k) (h.comp k bs)))
  | .lett a g, k, bs => .seq (a.comp k bs) (.seq (g.comp (k + 1) (k :: bs)) (.clr k))

def listEnv (s : St ℕ ℕ) : ℕ → List ℕ := fun q => s.lists (q + 2)

theorem listEnv_regs (s : St ℕ ℕ) (r : ℕ → ℕ) : listEnv { s with regs := r } = listEnv s := rfl

def RegInv (k : ℕ) (bs β : List ℕ) (s : St ℕ ℕ) : Prop :=
  List.Forall₂ (fun r v => r < k ∧ s.regs r = v) bs β ∧ (∀ j, k ≤ j → s.regs j = 0) ∧
    s.lists 0 = []

theorem fa_get {P : ℕ → ℕ → Prop} : ∀ {bs β : List ℕ}, List.Forall₂ P bs β → ∀ i : ℕ,
    (bs[i]? = none ∧ β[i]? = none) ∨ ∃ r v, bs[i]? = some r ∧ β[i]? = some v ∧ P r v
  | [], [], .nil, _ => Or.inl ⟨by simp, by simp⟩
  | r :: _, v :: _, .cons h _, 0 => Or.inr ⟨r, v, rfl, rfl, h⟩
  | _ :: _, _ :: _, .cons _ t, i + 1 => by simpa using fa_get t i

theorem RegInv.ext {k k' : ℕ} {bs β : List ℕ} {s s' : St ℕ ℕ} (h : RegInv k bs β s) (hk : k ≤ k')
    (hr : ∀ r, r < k → s'.regs r = s.regs r) (hz : ∀ j, k' ≤ j → s'.regs j = 0)
    (hl : s'.lists 0 = []) (ns nv : List ℕ)
    (hn : List.Forall₂ (fun r v => r < k' ∧ s'.regs r = v) ns nv) :
    RegInv k' (ns ++ bs) (nv ++ β) s' := by
  refine ⟨List.rel_append hn (List.Forall₂.imp (fun r v hrv => ⟨by omega, ?_⟩) h.1), hz, hl⟩
  rw [hr r hrv.1]
  exact hrv.2

theorem RegInv.up {k k' : ℕ} {bs β : List ℕ} {s s' : St ℕ ℕ} (h : RegInv k bs β s) (hk : k ≤ k')
    (hr : ∀ r, r < k → s'.regs r = s.regs r) (hz : ∀ j, k' ≤ j → s'.regs j = 0)
    (hl : s'.lists 0 = []) : RegInv k' bs β s' :=
  h.ext hk hr hz hl [] [] List.Forall₂.nil

local macro "state_eq" : tactic =>
  `(tactic| (refine St.eq_of (fun x => ?_) (fun x => ?_) rfl rfl <;>
    simp [Function.update_apply] <;> (try split_ifs) <;> (try subst_vars) <;>
    first | rfl | omega | (simp_all; done) | (simp_all; omega)))

theorem opC_eval (o : Op) (k : ℕ) (s : St ℕ ℕ) (h2 : s.regs (k + 2) = 0)
    (h3 : s.regs (k + 3) = 0) (h4 : s.regs (k + 4) = 0) :
    eval (opC o k) s =
      { s with
        regs := Function.update (Function.update s.regs (k + 1) 0) k
          (o.ap (s.regs k) (s.regs (k + 1))) } := by
  cases o with
  | add =>
      simp only [opC, eval]
      state_eq
  | sub =>
      simp only [opC, eval]
      state_eq
  | mul =>
      have t1 := fun x : St ℕ ℕ =>
        eval_times (r := k + 2) (a := k) (b := k + 1) (c := k + 3) (by omega) (by omega)
          (by omega) (by omega) x
      have hm := fun x : St ℕ ℕ => eval_mov (r := k) (a := k + 2) (by omega) x
      simp only [opC, eval_seq, t1, hm, eval, Op.ap]
      state_eq
  | pair =>
      have hc := fun x : St ℕ ℕ =>
        eval_cmpLe (r := k + 2) (a := k + 1) (b := k) (t := k + 3) (by omega) (by omega)
          (by omega) 1 0 x
      have t1 := fun x : St ℕ ℕ =>
        eval_times (r := k + 3) (a := k + 1) (b := k + 1) (c := k + 4) (by omega) (by omega)
          (by omega) (by omega) x
      have t2 := fun x : St ℕ ℕ =>
        eval_times (r := k + 3) (a := k) (b := k) (c := k + 4) (by omega) (by omega)
          (by omega) (by omega) x
      have hm := fun x : St ℕ ℕ => eval_mov (r := k) (a := k + 3) (by omega) x
      simp only [opC, eval_seq]
      rw [hc, eval_ifZ]
      by_cases hyx : s.regs (k + 1) ≤ s.regs k
      · have hp : Nat.pair (s.regs k) (s.regs (k + 1)) =
            s.regs k * s.regs k + s.regs k + s.regs (k + 1) := by
          simp [Nat.pair, Nat.not_lt.2 hyx]
        rw [ite_eq_right (by simp [hyx])]
        simp only [eval_seq]
        rw [t2, hm]
        simp only [eval, Op.ap, hp]
        state_eq
      · have hp : Nat.pair (s.regs k) (s.regs (k + 1)) =
            s.regs (k + 1) * s.regs (k + 1) + s.regs k := by
          simp [Nat.pair, Nat.lt_of_not_le hyx]
        rw [ite_eq_left (by simp [hyx])]
        simp only [eval_seq]
        rw [t1, hm]
        simp only [eval, Op.ap, hp]
        state_eq

theorem len_loop (k : ℕ) : ∀ (l : List ℕ) (x : St ℕ ℕ), x.lists 0 = l →
    ∃ w, eachSem (eval (.addC k 1 : Cmd ℕ ℕ)) (k + 1) 0 l x =
      { x with
        regs := Function.update (Function.update x.regs k (x.regs k + l.length)) (k + 1) w
        lists := Function.update x.lists 0 [] }
  | [], x, h => ⟨x.regs (k + 1), by
      simp only [eachSem, List.length_nil, add_zero]
      refine St.eq_of (fun y => ?_) (fun y => ?_) rfl rfl <;>
        simp only [Function.update_apply] <;> split_ifs <;> subst_vars <;> simp_all⟩
  | a :: l, x, h => by
      set y : St ℕ ℕ := eval (.addC k 1) { x with
          regs := Function.update x.regs (k + 1) a
          lists := Function.update x.lists 0 l } with hy
      obtain ⟨w, hw⟩ := len_loop k l y (by simp [hy, eval])
      refine ⟨w, ?_⟩
      simp only [eachSem]
      rw [← hy, hw]
      clear hw
      simp only [hy, eval, List.length_cons]
      state_eq

theorem find_found (k : ℕ) : ∀ (l : List ℕ) (x : St ℕ ℕ), x.regs (k + 3) = 1 →
    x.lists 0 = l → ∃ w, eachSem (eval (findStep k)) (k + 2) 0 l x =
      { x with
        regs := Function.update x.regs (k + 2) w
        lists := Function.update x.lists 0 [] }
  | [], x, _, h => ⟨x.regs (k + 2), by
      simp only [eachSem]
      refine St.eq_of (fun y => ?_) (fun y => ?_) rfl rfl <;>
        simp only [Function.update_apply] <;> split_ifs <;> subst_vars <;> simp_all⟩
  | a :: l, x, h3, h => by
      set y : St ℕ ℕ := { x with
          regs := Function.update x.regs (k + 2) a
          lists := Function.update x.lists 0 l } with hy
      have e : eval (findStep k) y = y := by
        rw [findStep, eval_ifZ, ite_eq_right (by simp [hy, h3])]
        simp [eval]
      obtain ⟨w, hw⟩ := find_found k l y (by simp [hy, h3]) (by simp [hy])
      refine ⟨w, ?_⟩
      simp only [eachSem]
      rw [← hy, e, hw]
      clear hw
      simp only [hy]
      state_eq

theorem find_loop (k : ℕ) : ∀ (l : List ℕ) (x : St ℕ ℕ), x.regs (k + 3) = 0 →
    x.regs (k + 4) = 0 → x.regs (k + 5) = 0 → x.lists 0 = l →
    ∃ w, eachSem (eval (findStep k)) (k + 2) 0 l x =
      { x with
        regs := Function.update (Function.update (Function.update x.regs k
          (x.regs k + l.idxOf (x.regs (k + 1)))) (k + 3)
            (if x.regs (k + 1) ∈ l then 1 else 0)) (k + 2) w
        lists := Function.update x.lists 0 [] }
  | [], x, h3, _, _, h => ⟨x.regs (k + 2), by
      simp only [eachSem, List.idxOf_nil, add_zero, List.not_mem_nil, ite_false]
      refine St.eq_of (fun y => ?_) (fun y => ?_) rfl rfl <;>
        simp only [Function.update_apply] <;> split_ifs <;> subst_vars <;> simp_all⟩
  | a :: l, x, h3, h4, h5, h => by
      set y : St ℕ ℕ := { x with
          regs := Function.update x.regs (k + 2) a
          lists := Function.update x.lists 0 l } with hy
      have ey : eval (cmpEq (k + 4) (k + 2) (k + 1) (k + 5) 1 0 : Cmd ℕ ℕ) y =
          { y with regs := Function.update (Function.update y.regs (k + 4)
            (if a = x.regs (k + 1) then 1 else 0)) (k + 5) 0 } := by
        rw [eval_cmpEq (by omega) (by omega) (by omega)]
        simp [hy]
      by_cases hax : a = x.regs (k + 1)
      · have e : eval (findStep k) y =
            { y with regs := Function.update y.regs (k + 3) 1 } := by
          rw [findStep, eval_ifZ, ite_eq_left (by simp [hy, h3]), eval_seq, ey, eval_seq, eval_ifZ,
            ite_eq_right (by simp [hax])]
          simp only [eval]
          state_eq
        obtain ⟨w, hw⟩ := find_found k l { y with regs := Function.update y.regs (k + 3) 1 }
          (by simp) (by simp [hy])
        refine ⟨w, ?_⟩
        simp only [eachSem]
        rw [← hy, e, hw]
        clear hw
        have hi : (a :: l).idxOf (x.regs (k + 1)) = 0 := by simp [hax]
        have hm : x.regs (k + 1) ∈ a :: l := by simp [hax]
        rw [hi, ite_eq_left hm]
        state_eq
      · have e : eval (findStep k) y =
            { y with regs := Function.update y.regs k (y.regs k + 1) } := by
          rw [findStep, eval_ifZ, ite_eq_left (by simp [hy, h3]), eval_seq, ey, eval_seq, eval_ifZ,
            ite_eq_left (by simp [hax])]
          simp only [eval]
          state_eq
        obtain ⟨w, hw⟩ := find_loop k l { y with regs := Function.update y.regs k (y.regs k + 1) }
          (by simp [hy, h3]) (by simp [hy, h4]) (by simp [hy, h5]) (by simp [hy])
        refine ⟨w, ?_⟩
        simp only [eachSem]
        rw [← hy, e, hw]
        clear hw
        have hi : (a :: l).idxOf (x.regs (k + 1)) = l.idxOf (x.regs (k + 1)) + 1 := by
          simp [hax]
        have hm : (x.regs (k + 1) ∈ a :: l) ↔ x.regs (k + 1) ∈ l := by
          simp [Ne.symm hax]
        simp only [hy, hi, hm]
        state_eq

theorem RegInv.zero {k : ℕ} {bs β : List ℕ} {s : St ℕ ℕ} (h : RegInv k bs β s) (j : ℕ) (hj : k ≤
    j) :
    s.regs j = 0 := h.2.1 j hj

theorem RegInv.set {k : ℕ} {bs β : List ℕ} {s : St ℕ ℕ} (h : RegInv k bs β s) (j v : ℕ) (hj : k ≤
    j) :
    RegInv (j + 1) bs β { s with regs := Function.update s.regs j v } := by
  refine h.up (by omega) (fun r hr => ?_) (fun i hi => ?_) h.2.2
  · simp only [Function.update_apply]
    rw [ite_eq_right (by omega)]
  · simp only [Function.update_apply]
    rw [ite_eq_right (by omega)]
    exact h.2.1 i (by omega)

def setRegs3 (s : St ℕ ℕ) (k a b c : ℕ) : St ℕ ℕ :=
  { s with
    regs := Function.update (Function.update (Function.update s.regs k a) (k + 1) b) (k + 2) c }

theorem Ex.comp_eval : ∀ (e : Ex) (k : ℕ) (bs β : List ℕ) (s : St ℕ ℕ), RegInv k bs β s →
    eval (e.comp k bs) s = { s with regs := Function.update s.regs k (e.sem (listEnv s) β) }
  | .num c, k, bs, β, s, h => by
      have hk := h.zero k le_rfl
      simp only [Ex.comp, Ex.sem, eval]
      state_eq
  | .bv i, k, bs, β, s, h => by
      have hk := h.zero k le_rfl
      simp only [Ex.comp, Ex.sem, List.getD_eq_getElem?_getD]
      rcases fa_get h.1 i with ⟨h1, h2⟩ | ⟨r, v, h1, h2, h3, hv⟩
      · rw [h1, h2]
        simp only [bvC, eval, Option.getD_none, List.reverse_nil, List.nil_append]
        state_eq
      · rw [h1, h2]
        simp only [bvC, eval, Option.getD_some]
        have hrk : r ≠ k := by omega
        state_eq
  | .bin o a b, k, bs, β, s, h => by
      have ha := Ex.comp_eval a k bs β s h
      have h1 := h.set k (a.sem (listEnv s) β) le_rfl
      have hb := Ex.comp_eval b (k + 1) bs β _ h1
      simp only [Ex.comp, eval_seq, ha, hb]
      have hk := h.zero k le_rfl
      have hk1 := h.zero (k + 1) (by omega)
      rw [opC_eval]
      · simp only [Ex.sem]
        state_eq
      all_goals
        have z2 := h.zero (k + 2) (by omega)
        have z3 := h.zero (k + 3) (by omega)
        have z4 := h.zero (k + 4) (by omega)
        simp [z2, z3, z4]
  | .ifz c a b, k, bs, β, s, h => by
      have hc := Ex.comp_eval c k bs β s h
      have hk := h.zero k le_rfl
      simp only [Ex.comp, eval_seq, hc, eval_ifZ, Function.update_self, Ex.sem]
      by_cases h0 : c.sem (listEnv s) β = 0
      · have e : ({ s with regs := Function.update s.regs k (c.sem (listEnv s) β) } : St ℕ ℕ) = s :=
          by
          state_eq
        rw [ite_eq_left h0, ite_eq_left h0, e, Ex.comp_eval a k bs β s h]
      · have e : eval (.clr k) ({ s with regs := Function.update s.regs k (c.sem (listEnv s) β) } :
            St ℕ ℕ) = s := by
          simp only [eval]
          state_eq
        rw [ite_eq_right h0, ite_eq_right h0, e, Ex.comp_eval b k bs β s h]
  | .get q a, k, bs, β, s, h => by
      have ha := Ex.comp_eval a (k + 1) bs β s (h.up (by omega) (fun _ _ => rfl)
        (fun j hj => h.zero j (by omega)) h.2.2)
      have hl := h.2.2
      have hk := h.zero k le_rfl
      have hk1 := h.zero (k + 1) (by omega)
      have hk2 := h.zero (k + 2) (by omega)
      simp only [Ex.comp, eval_seq, ha]
      rw [eval_getL (by omega) (by omega) (by omega)]
      simp only [eval, Ex.sem, listEnv]
      state_eq
  | .idx q a, k, bs, β, s, h => by
      have ha := Ex.comp_eval a (k + 1) bs β s (h.up (by omega) (fun _ _ => rfl)
        (fun j hj => h.zero j (by omega)) h.2.2)
      have hl := h.2.2
      have hk := h.zero k le_rfl
      have hk1 := h.zero (k + 1) (by omega)
      have hk2 := h.zero (k + 2) (by omega)
      have hk3 := h.zero (k + 3) (by omega)
      simp only [Ex.comp, searchC, eval_seq, ha]
      rw [eval_setL (by omega), eval_each]
      obtain ⟨w, hw⟩ := find_loop k _ { s with
          regs := Function.update s.regs (k + 1) (a.sem (listEnv s) β)
          lists := Function.update s.lists 0 (s.lists (q + 2)) }
        (by simp; omega) (by simp; exact h.zero _ (by omega))
        (by simp; exact h.zero _ (by omega)) rfl
      rw [hw]
      simp only [eval, Ex.sem, listEnv]
      state_eq
  | .len q, k, bs, β, s, h => by
      have hl := h.2.2
      have hk := h.zero k le_rfl
      have hk1 := h.zero (k + 1) (by omega)
      simp only [Ex.comp, lenC, eval_seq]
      rw [eval_setL (by omega), eval_each]
      obtain ⟨w, hw⟩ := len_loop k _ { s with lists := Function.update s.lists 0 (s.lists (q + 2)) }
        rfl
      rw [hw]
      simp only [eval, Ex.sem, listEnv]
      state_eq
  | .fold n z f, k, bs, β, s, h => by
      have hz := Ex.comp_eval z k bs β s h
      have h1 := h.set k (z.sem (listEnv s) β) le_rfl
      have hn := Ex.comp_eval n (k + 1) bs β _ h1
      have hk := h.zero k le_rfl
      have hk1 := h.zero (k + 1) (by omega)
      have hk2 := h.zero (k + 2) (by omega)
      have hk3 := h.zero (k + 3) (by omega)
      have key : ∀ m a, repSem (eval (.seq (.subC (k + 2) 1) (.seq (f.comp (k + 3)
          ((k + 2) :: k :: bs)) (.seq (mov k (k + 3)) (.clr (k + 3)))))) (k + 1) m
              (setRegs3 s k a m m) =
          { s with
            regs := Function.update s.regs k
              (dfold (fun i a => f.sem (listEnv s) (i :: a :: β)) m a) } := by
        intro m
        induction m with
        | zero =>
            intro a
            simp only [repSem, dfold, setRegs3]
            state_eq
        | succ m ih =>
            intro a
            have hfa : List.Forall₂ (fun r v => r < k + 3 ∧ (setRegs3 s k a m m).regs r = v)
                [k + 2, k] [m, a] :=
              .cons ⟨by omega, by simp [setRegs3]⟩ (.cons ⟨by omega, by simp [setRegs3]⟩ .nil)
            have hy : RegInv (k + 3) ((k + 2) :: k :: bs) (m :: a :: β) (setRegs3 s k a m m) := by
              refine h.ext (k' := k + 3) (s' := setRegs3 s k a m m) (by omega) (fun r hr => ?_)
                (fun j hj => ?_) h.2.2 [k + 2, k] [m, a] hfa
              · simp only [setRegs3, Function.update_apply]
                rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
              · simp only [setRegs3, Function.update_apply]
                rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
                exact h.zero j (by omega)
            have hf := Ex.comp_eval f (k + 3) ((k + 2) :: k :: bs) (m :: a :: β) _ hy
            have e2 : eval (.subC (k + 2) 1) ({ setRegs3 s k a (m + 1) (m + 1) with
                regs := Function.update (setRegs3 s k a (m + 1) (m + 1)).regs
                    (k + 1) m } : St ℕ ℕ) =
                setRegs3 s k a m m := by
              simp only [eval, setRegs3]
              state_eq
            have e4 : eval (.seq (.subC (k + 2) 1) (.seq (f.comp (k + 3) ((k + 2) :: k :: bs))
                (.seq (mov k (k + 3)) (.clr (k + 3))))) ({ setRegs3 s k a (m + 1) (m + 1) with
                regs := Function.update (setRegs3 s k a (m + 1) (m + 1)).regs
                    (k + 1) m } : St ℕ ℕ) =
                setRegs3 s k (f.sem (listEnv s) (m :: a :: β)) m m := by
              simp only [eval_seq]
              rw [e2, hf, eval_mov (by omega)]
              simp only [eval, setRegs3]
              state_eq
            rw [repSem, e4, ih]
            rfl
      have e0 : eval (mov (k + 2) (k + 1)) (eval (n.comp (k + 1) bs) (eval (z.comp k bs) s)) =
          setRegs3 s k (z.sem (listEnv s) β) (n.sem (listEnv s) β) (n.sem (listEnv s) β) := by
        rw [hz, hn, eval_mov (by omega)]
        simp only [setRegs3]
        state_eq
      simp only [Ex.comp, eval_seq]
      rw [e0, eval_rep]
      have e1 : (setRegs3 s k (z.sem (listEnv s) β) (n.sem (listEnv s) β) (n.sem
          (listEnv s) β)).regs (k + 1) =
          n.sem (listEnv s) β := by
        simp [setRegs3]
      rw [e1, key]
      rfl

theorem listEnv_upd1 (s : St ℕ ℕ) (A : List ℕ) :
    listEnv { s with lists := Function.update s.lists 1 A } = listEnv s := by
  funext q
  simp [listEnv]

theorem RegInv.list1 {k : ℕ} {bs β : List ℕ} {s : St ℕ ℕ} (h : RegInv k bs β s) (A : List ℕ) :
    RegInv k bs β { s with lists := Function.update s.lists 1 A } :=
  ⟨h.1, h.2.1, by simp [h.2.2]⟩

def setRegs2List (s : St ℕ ℕ) (k m : ℕ) (A : List ℕ) : St ℕ ℕ :=
  { s with
    regs := Function.update (Function.update s.regs k m) (k + 1) m
    lists := Function.update s.lists 1 A }

theorem Gen.comp_eval : ∀ (g : Gen) (k : ℕ) (bs β : List ℕ) (s : St ℕ ℕ), RegInv k bs β s →
    eval (g.comp k bs) s =
      { s with lists := Function.update s.lists 1 (g.sem (listEnv s) β ++ s.lists 1) }
  | .nil, k, bs, β, s, h => by
      simp only [Gen.comp, Gen.sem, eval, List.reverse_nil, List.nil_append]
      state_eq
  | .push a, k, bs, β, s, h => by
      have ha := Ex.comp_eval a k bs β s h
      have hk := h.zero k le_rfl
      simp only [Gen.comp, Gen.sem, eval_seq, ha, eval]
      state_eq
  | .app g g', k, bs, β, s, h => by
      have h2 := Gen.comp_eval g' k bs β s h
      have h1 := Gen.comp_eval g k bs β _ (h.list1 (g'.sem (listEnv s) β ++ s.lists 1))
      simp only [Gen.comp, Gen.sem, eval_seq, h2, h1, listEnv_upd1]
      state_eq
  | .loop n g, k, bs, β, s, h => by
      have hn := Ex.comp_eval n k bs β s h
      have hk := h.zero k le_rfl
      have hk1 := h.zero (k + 1) (by omega)
      have key : ∀ m A, repSem (eval (.seq (.subC (k + 1) 1) (g.comp (k + 2) ((k + 1) :: bs))))
          k m (setRegs2List s k m A) = { s with
            lists := Function.update s.lists 1
              (((List.range m).flatMap fun i => g.sem (listEnv s) (i :: β)) ++ A) } := by
        intro m
        induction m with
        | zero =>
            intro A
            simp only [repSem, setRegs2List, List.range_zero, List.flatMap_nil, List.nil_append]
            state_eq
        | succ m ih =>
            intro A
            have hfa : List.Forall₂ (fun r v => r < k + 2 ∧ (setRegs2List s k m A).regs r = v)
                [k + 1] [m] := .cons ⟨by omega, by simp [setRegs2List]⟩ .nil
            have hy : RegInv (k + 2) ((k + 1) :: bs) (m :: β) (setRegs2List s k m A) := by
              refine h.ext (k' := k + 2) (s' := setRegs2List s k m A) (by omega) (fun r hr => ?_)
                (fun j hj => ?_) (by simp [setRegs2List, h.2.2]) [k + 1] [m] hfa
              · simp only [setRegs2List, Function.update_apply]
                rw [ite_eq_right (by omega), ite_eq_right (by omega)]
              · simp only [setRegs2List, Function.update_apply]
                rw [ite_eq_right (by omega), ite_eq_right (by omega)]
                exact h.zero j (by omega)
            have hg := Gen.comp_eval g (k + 2) ((k + 1) :: bs) (m :: β) _ hy
            have e2 : eval (.subC (k + 1) 1) ({ setRegs2List s k (m + 1) A with
                regs := Function.update (setRegs2List s k (m + 1) A).regs k m } : St ℕ ℕ) =
                setRegs2List s k m A := by
              simp only [eval, setRegs2List]
              state_eq
            have e4 : eval (.seq (.subC (k + 1) 1) (g.comp (k + 2) ((k + 1) :: bs)))
                ({ setRegs2List s k (m + 1) A with
                regs := Function.update (setRegs2List s k (m + 1) A).regs k m } : St ℕ ℕ) =
                setRegs2List s k m (g.sem (listEnv s) (m :: β) ++ A) := by
              rw [eval_seq, e2, hg]
              simp only [setRegs2List]
              state_eq
            rw [repSem, e4, ih]
            simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton,
              List.append_assoc]
      have e0 : eval (mov (k + 1) k) (eval (n.comp k bs) s) =
          setRegs2List s k (n.sem (listEnv s) β) (s.lists 1) := by
        rw [hn, eval_mov (by omega)]
        simp only [setRegs2List]
        state_eq
      simp only [Gen.comp, eval_seq]
      rw [e0, eval_rep]
      have e1 : (setRegs2List s k (n.sem (listEnv s) β) (s.lists 1)).regs k = n.sem (listEnv s) β :=
          by
        simp [setRegs2List]
      rw [e1, key]
      rfl
  | .ifz c g g', k, bs, β, s, h => by
      have hc := Ex.comp_eval c k bs β s h
      have hk := h.zero k le_rfl
      simp only [Gen.comp, eval_seq, hc, eval_ifZ, Function.update_self, Gen.sem]
      by_cases h0 : c.sem (listEnv s) β = 0
      · have e : ({ s with regs := Function.update s.regs k (c.sem (listEnv s) β) } : St ℕ ℕ) = s :=
          by
          state_eq
        rw [ite_eq_left h0, ite_eq_left h0, e, Gen.comp_eval g k bs β s h]
      · have e : eval (.clr k) ({ s with regs := Function.update s.regs k (c.sem (listEnv s) β) } :
            St ℕ ℕ) = s := by
          simp only [eval]
          state_eq
        rw [ite_eq_right h0, ite_eq_right h0, e, Gen.comp_eval g' k bs β s h]
  | .lett a g, k, bs, β, s, h => by
      have ha := Ex.comp_eval a k bs β s h
      have hk := h.zero k le_rfl
      have hfa : List.Forall₂ (fun r v => r < k + 1 ∧
          ({ s with regs := Function.update s.regs k (a.sem (listEnv s) β) } : St ℕ ℕ).regs r = v)
          [k] [a.sem (listEnv s) β] := .cons ⟨by omega, by simp⟩ .nil
      have hy : RegInv (k + 1) (k :: bs) (a.sem (listEnv s) β :: β)
          { s with regs := Function.update s.regs k (a.sem (listEnv s) β) } := by
        refine h.ext (k' := k + 1)
          (s' := { s with regs := Function.update s.regs k (a.sem (listEnv s) β) }) (by omega)
          (fun r hr => ?_) (fun j hj => ?_) h.2.2 [k] [a.sem (listEnv s) β] hfa
        · simp only [Function.update_apply]
          rw [ite_eq_right (by omega)]
        · simp only [Function.update_apply]
          rw [ite_eq_right (by omega)]
          exact h.zero j (by omega)
      have hg := Gen.comp_eval g (k + 1) (k :: bs) _ _ hy
      simp only [Gen.comp, eval_seq, ha, hg, Gen.sem, eval]
      state_eq

theorem opC_touch (o : Op) (k r : ℕ) (h : touches r (opC o k)) : k ≤ r := by
  cases o <;> simp [opC, touches, times, mov, cmpLe, minus, setC] at h <;> omega

theorem opC_wf (o : Op) (k : ℕ) : WF (opC o k) := by
  cases o
  · simp [opC, WF]
  · simp [opC, WF]
  · exact ⟨WF_times (by omega) (by omega) (by omega) (by omega),
      WF_mov (by omega), trivial, trivial⟩
  · exact ⟨WF_cmpLe (by omega) (by omega) 1 0,
      ⟨⟨WF_times (by omega) (by omega) (by omega) (by omega), show k + 3 ≠ k by omega⟩,
        ⟨trivial, WF_times (by omega) (by omega) (by omega) (by omega), show k + 3 ≠ k by omega,
          show k + 3 ≠ k + 1 by omega⟩⟩,
      WF_mov (by omega), trivial, trivial⟩

theorem findStep_touch (k r : ℕ) (h : touches r (findStep k)) : k ≤ r := by
  simp [findStep, touches, cmpEq, cmpLe, minus, setC, mov] at h
  omega

theorem Ex.comp_touch : ∀ (e : Ex) (k : ℕ) (bs : List ℕ) (r : ℕ), touches r (e.comp k bs) →
    k ≤ r ∨ r ∈ bs
  | .num c, k, bs, r, h => by
      simp [Ex.comp, touches] at h
      omega
  | .bv i, k, bs, r, h => by
      simp only [Ex.comp] at h
      cases e : bs[i]? with
      | none => simp [e, bvC, touches] at h
      | some r' =>
          simp only [e, bvC, touches] at h
          rcases h with h | h
          · omega
          · subst h
            exact Or.inr (List.mem_of_getElem? e)
  | .bin o a b, k, bs, r, h => by
      simp only [Ex.comp, touches] at h
      rcases h with h | h | h
      · exact Ex.comp_touch a k bs r h
      · rcases Ex.comp_touch b (k + 1) bs r h with h | h
        · omega
        · exact Or.inr h
      · exact Or.inl (opC_touch o k r h)
  | .ifz c a b, k, bs, r, h => by
      simp only [Ex.comp, touches] at h
      rcases h with h | h | h | h | h
      · exact Ex.comp_touch c k bs r h
      · omega
      · exact Ex.comp_touch a k bs r h
      · omega
      · exact Ex.comp_touch b k bs r h
  | .get q a, k, bs, r, h => by
      simp only [Ex.comp, touches] at h
      rcases h with h | h | h
      · rcases Ex.comp_touch a (k + 1) bs r h with h | h
        · omega
        · exact Or.inr h
      · simp [getL, setL, mov, touches] at h
        omega
      · omega
  | .idx q a, k, bs, r, h => by
      simp only [Ex.comp, touches] at h
      rcases h with h | h
      · rcases Ex.comp_touch a (k + 1) bs r h with h | h
        · omega
        · exact Or.inr h
      · simp only [searchC, touches, setL, false_or, or_false, or_assoc] at h
        rcases h with h | h | h | h | h
        · omega
        · exact Or.inl (findStep_touch k r h)
        all_goals omega
  | .len q, k, bs, r, h => by
      simp [Ex.comp, lenC, touches, setL] at h
      omega
  | .fold n z f, k, bs, r, h => by
      simp only [Ex.comp, touches] at h
      rcases h with h | h | h | h | h | h | h | h
      · exact Ex.comp_touch z k bs r h
      · rcases Ex.comp_touch n (k + 1) bs r h with h | h
        · omega
        · exact Or.inr h
      · simp [mov, touches] at h
        omega
      · omega
      · omega
      · rcases Ex.comp_touch f (k + 3) ((k + 2) :: k :: bs) r h with h | h
        · omega
        · simp only [List.mem_cons] at h
          rcases h with h | h | h
          · omega
          · omega
          · exact Or.inr h
      · simp [mov, touches] at h
        omega
      · omega

theorem Ex.comp_wf : ∀ (e : Ex) (k : ℕ) (bs : List ℕ), (∀ r ∈ bs, r < k) → WF (e.comp k bs)
  | .num c, k, bs, _ => trivial
  | .bv i, k, bs, hb => by
      simp only [Ex.comp]
      cases e : bs[i]? with
      | none => trivial
      | some r' =>
          have := hb r' (List.mem_of_getElem? e)
          simp only [bvC, WF]
          omega
  | .bin o a b, k, bs, hb => ⟨Ex.comp_wf a k bs hb,
      Ex.comp_wf b (k + 1) bs (fun r hr => by have := hb r hr; omega), opC_wf o k⟩
  | .ifz c a b, k, bs, hb => ⟨Ex.comp_wf c k bs hb, Ex.comp_wf a k bs hb, trivial,
      Ex.comp_wf b k bs hb⟩
  | .get q a, k, bs, hb => ⟨Ex.comp_wf a (k + 1) bs (fun r hr => by have := hb r hr; omega),
      WF_getL (by omega) (by omega) (by omega), trivial⟩
  | .idx q a, k, bs, hb => by
      refine ⟨Ex.comp_wf a (k + 1) bs (fun r hr => by have := hb r hr; omega),
        WF_setL (by omega), ⟨?_, ?_⟩, trivial, trivial, trivial⟩
      · exact ⟨⟨WF_cmpEq (by omega) (by omega) 1 0, ⟨trivial, trivial⟩, trivial⟩, trivial⟩
      · simp [findStep, touchesL, cmpEq, cmpLe, minus, setC, mov]
  | .len q, k, bs, _ => ⟨WF_setL (by omega), ⟨trivial, by simp [touchesL]⟩, trivial⟩
  | .fold n z f, k, bs, hb => by
      refine ⟨Ex.comp_wf z k bs hb, Ex.comp_wf n (k + 1) bs
        (fun r hr => by have := hb r hr; omega), WF_mov (by omega), ⟨trivial,
        Ex.comp_wf f (k + 3) ((k + 2) :: k :: bs) ?_, WF_mov (by omega), trivial⟩, ?_⟩
      · intro r hr
        simp only [List.mem_cons] at hr
        rcases hr with hr | hr | hr
        · omega
        · omega
        · have := hb r hr
          omega
      · intro ht
        simp only [touches] at ht
        rcases ht with ht | ht | ht | ht
        · omega
        · rcases Ex.comp_touch f (k + 3) ((k + 2) :: k :: bs) (k + 1) ht with h | h
          · omega
          · simp only [List.mem_cons] at h
            rcases h with h | h | h
            · omega
            · omega
            · have := hb _ h
              omega
        · simp [mov, touches] at ht
        · simp at ht

theorem Gen.comp_touch : ∀ (g : Gen) (k : ℕ) (bs : List ℕ) (r : ℕ), touches r (g.comp k bs) →
    k ≤ r ∨ r ∈ bs
  | .nil, k, bs, r, h => by simp [Gen.comp, touches] at h
  | .push a, k, bs, r, h => by
      simp only [Gen.comp, touches] at h
      rcases h with h | h | h
      · exact Ex.comp_touch a k bs r h
      · omega
      · omega
  | .app g g', k, bs, r, h => by
      simp only [Gen.comp, touches] at h
      rcases h with h | h
      · exact Gen.comp_touch g' k bs r h
      · exact Gen.comp_touch g k bs r h
  | .loop n g, k, bs, r, h => by
      simp only [Gen.comp, touches] at h
      rcases h with h | h | h | h | h
      · exact Ex.comp_touch n k bs r h
      · simp [mov, touches] at h
        omega
      · omega
      · omega
      · rcases Gen.comp_touch g (k + 2) ((k + 1) :: bs) r h with h | h
        · omega
        · simp only [List.mem_cons] at h
          rcases h with h | h
          · omega
          · exact Or.inr h
  | .ifz c g g', k, bs, r, h => by
      simp only [Gen.comp, touches] at h
      rcases h with h | h | h | h | h
      · exact Ex.comp_touch c k bs r h
      · omega
      · exact Gen.comp_touch g k bs r h
      · omega
      · exact Gen.comp_touch g' k bs r h
  | .lett a g, k, bs, r, h => by
      simp only [Gen.comp, touches] at h
      rcases h with h | h | h
      · exact Ex.comp_touch a k bs r h
      · rcases Gen.comp_touch g (k + 1) (k :: bs) r h with h | h
        · omega
        · simp only [List.mem_cons] at h
          rcases h with h | h
          · omega
          · exact Or.inr h
      · omega

theorem Gen.comp_wf : ∀ (g : Gen) (k : ℕ) (bs : List ℕ), (∀ r ∈ bs, r < k) → WF (g.comp k bs)
  | .nil, _, _, _ => trivial
  | .push a, k, bs, hb => ⟨Ex.comp_wf a k bs hb, trivial, trivial⟩
  | .app g g', k, bs, hb => ⟨Gen.comp_wf g' k bs hb, Gen.comp_wf g k bs hb⟩
  | .loop n g, k, bs, hb => by
      refine ⟨Ex.comp_wf n k bs hb, WF_mov (by omega), ⟨trivial,
        Gen.comp_wf g (k + 2) ((k + 1) :: bs) ?_⟩, ?_⟩
      · intro r hr
        simp only [List.mem_cons] at hr
        rcases hr with hr | hr
        · omega
        · have := hb r hr
          omega
      · intro ht
        simp only [touches] at ht
        rcases ht with ht | ht
        · omega
        · rcases Gen.comp_touch g (k + 2) ((k + 1) :: bs) k ht with h | h
          · omega
          · simp only [List.mem_cons] at h
            rcases h with h | h
            · omega
            · have := hb _ h
              omega
  | .ifz c g g', k, bs, hb => ⟨Ex.comp_wf c k bs hb, Gen.comp_wf g k bs hb, trivial,
      Gen.comp_wf g' k bs hb⟩
  | .lett a g, k, bs, hb => by
      refine ⟨Ex.comp_wf a k bs hb, Gen.comp_wf g (k + 1) (k :: bs) ?_, trivial⟩
      intro r hr
      simp only [List.mem_cons] at hr
      rcases hr with hr | hr
      · omega
      · have := hb r hr
        omega

theorem opC_cost (o : Op) (k X : ℕ) (s : St ℕ ℕ) (h2 : s.regs (k + 2) = 0)
    (h3 : s.regs (k + 3) = 0) (h4 : s.regs (k + 4) = 0) (hx : s.regs k ≤ X)
    (hy : s.regs (k + 1) ≤ X) (hr : o.ap (s.regs k) (s.regs (k + 1)) ≤ X) :
    cost (opC o k) s ≤ 60 * (X + 1) ^ 2 := by
  cases o with
  | add =>
      simp only [opC, cost_seq, cost, eval]
      simp
      nlinarith
  | sub =>
      simp only [opC, cost_seq, cost, eval]
      simp
      nlinarith
  | mul =>
      simp only [Op.ap] at hr
      have t1 := eval_times (r := k + 2) (a := k) (b := k + 1) (c := k + 3) (by omega) (by omega)
        (by omega) (by omega) s
      have c1 := cost_times (r := k + 2) (a := k) (b := k + 1) (c := k + 3) (by omega)
        (by omega) (by omega) (by omega) s (M := X) (by omega) hx hy (by omega)
      rw [opC, cost_seq, t1, cost_seq, cost_mov_eq (by omega), eval_mov (by omega), cost_seq]
      simp only [cost, eval]
      simp
      nlinarith
  | pair =>
      simp only [Op.ap] at hr
      have hc := cost_cmpLe (r := k + 2) (a := k + 1) (b := k) (t := k + 3) (by omega)
        (by omega) (by omega) 1 0 s (M := X) (by omega) hy hx (by omega)
      have ec := eval_cmpLe (r := k + 2) (a := k + 1) (b := k) (t := k + 3) (by omega)
        (by omega) (by omega) 1 0 s
      by_cases hyx : s.regs (k + 1) ≤ s.regs k
      · have hp : Nat.pair (s.regs k) (s.regs (k + 1)) =
            s.regs k * s.regs k + s.regs k + s.regs (k + 1) := by
          simp [Nat.pair, Nat.not_lt.2 hyx]
        rw [hp] at hr
        set s1 : St ℕ ℕ := { s with
          regs := Function.update (Function.update s.regs (k + 2) 1) (k + 3) 0 } with hs1
        have e1 : eval (cmpLe (k + 2) (k + 1) k (k + 3) 1 0) s = s1 := by
          rw [ec, hs1]
          simp only [hyx, ite_true]
        have r2 : s1.regs (k + 2) = 1 := by simp [hs1]
        rw [opC, cost_seq, e1, cost_seq, cost_ifZ, eval_ifZ, r2]
        simp only [one_ne_zero, ite_false]
        set s2 : St ℕ ℕ := eval (.clr (k + 2)) s1 with hs2
        have hr2 : ∀ j, s2.regs j = if j = k + 2 then 0 else if j = k + 3 then 0 else s.regs j := by
          intro j
          simp only [hs2, hs1, eval, Function.update_apply]
          split_ifs <;> rfl
        have c2 := cost_times (r := k + 3) (a := k) (b := k) (c := k + 4) (by omega)
          (by omega) (by omega) (by omega) s2 (M := X) (by rw [hr2]; simp)
          (by rw [hr2]; simp; omega) (by rw [hr2]; simp; omega) (by rw [hr2]; simp; omega)
        have t2 := eval_times (r := k + 3) (a := k) (b := k) (c := k + 4) (by omega) (by omega)
          (by omega) (by omega) s2
        simp only [cost_seq, eval_seq]
        rw [← hs2, t2, eval_mov (by omega), cost_mov_eq (by omega)]
        have cc : cost (.clr (k + 2)) s1 = 3 := by simp [cost, hs1]
        rw [cc]
        have a1 : s2.regs k = s.regs k := by rw [hr2]; simp
        have a2 : s2.regs (k + 1) = s.regs (k + 1) := by rw [hr2]; simp
        have hX : X + 1 ≤ (X + 1) ^ 2 := by nlinarith
        simp only [cost, eval, hr2]
        simp
        nlinarith
      · have hp : Nat.pair (s.regs k) (s.regs (k + 1)) =
            s.regs (k + 1) * s.regs (k + 1) + s.regs k := by
          simp [Nat.pair, Nat.lt_of_not_le hyx]
        rw [hp] at hr
        set s1 : St ℕ ℕ := { s with
          regs := Function.update (Function.update s.regs (k + 2) 0) (k + 3) 0 } with hs1
        have e1 : eval (cmpLe (k + 2) (k + 1) k (k + 3) 1 0) s = s1 := by
          rw [ec, hs1]
          simp only [hyx, ite_false]
        have r2 : s1.regs (k + 2) = 0 := by simp [hs1]
        rw [opC, cost_seq, e1, cost_seq, cost_ifZ, eval_ifZ, r2]
        simp only [ite_true]
        have hr1 : ∀ j, s1.regs j = if j = k + 2 then 0 else if j = k + 3 then 0 else s.regs j := by
          intro j
          simp only [hs1, Function.update_apply]
          split_ifs <;> rfl
        have c2 := cost_times (r := k + 3) (a := k + 1) (b := k + 1) (c := k + 4) (by omega)
          (by omega) (by omega) (by omega) s1 (M := X) (by rw [hr1]; simp)
          (by rw [hr1]; simp; omega) (by rw [hr1]; simp; omega) (by rw [hr1]; simp; omega)
        have t2 := eval_times (r := k + 3) (a := k + 1) (b := k + 1) (c := k + 4) (by omega)
          (by omega) (by omega) (by omega) s1
        simp only [cost_seq, eval_seq]
        rw [t2, eval_mov (by omega), cost_mov_eq (by omega)]
        have a1 : s1.regs k = s.regs k := by rw [hr1]; simp
        have a2 : s1.regs (k + 1) = s.regs (k + 1) := by rw [hr1]; simp
        have hX : X + 1 ≤ (X + 1) ^ 2 := by nlinarith
        simp only [cost, eval, hr1]
        simp
        nlinarith

def Ex.Bd (L : ℕ → List ℕ) (X : ℕ) : Ex → List ℕ → Prop
  | .num c, _ => c ≤ X
  | .bv i, β => β.getD i 0 ≤ X
  | .bin o a b, β => a.Bd L X β ∧ b.Bd L X β ∧ o.ap (a.sem L β) (b.sem L β) ≤ X
  | .ifz c a b, β => c.Bd L X β ∧ (if c.sem L β = 0 then a.Bd L X β else b.Bd L X β)
  | .get q a, β => a.Bd L X β ∧ (encNats (L q)).length ≤ X
  | .idx q a, β => a.Bd L X β ∧ (encNats (L q)).length ≤ X
  | .len q, _ => (encNats (L q)).length ≤ X
  | .fold n z f, β => n.Bd L X β ∧ z.Bd L X β ∧ ∃ I : ℕ → ℕ → Prop,
      I (n.sem L β) (z.sem L β) ∧ (∀ i a, I i a → a ≤ X) ∧ ∀ i < n.sem L β, ∀ a, I (i + 1) a →
        f.Bd L X (i :: a :: β) ∧ I i (f.sem L (i :: a :: β))

theorem dfold_inv (F : ℕ → ℕ → ℕ) (I : ℕ → ℕ → Prop) (n : ℕ)
    (h : ∀ i < n, ∀ a, I (i + 1) a → I i (F i a)) : ∀ m ≤ n, ∀ a, I m a → I 0 (dfold F m a)
  | 0, _, _, ha => ha
  | m + 1, hm, a, ha => dfold_inv F I n h m (by omega) _ (h m (by omega) a ha)

theorem getD_le_enc (l : List ℕ) (i : ℕ) : l.getD i 0 ≤ (encNats l).length := by
  rw [List.getD_eq_getElem?_getD]
  cases e : l[i]? with
  | none => simp
  | some v =>
      simp only [Option.getD_some]
      exact le_encNats_length (List.mem_of_getElem? e)

theorem idxOf_le_enc (l : List ℕ) (v : ℕ) : l.idxOf v ≤ (encNats l).length :=
  le_trans List.idxOf_le_length (length_le_encNats_length l)

theorem Ex.sem_le : ∀ (e : Ex) (L : ℕ → List ℕ) (X : ℕ) (β : List ℕ), e.Bd L X β →
    e.sem L β ≤ X
  | .num _, _, _, _, h => h
  | .bv _, _, _, _, h => h
  | .bin _ _ _, _, _, _, h => h.2.2
  | .ifz c a b, L, X, β, h => by
      simp only [Ex.Bd] at h
      simp only [Ex.sem]
      split_ifs with h0
      · rw [ite_eq_left h0] at h
        exact Ex.sem_le a L X β h.2
      · rw [ite_eq_right h0] at h
        exact Ex.sem_le b L X β h.2
  | .get q a, L, X, β, h => le_trans (getD_le_enc _ _) h.2
  | .idx q a, L, X, β, h => le_trans (idxOf_le_enc _ _) h.2
  | .len q, L, X, β, h => le_trans (length_le_encNats_length _) h
  | .fold n z f, L, X, β, h => by
      obtain ⟨_, _, I, hz, hI, hf⟩ := h
      exact hI 0 _ (dfold_inv _ I (n.sem L β) (fun i hi a ha => (hf i hi a ha).2) _ le_rfl _ hz)

def Ex.A : Ex → ℕ
  | .num _ => 1
  | .bv _ => 6
  | .bin _ a b => a.A + b.A + 60
  | .ifz c a b => c.A + a.A + b.A + 4
  | .get _ a => a.A + 30
  | .idx _ a => a.A + 80
  | .len _ => 20
  | .fold n z f => n.A + z.A + f.A + 40

def Ex.D : Ex → ℕ
  | .num _ => 1
  | .bv _ => 1
  | .bin _ a b => a.D + b.D + 2
  | .ifz c a b => c.D + a.D + b.D + 1
  | .get _ a => a.D + 2
  | .idx _ a => a.D + 2
  | .len _ => 2
  | .fold n z f => n.D + z.D + f.D + 2

theorem pow_le_pow_of_le (Y : ℕ) (hY : 1 ≤ Y) {a b : ℕ} (h : a ≤ b) : Y ^ a ≤ Y ^ b :=
  Nat.pow_le_pow_right hY h

theorem len_cost (k X : ℕ) : ∀ (l : List ℕ) (x : St ℕ ℕ), x.lists 0 = l → x.regs (k + 1) ≤ X →
    (∀ a ∈ l, a ≤ X) →
    eachCost (eval (.addC k 1 : Cmd ℕ ℕ)) (cost (.addC k 1)) (k + 1) 0 l x ≤
      l.length * (4 * X + 4) + 1 := by
  intro l x hl hx hb
  refine eachCost_le _ _ _ _ (fun l x => x.regs (k + 1) ≤ X ∧ ∀ a ∈ l, a ≤ X) (4 * X + 3)
    (fun n ns y hy => ⟨⟨?_, fun a ha => hy.2 a (by simp [ha])⟩, ?_⟩) l x ⟨hx, hb⟩
  · simp only [eval, Function.update_apply]
    simp
    exact hy.2 n (by simp)
  · have := hy.2 n (by simp)
    simp only [cost]
    omega

theorem len_regs (k X : ℕ) : ∀ (l : List ℕ) (x : St ℕ ℕ), x.regs (k + 1) ≤ X →
    (∀ a ∈ l, a ≤ X) →
    (eachSem (eval (.addC k 1 : Cmd ℕ ℕ)) (k + 1) 0 l x).regs (k + 1) ≤ X := by
  intro l x hx hb
  exact (eachSem_induct _ _ _ (fun l x => x.regs (k + 1) ≤ X ∧ ∀ a ∈ l, a ≤ X)
    (fun n ns y hy => ⟨by simp [eval]; exact hy.2 n (by simp),
      fun a ha => hy.2 a (by simp [ha])⟩) l x ⟨hx, hb⟩).1

def FindInv (k X : ℕ) (l : List ℕ) (x : St ℕ ℕ) : Prop :=
  x.regs (k + 2) ≤ X ∧ x.regs (k + 4) = 0 ∧ x.regs (k + 5) = 0 ∧ x.regs (k + 1) ≤ X ∧
    x.regs (k + 3) ≤ 1 ∧ ∀ a ∈ l, a ≤ X

theorem findStep_inv (k X n : ℕ) (ns : List ℕ) (y : St ℕ ℕ) (hy : FindInv k X (n :: ns) y) :
    FindInv k X ns (eval (findStep k) { y with
      regs := Function.update y.regs (k + 2) n
      lists := Function.update y.lists 0 ns }) ∧
    cost (findStep k) { y with
      regs := Function.update y.regs (k + 2) n
      lists := Function.update y.lists 0 ns } ≤ 32 * (X + 1) + 8 := by
  obtain ⟨h2, h4, h5, h1, h3, hb⟩ := hy
  have hn := hb n (by simp)
  set z : St ℕ ℕ := { y with
      regs := Function.update y.regs (k + 2) n
      lists := Function.update y.lists 0 ns } with hz
  have ec := eval_cmpEq (r := k + 4) (a := k + 2) (b := k + 1) (t := k + 5) (by omega)
    (by omega) (by omega) 1 0 z
  have cc := cost_cmpEq (r := k + 4) (a := k + 2) (b := k + 1) (t := k + 5) (by omega)
    (by omega) (by omega) 1 0 z (M := X) (by simp [hz, h4]) (by simp [hz, hn])
    (by simp [hz]; omega) (by simp [hz, h5])
  by_cases h0 : y.regs (k + 3) = 0
  · have hz3 : z.regs (k + 3) = 0 := by simp [hz, h0]
    rw [findStep, eval_ifZ, cost_ifZ, ite_eq_left hz3, ite_eq_left hz3, eval_seq, cost_seq, ec,
      eval_seq, cost_seq, eval_ifZ, cost_ifZ]
    clear ec
    simp only [hz] at cc
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, fun a ha => hb a (by simp [ha])⟩, ?_⟩
    all_goals simp [eval, cost, hz, h0]
    all_goals split_ifs <;> simp <;> omega
  · have hz3 : z.regs (k + 3) ≠ 0 := by simp [hz, h0]
    rw [findStep, eval_ifZ, cost_ifZ, ite_eq_right hz3, ite_eq_right hz3]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, fun a ha => hb a (by simp [ha])⟩, ?_⟩
    all_goals simp [eval, cost, hz]
    all_goals omega

theorem fold_regInv (k : ℕ) (bs β : List ℕ) (s : St ℕ ℕ) (h : RegInv k bs β s) (a m : ℕ) :
    RegInv (k + 3) ((k + 2) :: k :: bs) (m :: a :: β) (setRegs3 s k a m m) := by
  have hfa : List.Forall₂ (fun r v => r < k + 3 ∧ (setRegs3 s k a m m).regs r = v)
      [k + 2, k] [m, a] :=
    .cons ⟨by omega, by simp [setRegs3]⟩ (.cons ⟨by omega, by simp [setRegs3]⟩ .nil)
  refine h.ext (k' := k + 3) (s' := setRegs3 s k a m m) (by omega) (fun r hr => ?_)
    (fun j hj => ?_) h.2.2 [k + 2, k] [m, a] hfa
  · simp only [setRegs3, Function.update_apply]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · simp only [setRegs3, Function.update_apply]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    exact h.zero j (by omega)

def foldBody (f : Ex) (k : ℕ) (bs : List ℕ) : Cmd ℕ ℕ :=
  .seq (.subC (k + 2) 1) (.seq (f.comp (k + 3) ((k + 2) :: k :: bs))
    (.seq (mov k (k + 3)) (.clr (k + 3))))

theorem fold_sub (k : ℕ) (s : St ℕ ℕ) (a m : ℕ) :
    eval (.subC (k + 2) 1) ({ setRegs3 s k a (m + 1) (m + 1) with
      regs := Function.update (setRegs3 s k a (m + 1) (m + 1)).regs (k + 1) m } : St ℕ ℕ) =
      setRegs3 s k a m m := by
  simp only [eval, setRegs3]
  state_eq

theorem fold_body_eval (f : Ex) (k : ℕ) (bs β : List ℕ) (s : St ℕ ℕ) (h : RegInv k bs β s)
    (a m : ℕ) :
    eval (foldBody f k bs) ({ setRegs3 s k a (m + 1) (m + 1) with
      regs := Function.update (setRegs3 s k a (m + 1) (m + 1)).regs (k + 1) m } : St ℕ ℕ) =
      setRegs3 s k (f.sem (listEnv s) (m :: a :: β)) m m := by
  have hk3 := h.zero (k + 3) (by omega)
  rw [foldBody, eval_seq, fold_sub, eval_seq,
    Ex.comp_eval f (k + 3) _ _ _ (fold_regInv k bs β s h a m), eval_seq, eval_mov (by omega)]
  simp only [eval, setRegs3]
  state_eq

theorem Ex.comp_cost : ∀ (e : Ex) (k : ℕ) (bs β : List ℕ) (s : St ℕ ℕ) (X : ℕ), RegInv k bs β s →
    e.Bd (listEnv s) X β → cost (e.comp k bs) s ≤ e.A * (X + 1) ^ e.D
  | .num c, k, bs, β, s, X, h, hb => by
      simp only [Ex.comp, cost, Ex.A, Ex.D, pow_one]
      omega
  | .bv i, k, bs, β, s, X, h, hb => by
      simp only [Ex.Bd, List.getD_eq_getElem?_getD] at hb
      simp only [Ex.comp, Ex.A, Ex.D]
      rcases fa_get h.1 i with ⟨h1, h2⟩ | ⟨r, v, h1, h2, h3, hv⟩
      · rw [h1]
        simp only [bvC, cost, pow_one]
        omega
      · rw [h1]
        rw [h2] at hb
        simp only [bvC, cost, Option.getD_some, pow_one] at hb ⊢
        omega
  | .bin o a b, k, bs, β, s, X, h, hb => by
      obtain ⟨ha, hb', ho⟩ := hb
      have ea := Ex.comp_eval a k bs β s h
      have ca := Ex.comp_cost a k bs β s X h ha
      have h1 := h.set k (a.sem (listEnv s) β) le_rfl
      rw [← ea] at h1
      have hL1 : listEnv (eval (a.comp k bs) s) = listEnv s := by rw [ea]; rfl
      have cb := Ex.comp_cost b (k + 1) bs β _ X h1 (by rw [hL1]; exact hb')
      have eb := Ex.comp_eval b (k + 1) bs β _ h1
      have va := Ex.sem_le a _ X β ha
      have vb := Ex.sem_le b _ X β hb'
      have z2 := h.zero (k + 2) (by omega)
      have z3 := h.zero (k + 3) (by omega)
      have z4 := h.zero (k + 4) (by omega)
      have co := opC_cost o k X (eval (b.comp (k + 1) bs) (eval (a.comp k bs) s))
        (by rw [eb, hL1, ea]; simp [z2]) (by rw [eb, hL1, ea]; simp [z3])
        (by rw [eb, hL1, ea]; simp [z4]) (by rw [eb, hL1, ea]; simp; omega)
        (by rw [eb, hL1, ea]; simp; omega) (by rw [eb, hL1, ea]; simp; exact ho)
      simp only [Ex.comp, cost_seq, Ex.A, Ex.D]
      have p1 := pow_le_pow_of_le (X + 1) (by omega) (show a.D ≤ a.D + b.D + 2 by omega)
      have p2 := pow_le_pow_of_le (X + 1) (by omega) (show b.D ≤ a.D + b.D + 2 by omega)
      have p3 := pow_le_pow_of_le (X + 1) (by omega) (show 2 ≤ a.D + b.D + 2 by omega)
      have q1 := Nat.mul_le_mul_left a.A p1
      have q2 := Nat.mul_le_mul_left b.A p2
      have e : (a.A + b.A + 60) * (X + 1) ^ (a.D + b.D + 2) = a.A * (X + 1) ^ (a.D + b.D + 2) +
          b.A * (X + 1) ^ (a.D + b.D + 2) + 60 * (X + 1) ^ (a.D + b.D + 2) := by ring
      omega
  | .ifz c a b, k, bs, β, s, X, h, hb => by
      obtain ⟨hc, hab⟩ := hb
      have cc := Ex.comp_cost c k bs β s X h hc
      have vc := Ex.sem_le c _ X β hc
      have hk := h.zero k le_rfl
      simp only [Ex.comp, cost_seq, Ex.comp_eval c k bs β s h, cost_ifZ, Function.update_self]
      simp only [Ex.A, Ex.D]
      have p1 := pow_le_pow_of_le (X + 1) (by omega) (show c.D ≤ c.D + a.D + b.D + 1 by omega)
      have p2 := pow_le_pow_of_le (X + 1) (by omega) (show a.D ≤ c.D + a.D + b.D + 1 by omega)
      have p3 := pow_le_pow_of_le (X + 1) (by omega) (show b.D ≤ c.D + a.D + b.D + 1 by omega)
      have p4 := pow_le_pow_of_le (X + 1) (by omega) (show 1 ≤ c.D + a.D + b.D + 1 by omega)
      have q1 := Nat.mul_le_mul_left c.A p1
      have q2 := Nat.mul_le_mul_left a.A p2
      have q3 := Nat.mul_le_mul_left b.A p3
      have e : (c.A + a.A + b.A + 4) * (X + 1) ^ (c.D + a.D + b.D + 1) =
          c.A * (X + 1) ^ (c.D + a.D + b.D + 1) + a.A * (X + 1) ^ (c.D + a.D + b.D + 1) +
          b.A * (X + 1) ^ (c.D + a.D + b.D + 1) + 4 * (X + 1) ^ (c.D + a.D + b.D + 1) := by ring
      by_cases h0 : c.sem (listEnv s) β = 0
      · rw [ite_eq_left h0] at hab
        have es : ({ s with regs := Function.update s.regs k (c.sem (listEnv s) β) } : St ℕ ℕ) =
            s := by
          state_eq
        rw [ite_eq_left h0, es]
        have ca := Ex.comp_cost a k bs β s X h hab
        simp only [pow_one] at p4
        omega
      · rw [ite_eq_right h0] at hab
        have es : eval (.clr k) ({ s with regs := Function.update s.regs k (c.sem (listEnv s) β) } :
            St ℕ ℕ) = s := by
          simp only [eval]
          state_eq
        rw [ite_eq_right h0, es]
        have cb := Ex.comp_cost b k bs β s X h hab
        simp only [cost, Function.update_self]
        simp only [pow_one] at p4
        omega
  | .get q a, k, bs, β, s, X, h, hb => by
      obtain ⟨ha, hq⟩ := hb
      have h1 : RegInv (k + 1) bs β s := h.up (by omega) (fun _ _ => rfl)
        (fun j hj => h.zero j (by omega)) h.2.2
      have ca := Ex.comp_cost a (k + 1) bs β s X h1 ha
      have ea := Ex.comp_eval a (k + 1) bs β s h1
      have va := Ex.sem_le a _ X β ha
      have hk := h.zero k le_rfl
      have hk2 := h.zero (k + 2) (by omega)
      have hl := h.2.2
      have cg := cost_getL (r := k) (i := k + 1) (c := k + 2) (q := q + 2) (t := 0) (by omega)
        (by omega) (by omega) (eval (a.comp (k + 1) bs) s) (M := X) (by rw [ea]; simp; omega)
        (by rw [ea]; simp; omega) (by rw [ea]; simp; omega) (by rw [ea]; simpa [listEnv] using hq)
        (by rw [ea]; simp [hl, encNats_nil])
      have eg := eval_getL (r := k) (i := k + 1) (c := k + 2) (q := q + 2) (t := 0) (by omega)
        (by omega) (by omega) (eval (a.comp (k + 1) bs) s)
      have cl : cost (.clr (k + 1) : Cmd ℕ ℕ) (eval (getL k (q + 2) (k + 1) (k + 2) 0)
          (eval (a.comp (k + 1) bs) s)) ≤ 2 * X + 1 := by
        rw [eg, ea]
        simp [cost]
        omega
      simp only [Ex.comp, cost_seq, Ex.A, Ex.D]
      have p1 := pow_le_pow_of_le (X + 1) (by omega) (show a.D ≤ a.D + 2 by omega)
      have q1 := Nat.mul_le_mul_left a.A p1
      have e : (a.A + 30) * (X + 1) ^ (a.D + 2) =
          a.A * (X + 1) ^ (a.D + 2) + 30 * (X + 1) ^ (a.D + 2) := by ring
      have p3 : (X + 1) ^ 2 ≤ (X + 1) ^ (a.D + 2) := pow_le_pow_of_le (X + 1) (by omega) (by omega)
      have hx : X + 1 ≤ (X + 1) ^ 2 := by nlinarith
      omega
  | .idx q a, k, bs, β, s, X, h, hb => by
      obtain ⟨ha, hq⟩ := hb
      have h1 : RegInv (k + 1) bs β s := h.up (by omega) (fun _ _ => rfl)
        (fun j hj => h.zero j (by omega)) h.2.2
      have ca := Ex.comp_cost a (k + 1) bs β s X h1 ha
      have ea := Ex.comp_eval a (k + 1) bs β s h1
      have va := Ex.sem_le a _ X β ha
      have hl := h.2.2
      have hq' : (encNats (s.lists (q + 2))).length ≤ X := by simpa [listEnv] using hq
      have hlen := le_trans (length_le_encNats_length _) hq'
      have hel : ∀ v ∈ s.lists (q + 2), v ≤ X := fun v hv => le_trans (le_encNats_length hv) hq'
      simp only [Ex.comp, cost_seq, searchC, Ex.A, Ex.D]
      set S1 := eval (a.comp (k + 1) bs) s with hS1
      have hS1l : S1.lists = s.lists := by rw [ea]
      have hS1r : S1.regs = Function.update s.regs (k + 1) (a.sem (listEnv s) β) := by rw [ea]
      have cs : cost (setL (q + 2) 0 : Cmd ℕ ℕ) S1 ≤ 4 * X + 3 := by
        rw [cost_setL (by omega), hS1l, hl, encNats_nil]
        simp only [List.length_nil]
        omega
      set S2 := eval (setL (q + 2) 0) S1 with hS2
      have eS2 : S2 = { S1 with lists := Function.update S1.lists 0 (S1.lists (q + 2)) } :=
        eval_setL (by omega) S1
      have fi : FindInv k X (S2.lists 0) S2 := by
        rw [eS2]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [hS1r, h.zero (k + 2) (by omega)]
        · simp [hS1r, h.zero (k + 4) (by omega)]
        · simp [hS1r, h.zero (k + 5) (by omega)]
        · simp [hS1r, va]
        · simp [hS1r, h.zero (k + 3) (by omega)]
        · simpa [hS1l] using hel
      have hlen2 : (S2.lists 0).length ≤ X := by rw [eS2]; simpa [hS1l] using hlen
      have ce := eachCost_le (eval (findStep k)) (cost (findStep k)) (k + 2) 0 (FindInv k X)
        (2 * X + 2 * X + 2 + (32 * (X + 1) + 8))
        (fun n ns y hy => ⟨(findStep_inv k X n ns y hy).1, by
          have := (findStep_inv k X n ns y hy).2
          have := hy.1
          have := hy.2.2.2.2.2 n (by simp)
          omega⟩) _ S2 fi
      have fe := eachSem_induct (eval (findStep k)) (k + 2) 0 (FindInv k X)
        (fun n ns y hy => (findStep_inv k X n ns y hy).1) _ S2 fi
      rw [cost_each, eval_each]
      set E := eachSem (eval (findStep k)) (k + 2) 0 (S2.lists 0) S2 with hE
      obtain ⟨f2, _, _, f1, f3, _⟩ := fe
      have c1 : cost (.clr (k + 1) : Cmd ℕ ℕ) E ≤ 2 * X + 1 := by simp only [cost]; omega
      have c2 : cost (.clr (k + 2) : Cmd ℕ ℕ) (eval (.clr (k + 1)) E) ≤ 2 * X + 1 := by
        simp only [cost, eval, Function.update_apply]
        simp
        omega
      have c3 : cost (.clr (k + 3) : Cmd ℕ ℕ) (eval (.clr (k + 2)) (eval (.clr (k + 1)) E)) ≤
          3 := by
        simp only [cost, eval, Function.update_apply]
        simp
        omega
      have p1 := pow_le_pow_of_le (X + 1) (by omega) (show a.D ≤ a.D + 2 by omega)
      have q1 := Nat.mul_le_mul_left a.A p1
      have e : (a.A + 80) * (X + 1) ^ (a.D + 2) =
          a.A * (X + 1) ^ (a.D + 2) + 80 * (X + 1) ^ (a.D + 2) := by ring
      have p3 : (X + 1) ^ 2 ≤ (X + 1) ^ (a.D + 2) := pow_le_pow_of_le (X + 1) (by omega) (by omega)
      have hm : (S2.lists 0).length * (2 * X + 2 * X + 2 + (32 * (X + 1) + 8) + 1) ≤
          X * (36 * (X + 1) + 7) := Nat.mul_le_mul hlen2 (by omega)
      have hx : X * (36 * (X + 1) + 7) + 13 * (X + 1) ≤ 50 * (X + 1) ^ 2 := by nlinarith
      omega
  | .len q, k, bs, β, s, X, h, hb => by
      have hl := h.2.2
      have hq' : (encNats (s.lists (q + 2))).length ≤ X := by simpa [listEnv, Ex.Bd] using hb
      have hlen := le_trans (length_le_encNats_length _) hq'
      have hel : ∀ v ∈ s.lists (q + 2), v ≤ X := fun v hv => le_trans (le_encNats_length hv) hq'
      have hk1 := h.zero (k + 1) (by omega)
      simp only [Ex.comp, lenC, cost_seq, Ex.A, Ex.D]
      have cs : cost (setL (q + 2) 0 : Cmd ℕ ℕ) s ≤ 4 * X + 3 := by
        rw [cost_setL (by omega), hl, encNats_nil]
        simp only [List.length_nil]
        omega
      set S2 := eval (setL (q + 2) 0) s with hS2
      have eS2 : S2 = { s with lists := Function.update s.lists 0 (s.lists (q + 2)) } :=
        eval_setL (by omega) s
      have hr1 : S2.regs (k + 1) ≤ X := by rw [eS2]; simp [hk1]
      have hb2 : ∀ v ∈ S2.lists 0, v ≤ X := by rw [eS2]; simpa using hel
      have hlen2 : (S2.lists 0).length ≤ X := by rw [eS2]; simpa using hlen
      have ce := len_cost k X (S2.lists 0) S2 rfl hr1 hb2
      have cr := len_regs k X (S2.lists 0) S2 hr1 hb2
      rw [cost_each, eval_each]
      have c1 : cost (.clr (k + 1) : Cmd ℕ ℕ)
          (eachSem (eval (.addC k 1 : Cmd ℕ ℕ)) (k + 1) 0 (S2.lists 0) S2) ≤ 2 * X + 1 := by
        simp only [cost]
        omega
      have hm : (S2.lists 0).length * (4 * X + 4) ≤ X * (4 * X + 4) :=
        Nat.mul_le_mul_right _ hlen2
      have hx : X * (4 * X + 4) + 7 * (X + 1) ≤ 20 * (X + 1) ^ 2 := by nlinarith
      omega
  | .fold n z f, k, bs, β, s, X, h, hb => by
      obtain ⟨hn, hz, I, hIz, hIX, hI⟩ := hb
      have cz := Ex.comp_cost z k bs β s X h hz
      have h1 := h.set k (z.sem (listEnv s) β) le_rfl
      have cn := Ex.comp_cost n (k + 1) bs β _ X h1 hn
      have vn := Ex.sem_le n _ X β hn
      have hk1 := h.zero (k + 1) (by omega)
      have hk2 := h.zero (k + 2) (by omega)
      have hk3 := h.zero (k + 3) (by omega)
      set N := n.sem (listEnv s) β with hN
      set B := f.A * (X + 1) ^ f.D + 8 * (X + 1) + 1 with hB
      have hrep : ∀ m x, (∃ a, I (m + 1) a ∧ x = setRegs3 s k a (m + 1) (m + 1) ∧ m + 1 ≤ N) →
          (∃ a, I m a ∧
            eval (foldBody f k bs) { x with regs := Function.update x.regs (k + 1) m } =
              setRegs3 s k a m m ∧ m ≤ N) ∧
          cost (foldBody f k bs) { x with regs := Function.update x.regs (k + 1) m } ≤ B := by
        rintro m x ⟨a, ha, rfl, hm⟩
        have hIa := hI m (by omega) a ha
        refine ⟨⟨_, hIa.2, fold_body_eval f k bs β s h a m, by omega⟩, ?_⟩
        have cf := Ex.comp_cost f (k + 3) _ _ _ X (fold_regInv k bs β s h a m) hIa.1
        have vf := Ex.sem_le f _ X _ hIa.1
        have va := hIX _ a ha
        rw [foldBody, cost_seq, fold_sub, cost_seq, cost_seq,
          Ex.comp_eval f (k + 3) _ _ _ (fold_regInv k bs β s h a m), cost_mov_eq (by omega),
          eval_mov (by omega)]
        simp only [cost, setRegs3, listEnv_regs] at cf vf ⊢
        simp
        omega
      have crep := repCost_le (eval (foldBody f k bs)) (cost (foldBody f k bs)) (k + 1)
        (fun m x => ∃ a, I m a ∧ x = setRegs3 s k a m m ∧ m ≤ N) B
        (fun m x hx => by
          obtain ⟨a, ha, hx, hm⟩ := hx
          obtain ⟨⟨a', ha', e', hm'⟩, c'⟩ := hrep m x ⟨a, ha, hx, hm⟩
          exact ⟨⟨a', ha', e', hm'⟩, c'⟩) N (setRegs3 s k (z.sem (listEnv s) β) N N)
        ⟨_, hIz, rfl, le_rfl⟩
      have e0 : eval (mov (k + 2) (k + 1)) (eval (n.comp (k + 1) bs) (eval (z.comp k bs) s)) =
          setRegs3 s k (z.sem (listEnv s) β) N N := by
        rw [Ex.comp_eval z k bs β s h, Ex.comp_eval n (k + 1) bs β _ h1, eval_mov (by omega)]
        simp only [setRegs3]
        state_eq
      have cm : cost (mov (k + 2) (k + 1)) (eval (n.comp (k + 1) bs) (eval (z.comp k bs) s)) ≤
          4 * X + 3 := by
        rw [Ex.comp_eval z k bs β s h, Ex.comp_eval n (k + 1) bs β _ h1, cost_mov_eq (by omega)]
        simp only [listEnv_regs]
        simp [hk2]
        omega
      simp only [Ex.comp, cost_seq]
      rw [e0, cost_rep]
      have e1 : (setRegs3 s k (z.sem (listEnv s) β) N N).regs (k + 1) = N := by simp [setRegs3]
      rw [e1]
      have crep' : repCost (eval (foldBody f k bs)) (cost (foldBody f k bs)) (k + 1) N
          (setRegs3 s k (z.sem (listEnv s) β) N N) ≤ N * (B + 1) + 1 := crep
      simp only [foldBody] at crep'
      have cn' : cost (n.comp (k + 1) bs) (eval (z.comp k bs) s) ≤ n.A * (X + 1) ^ n.D := by
        rw [Ex.comp_eval z k bs β s h]
        exact cn
      simp only [Ex.A, Ex.D]
      have p1 := pow_le_pow_of_le (X + 1) (by omega) (show n.D ≤ n.D + z.D + f.D + 2 by omega)
      have p2 := pow_le_pow_of_le (X + 1) (by omega) (show z.D ≤ n.D + z.D + f.D + 2 by omega)
      have p3 := pow_le_pow_of_le (X + 1) (by omega) (show f.D + 1 ≤ n.D + z.D + f.D + 2 by omega)
      have p4 := pow_le_pow_of_le (X + 1) (by omega) (show 2 ≤ n.D + z.D + f.D + 2 by omega)
      have q1 := Nat.mul_le_mul_left n.A p1
      have q2 := Nat.mul_le_mul_left z.A p2
      have q3 := Nat.mul_le_mul_left f.A p3
      have hNB : N * (B + 1) ≤ (X + 1) * (B + 1) := Nat.mul_le_mul_right _ (by omega)
      have e2 : (X + 1) * (B + 1) = f.A * (X + 1) ^ (f.D + 1) + 8 * (X + 1) ^ 2 + 2 * (X + 1) := by
        rw [hB]
        ring
      have e : (n.A + z.A + f.A + 40) * (X + 1) ^ (n.D + z.D + f.D + 2) =
          n.A * (X + 1) ^ (n.D + z.D + f.D + 2) + z.A * (X + 1) ^ (n.D + z.D + f.D + 2) +
          f.A * (X + 1) ^ (n.D + z.D + f.D + 2) + 40 * (X + 1) ^ (n.D + z.D + f.D + 2) := by ring
      have hX : X + 1 ≤ (X + 1) ^ 2 := by nlinarith
      omega

def Gen.Bd (L : ℕ → List ℕ) (X : ℕ) : Gen → List ℕ → Prop
  | .nil, _ => True
  | .push a, β => a.Bd L X β
  | .app g h, β => g.Bd L X β ∧ h.Bd L X β
  | .loop n g, β => n.Bd L X β ∧ ∀ i < n.sem L β, g.Bd L X (i :: β)
  | .ifz c g h, β => c.Bd L X β ∧ (if c.sem L β = 0 then g.Bd L X β else h.Bd L X β)
  | .lett a g, β => a.Bd L X β ∧ g.Bd L X (a.sem L β :: β)

def Gen.A : Gen → ℕ
  | .nil => 1
  | .push a => a.A + 10
  | .app g h => g.A + h.A
  | .loop n g => n.A + g.A + 20
  | .ifz c g h => c.A + g.A + h.A + 4
  | .lett a g => a.A + g.A + 4

def Gen.D : Gen → ℕ
  | .nil => 1
  | .push a => a.D + 1
  | .app g h => g.D + h.D
  | .loop n g => n.D + g.D + 2
  | .ifz c g h => c.D + g.D + h.D + 1
  | .lett a g => a.D + g.D + 1

theorem loop_regInv (k : ℕ) (bs β : List ℕ) (s : St ℕ ℕ) (h : RegInv k bs β s) (m : ℕ)
    (A : List ℕ) :
    RegInv (k + 2) ((k + 1) :: bs) (m :: β) (setRegs2List s k m A) := by
  have hfa : List.Forall₂ (fun r v => r < k + 2 ∧ (setRegs2List s k m A).regs r = v)
      [k + 1] [m] := .cons ⟨by omega, by simp [setRegs2List]⟩ .nil
  refine h.ext (k' := k + 2) (s' := setRegs2List s k m A) (by omega) (fun r hr => ?_)
    (fun j hj => ?_) (by simp [setRegs2List, h.2.2]) [k + 1] [m] hfa
  · simp only [setRegs2List, Function.update_apply]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · simp only [setRegs2List, Function.update_apply]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact h.zero j (by omega)

theorem loop_sub (k : ℕ) (s : St ℕ ℕ) (m : ℕ) (A : List ℕ) :
    eval (.subC (k + 1) 1) ({ setRegs2List s k (m + 1) A with
      regs := Function.update (setRegs2List s k (m + 1) A).regs k m } : St ℕ ℕ) =
          setRegs2List s k m A := by
  simp only [eval, setRegs2List]
  state_eq

theorem listEnv_setRegs2List (s : St ℕ ℕ) (k m : ℕ) (A : List ℕ) : listEnv (setRegs2List s k m A) =
    listEnv s := by
  funext q
  simp [listEnv, setRegs2List]

theorem loop_body_eval (g : Gen) (k : ℕ) (bs β : List ℕ) (s : St ℕ ℕ) (h : RegInv k bs β s)
    (m : ℕ) (A : List ℕ) :
    eval (.seq (.subC (k + 1) 1) (g.comp (k + 2) ((k + 1) :: bs))) ({ setRegs2List s k
        (m + 1) A with
      regs := Function.update (setRegs2List s k (m + 1) A).regs k m } : St ℕ ℕ) =
      setRegs2List s k m (g.sem (listEnv s) (m :: β) ++ A) := by
  rw [eval_seq, loop_sub, Gen.comp_eval g (k + 2) _ _ _ (loop_regInv k bs β s h m A),
      listEnv_setRegs2List]
  simp only [setRegs2List]
  state_eq

theorem Gen.comp_cost : ∀ (g : Gen) (k : ℕ) (bs β : List ℕ) (s : St ℕ ℕ) (X : ℕ), RegInv k bs β s →
    g.Bd (listEnv s) X β → cost (g.comp k bs) s ≤ g.A * (X + 1) ^ g.D
  | .nil, k, bs, β, s, X, h, hb => by
      simp only [Gen.comp, cost, Gen.A, Gen.D, pow_one]
      omega
  | .push a, k, bs, β, s, X, h, hb => by
      have ca := Ex.comp_cost a k bs β s X h hb
      have va := Ex.sem_le a _ X β hb
      have ea := Ex.comp_eval a k bs β s h
      simp only [Gen.comp, cost_seq, Gen.A, Gen.D]
      rw [ea]
      simp only [cost, eval]
      simp
      have p1 := pow_le_pow_of_le (X + 1) (by omega) (show a.D ≤ a.D + 1 by omega)
      have p2 := pow_le_pow_of_le (X + 1) (by omega) (show 1 ≤ a.D + 1 by omega)
      have q1 := Nat.mul_le_mul_left a.A p1
      have e : (a.A + 10) * (X + 1) ^ (a.D + 1) =
          a.A * (X + 1) ^ (a.D + 1) + 10 * (X + 1) ^ (a.D + 1) := by ring
      simp only [pow_one] at p2
      omega
  | .app g g', k, bs, β, s, X, h, hb => by
      obtain ⟨hg, hg'⟩ := hb
      have c2 := Gen.comp_cost g' k bs β s X h hg'
      have e2 := Gen.comp_eval g' k bs β s h
      have h1 := h.list1 (g'.sem (listEnv s) β ++ s.lists 1)
      rw [← e2] at h1
      have hL : listEnv (eval (g'.comp k bs) s) = listEnv s := by rw [e2, listEnv_upd1]
      have c1 := Gen.comp_cost g k bs β _ X h1 (by rw [hL]; exact hg)
      simp only [Gen.comp, cost_seq, Gen.A, Gen.D]
      have p1 := pow_le_pow_of_le (X + 1) (by omega) (show g.D ≤ g.D + g'.D by omega)
      have p2 := pow_le_pow_of_le (X + 1) (by omega) (show g'.D ≤ g.D + g'.D by omega)
      have q1 := Nat.mul_le_mul_left g.A p1
      have q2 := Nat.mul_le_mul_left g'.A p2
      have e : (g.A + g'.A) * (X + 1) ^ (g.D + g'.D) =
          g.A * (X + 1) ^ (g.D + g'.D) + g'.A * (X + 1) ^ (g.D + g'.D) := by ring
      omega
  | .loop n g, k, bs, β, s, X, h, hb => by
      obtain ⟨hn, hg⟩ := hb
      have cn := Ex.comp_cost n k bs β s X h hn
      have vn := Ex.sem_le n _ X β hn
      have en := Ex.comp_eval n k bs β s h
      have hk1 := h.zero (k + 1) (by omega)
      set N := n.sem (listEnv s) β with hN
      set B := g.A * (X + 1) ^ g.D + 1 with hB
      have hrep : ∀ m x, (∃ A, x = setRegs2List s k (m + 1) A ∧ m + 1 ≤ N) →
          (∃ A, eval (.seq (.subC (k + 1) 1) (g.comp (k + 2) ((k + 1) :: bs)))
            { x with regs := Function.update x.regs k m } = setRegs2List s k m A ∧ m ≤ N) ∧
          cost (.seq (.subC (k + 1) 1) (g.comp (k + 2) ((k + 1) :: bs)))
            { x with regs := Function.update x.regs k m } ≤ B := by
        rintro m x ⟨A, rfl, hm⟩
        refine ⟨⟨_, loop_body_eval g k bs β s h m A, by omega⟩, ?_⟩
        have cg := Gen.comp_cost g (k + 2) _ _ _ X (loop_regInv k bs β s h m A)
          (by rw [listEnv_setRegs2List]; exact hg m (by omega))
        rw [cost_seq, loop_sub]
        simp only [cost]
        omega
      have crep := repCost_le (eval (.seq (.subC (k + 1) 1) (g.comp (k + 2) ((k + 1) :: bs))))
        (cost (.seq (.subC (k + 1) 1) (g.comp (k + 2) ((k + 1) :: bs)))) k
        (fun m x => ∃ A, x = setRegs2List s k m A ∧ m ≤ N) B
        (fun m x hx => hrep m x hx) N (setRegs2List s k N (s.lists 1)) ⟨_, rfl, le_rfl⟩
      have e0 : eval (mov (k + 1) k) (eval (n.comp k bs) s) = setRegs2List s k N (s.lists 1) := by
        rw [en, eval_mov (by omega)]
        simp only [setRegs2List]
        state_eq
      have cm : cost (mov (k + 1) k) (eval (n.comp k bs) s) ≤ 4 * X + 3 := by
        rw [en, cost_mov_eq (by omega)]
        simp [hk1]
        omega
      simp only [Gen.comp, cost_seq]
      rw [e0, cost_rep]
      have e1 : (setRegs2List s k N (s.lists 1)).regs k = N := by simp [setRegs2List]
      rw [e1]
      simp only [Gen.A, Gen.D]
      have p1 := pow_le_pow_of_le (X + 1) (by omega) (show n.D ≤ n.D + g.D + 2 by omega)
      have p3 := pow_le_pow_of_le (X + 1) (by omega) (show g.D + 1 ≤ n.D + g.D + 2 by omega)
      have p4 := pow_le_pow_of_le (X + 1) (by omega) (show 1 ≤ n.D + g.D + 2 by omega)
      have q1 := Nat.mul_le_mul_left n.A p1
      have q3 := Nat.mul_le_mul_left g.A p3
      have hNB : N * (B + 1) ≤ (X + 1) * (B + 1) := Nat.mul_le_mul_right _ (by omega)
      have e2 : (X + 1) * (B + 1) = g.A * (X + 1) ^ (g.D + 1) + 2 * (X + 1) := by
        rw [hB]
        ring
      have e : (n.A + g.A + 20) * (X + 1) ^ (n.D + g.D + 2) =
          n.A * (X + 1) ^ (n.D + g.D + 2) + g.A * (X + 1) ^ (n.D + g.D + 2) +
          20 * (X + 1) ^ (n.D + g.D + 2) := by ring
      simp only [pow_one] at p4
      omega
  | .ifz c g g', k, bs, β, s, X, h, hb => by
      obtain ⟨hc, hab⟩ := hb
      have cc := Ex.comp_cost c k bs β s X h hc
      have vc := Ex.sem_le c _ X β hc
      have hk := h.zero k le_rfl
      simp only [Gen.comp, cost_seq, Ex.comp_eval c k bs β s h, cost_ifZ, Function.update_self]
      simp only [Gen.A, Gen.D]
      have p1 := pow_le_pow_of_le (X + 1) (by omega) (show c.D ≤ c.D + g.D + g'.D + 1 by omega)
      have p2 := pow_le_pow_of_le (X + 1) (by omega) (show g.D ≤ c.D + g.D + g'.D + 1 by omega)
      have p3 := pow_le_pow_of_le (X + 1) (by omega) (show g'.D ≤ c.D + g.D + g'.D + 1 by omega)
      have p4 := pow_le_pow_of_le (X + 1) (by omega) (show 1 ≤ c.D + g.D + g'.D + 1 by omega)
      have q1 := Nat.mul_le_mul_left c.A p1
      have q2 := Nat.mul_le_mul_left g.A p2
      have q3 := Nat.mul_le_mul_left g'.A p3
      have e : (c.A + g.A + g'.A + 4) * (X + 1) ^ (c.D + g.D + g'.D + 1) =
          c.A * (X + 1) ^ (c.D + g.D + g'.D + 1) + g.A * (X + 1) ^ (c.D + g.D + g'.D + 1) +
          g'.A * (X + 1) ^ (c.D + g.D + g'.D + 1) + 4 * (X + 1) ^ (c.D + g.D + g'.D + 1) := by
        ring
      simp only [pow_one] at p4
      by_cases h0 : c.sem (listEnv s) β = 0
      · rw [ite_eq_left h0] at hab
        have es : ({ s with regs := Function.update s.regs k (c.sem (listEnv s) β) } : St ℕ ℕ) =
            s := by
          state_eq
        rw [ite_eq_left h0, es]
        have ca := Gen.comp_cost g k bs β s X h hab
        omega
      · rw [ite_eq_right h0] at hab
        have es : eval (.clr k) ({ s with regs := Function.update s.regs k (c.sem (listEnv s) β) } :
            St ℕ ℕ) = s := by
          simp only [eval]
          state_eq
        rw [ite_eq_right h0, es]
        have cb := Gen.comp_cost g' k bs β s X h hab
        simp only [cost, Function.update_self]
        omega
  | .lett a g, k, bs, β, s, X, h, hb => by
      obtain ⟨ha, hg⟩ := hb
      have ca := Ex.comp_cost a k bs β s X h ha
      have va := Ex.sem_le a _ X β ha
      have ea := Ex.comp_eval a k bs β s h
      have hk := h.zero k le_rfl
      have hfa : List.Forall₂ (fun r v => r < k + 1 ∧
          ({ s with regs := Function.update s.regs k (a.sem (listEnv s) β) } : St ℕ ℕ).regs r = v)
          [k] [a.sem (listEnv s) β] := .cons ⟨by omega, by simp⟩ .nil
      have hy : RegInv (k + 1) (k :: bs) (a.sem (listEnv s) β :: β)
          { s with regs := Function.update s.regs k (a.sem (listEnv s) β) } := by
        refine h.ext (k' := k + 1)
          (s' := { s with regs := Function.update s.regs k (a.sem (listEnv s) β) }) (by omega)
          (fun r hr => ?_) (fun j hj => ?_) h.2.2 [k] [a.sem (listEnv s) β] hfa
        · simp only [Function.update_apply]
          rw [ite_eq_right (by omega)]
        · simp only [Function.update_apply]
          rw [ite_eq_right (by omega)]
          exact h.zero j (by omega)
      have cg := Gen.comp_cost g (k + 1) (k :: bs) _ _ X hy (by rw [listEnv_regs]; exact hg)
      have eg := Gen.comp_eval g (k + 1) (k :: bs) _ _ hy
      simp only [Gen.comp, cost_seq, Gen.A, Gen.D]
      rw [ea, eg]
      simp only [cost]
      simp
      have p1 := pow_le_pow_of_le (X + 1) (by omega) (show a.D ≤ a.D + g.D + 1 by omega)
      have p2 := pow_le_pow_of_le (X + 1) (by omega) (show g.D ≤ a.D + g.D + 1 by omega)
      have p4 := pow_le_pow_of_le (X + 1) (by omega) (show 1 ≤ a.D + g.D + 1 by omega)
      have q1 := Nat.mul_le_mul_left a.A p1
      have q2 := Nat.mul_le_mul_left g.A p2
      have e : (a.A + g.A + 4) * (X + 1) ^ (a.D + g.D + 1) =
          a.A * (X + 1) ^ (a.D + g.D + 1) + g.A * (X + 1) ^ (a.D + g.D + 1) +
          4 * (X + 1) ^ (a.D + g.D + 1) := by ring
      simp only [pow_one] at p4
      omega

end B0015.Poly
