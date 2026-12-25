module

public import B0015.Machines.Reg

@[expose] public section

namespace B0015.Poly

open Turing B0015.Statements

theorem foldl_parseStep_bound : ∀ (bs : List Bool) (L : List ℕ) (k M : ℕ),
    (∀ n ∈ L, n ≤ M) → k + bs.length ≤ M →
      (∀ n ∈ (bs.foldl parseStep (L, k)).1, n ≤ M) ∧ (bs.foldl parseStep (L, k)).2 ≤ M ∧
        (bs.foldl parseStep (L, k)).1.length ≤ L.length + bs.length
  | [], L, k, M, hL, hk => ⟨hL, by simpa using hk, by simp⟩
  | false :: bs, L, k, M, hL, hk => by
      have e : (false :: bs).foldl parseStep (L, k) = bs.foldl parseStep (k :: L, 0) := rfl
      have hk' : k + 1 + bs.length ≤ M := by simpa [Nat.add_assoc, Nat.add_comm 1] using hk
      have h := foldl_parseStep_bound bs (k :: L) 0 M
        (by
          intro n hn
          rcases List.mem_cons.1 hn with rfl | hn
          · omega
          · exact hL n hn)
        (by omega)
      rw [e]
      refine ⟨h.1, h.2.1, ?_⟩
      have h3 := h.2.2
      simp only [List.length_cons] at h3 ⊢
      omega
  | true :: bs, L, k, M, hL, hk => by
      have e : (true :: bs).foldl parseStep (L, k) = bs.foldl parseStep (L, k + 1) := rfl
      have hk' : k + 1 + bs.length ≤ M := by simpa [Nat.add_assoc, Nat.add_comm 1] using hk
      have h := foldl_parseStep_bound bs L (k + 1) M hL hk'
      rw [e]
      refine ⟨h.1, h.2.1, ?_⟩
      have h3 := h.2.2
      simp only [List.length_cons]
      omega

theorem getLastD_le {M : ℕ} : ∀ (l : List ℕ) (d : ℕ), d ≤ M → (∀ n ∈ l, n ≤ M) →
    l.getLastD d ≤ M
  | [], _, hd, _ => hd
  | n :: l, _, _, hl => by
      rw [List.getLastD_cons]
      exact getLastD_le l n (hl n (by simp)) (fun m hm => hl m (by simp [hm]))

namespace Cmd

variable {R Q : Type} [DecidableEq R] [DecidableEq Q]

theorem bitCost_loader_le (t : Q) (a : R) : ∀ (bs : List Bool) (s : St R Q),
    bitCost (eval (.seq (.push t a) (.clr a))) (eval (.addC a 1))
        (cost (.seq (.push t a) (.clr a))) (cost (.addC a 1)) bs s ≤
      bs.length * (6 * (s.regs a + bs.length) + 6) + 1
  | [], s => by simp [bitCost]
  | false :: bs, s => by
      have h := bitCost_loader_le t a bs (eval (.seq (.push t a) (.clr a)) { s with inp := bs })
      have e1 : (eval (.seq (.push t a) (.clr a)) { s with inp := bs } : St R Q).regs a = 0 := by
        simp [eval]
      have e2 : cost (.seq (.push t a) (.clr a)) ({ s with inp := bs } : St R Q) =
          1 + (4 * s.regs a + 2) + (2 * s.regs a + 1) := rfl
      rw [e1] at h
      simp only [bitCost, Bool.false_eq_true, ↓reduceIte, e2, List.length_cons]
      nlinarith [Nat.zero_le (s.regs a * bs.length)]
  | true :: bs, s => by
      have h := bitCost_loader_le t a bs (eval (.addC a 1) { s with inp := bs })
      have e1 : (eval (.addC a 1) { s with inp := bs } : St R Q).regs a = s.regs a + 1 := by
        simp [eval]
      have e2 : cost (.addC a 1) ({ s with inp := bs } : St R Q) = 1 := rfl
      rw [e1] at h
      simp only [bitCost, ↓reduceIte, e2, List.length_cons]
      nlinarith [Nat.zero_le (s.regs a * bs.length)]

theorem eachCost_rev_le (q t : Q) (a : R) (M : ℕ) : ∀ (l : List ℕ) (s : St R Q),
    s.regs a ≤ M → (∀ n ∈ l, n ≤ M) →
      eachCost (eval (.push q a)) (cost (.push q a)) a t l s ≤ l.length * (8 * M + 6) + 1
  | [], s, _, _ => by simp [eachCost]
  | n :: ns, s, hs, hl => by
      have hn : n ≤ M := hl n (by simp)
      have h := eachCost_rev_le q t a M ns
        (eval (.push q a)
          { s with
            regs := Function.update s.regs a n
            lists := Function.update s.lists t ns })
        (by simp [eval, hn]) (fun m hm => hl m (by simp [hm]))
      have e2 : cost (.push q a)
          ({ s with
              regs := Function.update s.regs a n
              lists := Function.update s.lists t ns } : St R Q) = 1 + (4 * n + 2) := by
        simp [cost]
      simp only [eachCost, e2, List.length_cons]
      nlinarith

theorem cost_loader_le {q t : Q} (h : q ≠ t) (a : R) (s : St R Q) (ht : s.lists t = [])
    (ha : s.regs a = 0) : cost (loader q t a) s ≤ 16 * (s.inp.length + 1) ^ 2 := by
  set n := s.inp.length with hn
  have hb := bitCost_loader_le t a s.inp s
  rw [ha, ← hn] at hb
  obtain ⟨h1, h2, h3⟩ := foldl_parseStep_bound s.inp [] 0 n (by simp) (by simp [hn])
  set s₁ := bitSem (eval (.seq (.push t a) (.clr a))) (eval (.addC a 1)) s.inp s with hs₁
  have e1 := bitSem_loader (t := t) a s.inp s rfl
  rw [ht, ha] at e1
  have hl : s₁.lists t = (s.inp.foldl parseStep ([], 0)).1 := by
    rw [hs₁, e1]; simp
  have hr : s₁.regs a = (s.inp.foldl parseStep ([], 0)).2 := by
    rw [hs₁, e1]; simp
  have hc : cost (loader q t a) s =
      bitCost (eval (.seq (.push t a) (.clr a))) (eval (.addC a 1))
          (cost (.seq (.push t a) (.clr a))) (cost (.addC a 1)) s.inp s +
        (eachCost (eval (.push q a)) (cost (.push q a)) a t (s₁.lists t) s₁ +
          (2 * (eval (rev t q a) s₁).regs a + 1)) := rfl
  have hE := eachCost_rev_le q t a n (s₁.lists t) s₁ (by rw [hr]; exact h2)
    (by rw [hl]; exact h1)
  have hR : (eval (rev t q a) s₁).regs a ≤ n := by
    rw [eval_rev (Ne.symm h) a (s₁.lists t) s₁ rfl]
    simp only [Function.update_self]
    exact getLastD_le _ _ (by rw [hr]; exact h2) (by rw [hl]; exact h1)
  have hL : (s₁.lists t).length ≤ n := by
    rw [hl]; simpa using h3
  have hM : (s₁.lists t).length * (8 * n + 6) ≤ n * (8 * n + 6) := Nat.mul_le_mul_right _ hL
  rw [hc]
  nlinarith

def load (q : Q) (x : List Bool) : St R Q :=
  ⟨fun _ => 0, Function.update (fun _ => []) q (parse x), [], []⟩

def out (s : St R Q) : List Bool := s.outr.reverse

theorem eval_loader_init {q t : Q} (h : q ≠ t) (a : R) (x : List Bool) :
    eval (loader q t a) (init x) = load q x := by
  rw [eval_loader h a (init x) rfl rfl rfl]
  rfl

section Package

variable [Fintype R] [Fintype Q]

theorem progPoly (c : Cmd R Q) (hc : WF c) {q t : Q} (h : q ≠ t) (a : R)
    (f : List Bool → List Bool) (hf : ∀ x, out (eval c (load q x)) = f x) (P : Polynomial ℕ)
    (hP : ∀ x, cost c (load q x) + wrapCost (eval c (load q x)) ≤ P.eval x.length) :
    PolyTimeFun f := by
  refine prog_poly (.seq (loader q t a) c) ⟨WF_loader h a, hc⟩ f (fun x => ?_)
    (P + Polynomial.C 16 * (Polynomial.X + 1) ^ 2) (fun x => ?_)
  · show (eval c (eval (loader q t a) (init x))).outr.reverse = f x
    rw [eval_loader_init h a x]
    exact hf x
  · show cost (loader q t a) (init x) + cost c (eval (loader q t a) (init x)) +
        wrapCost (eval c (eval (loader q t a) (init x))) ≤ _
    rw [eval_loader_init h a x]
    have h1 := cost_loader_le h a (init x : St R Q) rfl rfl
    have h2 := hP x
    have e : (init x : St R Q).inp.length = x.length := rfl
    rw [e] at h1
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one]
    linarith

end Package

end Cmd

end B0015.Poly
