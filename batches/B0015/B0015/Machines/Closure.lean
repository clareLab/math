module

public import B0015.Machines.RegCompile
public import B0015.Machines.Cat

@[expose] public section

namespace B0015.Poly

open Turing B0015.Statements

def decodeNats (w : Word) : List ℕ := parse w

theorem decodeNats_encNats (l : List ℕ) : decodeNats (encNats l) = l := parse_encNats l

theorem length_encNats_snoc (l : List ℕ) (k : ℕ) :
    (encNats (l ++ [k])).length = (encNats l).length + k + 1 := by
  rw [encNats_append]
  simp [encNats, Nat.add_assoc]

theorem foldl_parseStep_len : ∀ (bs : List Bool) (L : List ℕ) (k : ℕ),
    (encNats (bs.foldl parseStep (L, k)).1.reverse).length + (bs.foldl parseStep (L, k)).2 =
      (encNats L.reverse).length + k + bs.length
  | [], L, k => by simp
  | false :: bs, L, k => by
      have e : (false :: bs).foldl parseStep (L, k) = bs.foldl parseStep (k :: L, 0) := rfl
      rw [e, foldl_parseStep_len bs (k :: L) 0, List.reverse_cons, length_encNats_snoc]
      simp only [List.length_cons]
      omega
  | true :: bs, L, k => by
      have e : (true :: bs).foldl parseStep (L, k) = bs.foldl parseStep (L, k + 1) := rfl
      rw [e, foldl_parseStep_len bs L (k + 1)]
      simp only [List.length_cons]
      omega

theorem length_encNats_decodeNats (w : Word) : (encNats (decodeNats w)).length ≤ w.length := by
  have h := foldl_parseStep_len w [] 0
  simp only [List.reverse_nil, encNats_nil, List.length_nil] at h
  unfold decodeNats parse
  omega

theorem length_encNats_bits : ∀ l : Word, (encNats (l.map bitNat)).length ≤ 2 * l.length
  | [] => by simp [encNats]
  | b :: l => by
      have ih := length_encNats_bits l
      have hb : bitNat b ≤ 1 := by cases b <;> simp [bitNat]
      rw [List.map_cons, encNats_cons]
      simp only [List.length_append, List.length_replicate, List.length_cons]
      omega

namespace Cmd

section Gen

variable {R Q : Type}

theorem bitCost_le (f₀ f₁ : St R Q → St R Q) (g₀ g₁ : St R Q → ℕ) (I : St R Q → Prop)
    (K : ℕ) (hinp : ∀ s bs, I s → I { s with inp := bs })
    (h₀ : ∀ s, I s → I (f₀ s) ∧ g₀ s ≤ K) (h₁ : ∀ s, I s → I (f₁ s) ∧ g₁ s ≤ K) :
    ∀ (bs : List Bool) (s : St R Q), I s → bitCost f₀ f₁ g₀ g₁ bs s ≤ bs.length * (K + 2) + 1
  | [], s, _ => by simp [bitCost]
  | b :: bs, s, hs => by
      have hs' := hinp s bs hs
      have e : (bs.length + 1) * (K + 2) = bs.length * (K + 2) + (K + 2) := by ring
      cases b
      · obtain ⟨hi, hg⟩ := h₀ _ hs'
        have ih := bitCost_le f₀ f₁ g₀ g₁ I K hinp h₀ h₁ bs _ hi
        simp only [bitCost, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega
      · obtain ⟨hi, hg⟩ := h₁ _ hs'
        have ih := bitCost_le f₀ f₁ g₀ g₁ I K hinp h₀ h₁ bs _ hi
        simp only [bitCost, ↓reduceIte, List.length_cons]
        omega

theorem bitSem_inp (f₀ f₁ : St R Q → St R Q)
    (hf : ∀ (b : Bool) s, ((if b then f₁ else f₀) s).inp = s.inp) :
    ∀ (bs : List Bool) (s : St R Q), s.inp = bs → (bitSem f₀ f₁ bs s).inp = []
  | [], s, hs => by simpa [bitSem] using hs
  | b :: bs, s, _ => by
      simp only [bitSem]
      exact bitSem_inp f₀ f₁ hf bs _ (by rw [hf b])

theorem bitSem_grow (f₀ f₁ : St R Q → St R Q)
    (hf : ∀ (b : Bool) s, ((if b then f₁ else f₀) s).outr.length ≤ s.outr.length + 1 ∧
      ∀ r, ((if b then f₁ else f₀) s).regs r ≤ s.regs r + 1) :
    ∀ (bs : List Bool) (s : St R Q), (bitSem f₀ f₁ bs s).outr.length ≤ s.outr.length + bs.length ∧
      ∀ r, (bitSem f₀ f₁ bs s).regs r ≤ s.regs r + bs.length
  | [], s => by simp [bitSem]
  | b :: bs, s => by
      simp only [bitSem, List.length_cons]
      obtain ⟨ih1, ih2⟩ := bitSem_grow f₀ f₁ hf bs ((if b then f₁ else f₀) { s with inp := bs })
      obtain ⟨h1, h2⟩ := hf b { s with inp := bs }
      refine ⟨by simp only at h1; omega, fun r => ?_⟩
      have := ih2 r
      have := h2 r
      simp only at this
      omega

theorem wrapCost_le [Fintype R] [Fintype Q] (s : St R Q) (M N : ℕ) (hM : ∀ r, s.regs r ≤ M)
    (hN : ∀ q, (encNats (s.lists q)).length ≤ N) :
    wrapCost s ≤ 2 * s.inp.length + 2 * s.outr.length + Fintype.card R * (2 * M + 1) +
      Fintype.card Q * (2 * N + 1) + 3 := by
  unfold wrapCost
  have h1 : ((Finset.univ : Finset R).toList.map fun r => 2 * s.regs r + 1).sum ≤
      Fintype.card R * (2 * M + 1) := by
    have h := List.sum_le_length_nsmul ((Finset.univ : Finset R).toList.map
      fun r => 2 * s.regs r + 1) (2 * M + 1) (by
        intro y hy
        simp only [List.mem_map] at hy
        obtain ⟨r, -, rfl⟩ := hy
        have := hM r
        omega)
    simpa [Finset.length_toList, Finset.card_univ] using h
  have h2 : ((Finset.univ : Finset Q).toList.map
      fun q => 2 * (encNats (s.lists q)).length + 1).sum ≤ Fintype.card Q * (2 * N + 1) := by
    have h := List.sum_le_length_nsmul ((Finset.univ : Finset Q).toList.map
      fun q => 2 * (encNats (s.lists q)).length + 1) (2 * N + 1) (by
        intro y hy
        simp only [List.mem_map] at hy
        obtain ⟨q, -, rfl⟩ := hy
        have := hN q
        omega)
    simpa [Finset.length_toList, Finset.card_univ] using h
  omega

end Gen

section Fin

variable {R Q : Type} [DecidableEq R] [DecidableEq Q] [Fintype R] [Fintype Q]

def progOut (c : Cmd R Q) (x : List Bool) : List Bool := (eval c (init x)).outr.reverse

theorem progOut_poly (c : Cmd R Q) (hc : WF c) (P : Polynomial ℕ)
    (hP : ∀ x, cost c (init x) + wrapCost (eval c (init x)) ≤ P.eval x.length) :
    PolyTimeFun (progOut c) :=
  prog_poly c hc (progOut c) (fun _ => rfl) P hP

end Fin

end Cmd

theorem polyOfNats {R Q : Type} [DecidableEq R] [DecidableEq Q] [Fintype R] [Fintype Q]
    (c : Cmd R Q) (hc : Cmd.WF c) {q t : Q} (h : q ≠ t) (a : R) (g : List ℕ → List ℕ)
    (hg : ∀ l, Cmd.out (Cmd.eval c (Cmd.load q (encNats l) : St R Q)) = encNats (g l))
    (P : Polynomial ℕ)
    (hP : ∀ l, Cmd.cost c (Cmd.load q (encNats l) : St R Q) +
      Cmd.wrapCost (Cmd.eval c (Cmd.load q (encNats l) : St R Q)) ≤ P.eval (encNats l).length) :
    PolyTimeFun (fun w => encNats (g (decodeNats w))) := by
  have hl : ∀ x : Word, (Cmd.load q x : St R Q) = Cmd.load q (encNats (decodeNats x)) := by
    intro x
    simp only [Cmd.load, decodeNats, parse_encNats]
  refine Cmd.progPoly c hc h a _ (fun x => ?_) P (fun x => ?_)
  · rw [hl x, hg]
  · rw [hl x]
    exact le_trans (hP _) (Comp.eval_mono_nat P (length_encNats_decodeNats x))

theorem polyNats_comp {g₁ g₂ : List ℕ → List ℕ}
    (h₁ : PolyTimeFun (fun w => encNats (g₁ (decodeNats w))))
    (h₂ : PolyTimeFun (fun w => encNats (g₂ (decodeNats w)))) :
    PolyTimeFun (fun w => encNats (g₂ (g₁ (decodeNats w)))) := by
  have e : (fun w => encNats (g₂ (g₁ (decodeNats w)))) =
      (fun w => encNats (g₂ (decodeNats w))) ∘ (fun w => encNats (g₁ (decodeNats w))) := by
    funext w
    simp only [Function.comp_apply, decodeNats_encNats]
  rw [e]
  exact polyTimeFun_comp h₁ h₂

theorem polyNats_append {g₁ g₂ : List ℕ → List ℕ}
    (h₁ : PolyTimeFun (fun w => encNats (g₁ (decodeNats w))))
    (h₂ : PolyTimeFun (fun w => encNats (g₂ (decodeNats w)))) :
    PolyTimeFun (fun w => encNats (g₁ (decodeNats w) ++ g₂ (decodeNats w))) := by
  have e : (fun w => encNats (g₁ (decodeNats w) ++ g₂ (decodeNats w))) =
      (fun w => encNats (g₁ (decodeNats w)) ++ encNats (g₂ (decodeNats w))) := by
    funext w
    rw [encNats_append]
  rw [e]
  exact polyTimeFun_append h₁ h₂

theorem polyTimeFun_const (y : Word) : PolyTimeFun (fun _ => y) := by
  have h := Cmd.progOut_poly (R := Unit) (Q := Unit) (.emit y) trivial
    (Polynomial.C (2 * y.length + 7) + Polynomial.C 2 * Polynomial.X) (fun x => by
      have hw := Cmd.wrapCost_le (Cmd.eval (.emit y) (Cmd.init x : St Unit Unit)) 0 0
        (fun _ => le_refl _) (fun _ => by simp [Cmd.eval, Cmd.init, encNats])
      have i : (Cmd.eval (.emit y) (Cmd.init x : St Unit Unit)).inp = x := rfl
      have o : (Cmd.eval (.emit y) (Cmd.init x : St Unit Unit)).outr = y.reverse := by
        simp [Cmd.eval, Cmd.init]
      rw [i, o] at hw
      simp only [List.length_reverse, Fintype.card_unit] at hw
      simp only [Cmd.cost, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_X]
      omega)
  have e : Cmd.progOut (R := Unit) (Q := Unit) (.emit y) = fun _ => y := by
    funext x
    simp [Cmd.progOut, Cmd.eval, Cmd.init]
  rwa [e] at h

def dbl : Word → Word
  | [] => []
  | b :: bs => true :: b :: dbl bs

section Tag

variable (h : Word → Word)

def tagOut (p : Word) : Word := true :: (dbl (h p) ++ [false])

def tree : ℕ → Word → Cmd Bool Unit
  | 0, _ => .emit [false]
  | k + 1, p => .ifNil ()
      (.emit (tagOut h p))
      (.seq (.pop false ()) (.ifZ false (tree k (false :: p)) (tree k (true :: p))))

def treeOut : ℕ → Word → Word → Word
  | 0, _, _ => [false]
  | _ + 1, p, [] => tagOut h p
  | k + 1, p, b :: l => treeOut k (b :: p) l

def treeMax : ℕ → Word → ℕ
  | 0, _ => 1
  | k + 1, p => max (tagOut h p).length (max (treeMax k (false :: p)) (treeMax k (true :: p)))

theorem treeOut_eq : ∀ (k : ℕ) (p l : Word),
    treeOut h k p l = if l.length < k then tagOut h (l.reverse ++ p) else [false]
  | 0, p, l => by simp [treeOut]
  | k + 1, p, [] => by simp [treeOut]
  | k + 1, p, b :: l => by
      rw [treeOut, treeOut_eq k (b :: p) l]
      simp

theorem treeOut_len : ∀ (k : ℕ) (p l : Word), (treeOut h k p l).length ≤ treeMax h k p
  | 0, p, l => by simp [treeOut, treeMax]
  | k + 1, p, [] => by simp [treeOut, treeMax]
  | k + 1, p, b :: l => by
      have ih := treeOut_len k (b :: p) l
      rw [treeOut, treeMax]
      cases b
      · exact le_trans ih (le_trans (le_max_left _ _) (le_max_right _ _))
      · exact le_trans ih (le_trans (le_max_right _ _) (le_max_right _ _))

theorem WF_tree : ∀ (k : ℕ) (p : Word), Cmd.WF (tree h k p)
  | 0, _ => trivial
  | k + 1, _ => ⟨trivial, trivial, WF_tree k _, WF_tree k _⟩

theorem not_rdInp_tree : ∀ (k : ℕ) (p : Word), ¬ Cmd.rdInp (tree h k p)
  | 0, _ => fun h => h
  | k + 1, p => by
      have h1 := not_rdInp_tree k (false :: p)
      have h2 := not_rdInp_tree k (true :: p)
      simp only [tree, Cmd.rdInp, not_or]
      exact ⟨fun h => h, fun h => h, h1, h2⟩

theorem tree_eval : ∀ (k : ℕ) (p l : Word) (s : St Bool Unit), s.lists () = l.map bitNat →
    s.regs false ≤ 1 →
      (Cmd.eval (tree h k p) s).outr = (treeOut h k p l).reverse ++ s.outr ∧
      (Cmd.eval (tree h k p) s).inp = s.inp ∧
      (Cmd.eval (tree h k p) s).regs false ≤ 1 ∧
      (Cmd.eval (tree h k p) s).regs true = s.regs true ∧
      (∃ l' : Word, (Cmd.eval (tree h k p) s).lists () = l'.map bitNat ∧
        l'.length ≤ l.length) ∧
      Cmd.cost (tree h k p) s ≤ 10 * k + 2
  | 0, p, l, s, hl, hr => by
      refine ⟨by simp [tree, treeOut, Cmd.eval], rfl, hr, rfl, ⟨l, hl, le_refl _⟩, ?_⟩
      simp [tree, Cmd.cost]
  | k + 1, p, [], s, hl, hr => by
      have hn : s.lists () = [] := by simpa using hl
      have e : Cmd.eval (tree h (k + 1) p) s = Cmd.eval (.emit (tagOut h p)) s := by
        simp [tree, Cmd.eval, hn]
      rw [e]
      refine ⟨by simp [treeOut, Cmd.eval], rfl, hr, rfl, ⟨[], by simp [Cmd.eval, hn], le_refl _⟩,
        ?_⟩
      simp [tree, Cmd.cost, hn]
  | k + 1, p, b :: l, s, hl, hr => by
      have hne : s.lists () ≠ [] := by simp [hl]
      have hb : bitNat b ≤ 1 := by cases b <;> simp [bitNat]
      set s₁ : St Bool Unit :=
        { s with
          regs := Function.update s.regs false (bitNat b)
          lists := Function.update s.lists () (l.map bitNat) } with hs₁
      have e1 : Cmd.eval (.pop false ()) s = s₁ := by
        simp [Cmd.eval, hl, hs₁]
      have e2 : Cmd.eval (tree h (k + 1) p) s = Cmd.eval (tree h k (b :: p)) s₁ := by
        show (if s.lists () = [] then _ else _) = _
        simp only [hne, ↓reduceIte]
        show Cmd.eval (.ifZ false _ _) (Cmd.eval (.pop false ()) s) = _
        rw [e1]
        cases b <;> simp [Cmd.eval, hs₁, bitNat]
      have c2 : Cmd.cost (tree h (k + 1) p) s =
          Cmd.cost (.pop false ()) s + Cmd.cost (tree h k (b :: p)) s₁ + 1 + 1 := by
        show (if s.lists () = [] then _ else _) + 1 = _
        simp only [hne, ↓reduceIte]
        show Cmd.cost (.pop false ()) s + Cmd.cost (.ifZ false _ _) (Cmd.eval (.pop false ()) s) +
          1 = _
        rw [e1]
        cases b <;> simp [Cmd.cost, hs₁, bitNat] <;> omega
      have c1 : Cmd.cost (.pop false ()) s = 2 * s.regs false + 1 + (2 * bitNat b + 1) := by
        simp [Cmd.cost, hl]
      obtain ⟨i1, i2, i3, i4, ⟨l', i5, i6⟩, i7⟩ :=
        tree_eval k (b :: p) l s₁ (by simp [hs₁]) (by simp [hs₁, hb])
      rw [e2]
      refine ⟨?_, ?_, i3, ?_, ⟨l', i5, ?_⟩, ?_⟩
      · rw [i1, treeOut]
      · rw [i2]
      · rw [i4]; simp [hs₁]
      · simp only [List.length_cons]; omega
      · rw [c2, c1]; omega

def tagProg (L₀ : ℕ) : Cmd Bool Unit :=
  .seq (.addC true 1) (.seq (.eachBit (.push () false) (.push () true)) (tree h L₀ []))

def tagFun (L₀ : ℕ) (x : Word) : Word := if L₀ ≤ x.length then [false] else tagOut h x

theorem tag_loop : ∀ (bs : Word) (s : St Bool Unit), s.inp = bs → s.regs false = 0 →
    s.regs true = 1 →
      (Cmd.bitSem (Cmd.eval (.push () false)) (Cmd.eval (.push () true)) bs s).inp = [] ∧
      (Cmd.bitSem (Cmd.eval (.push () false)) (Cmd.eval (.push () true)) bs s).outr = s.outr ∧
      (Cmd.bitSem (Cmd.eval (.push () false)) (Cmd.eval (.push () true)) bs s).regs = s.regs ∧
      (Cmd.bitSem (Cmd.eval (.push () false)) (Cmd.eval (.push () true)) bs s).lists () =
        (bs.map bitNat).reverse ++ s.lists ()
  | [], s, hi, _, _ => by simpa [Cmd.bitSem] using hi
  | b :: bs, s, _, h0, h1 => by
      have e : (if b then Cmd.eval (.push () true) else Cmd.eval (.push () false))
          ({ s with inp := bs } : St Bool Unit) =
          { s with inp := bs, lists := Function.update s.lists () (bitNat b :: s.lists ()) } := by
        cases b <;> simp [Cmd.eval, bitNat, h0, h1]
      obtain ⟨i1, i2, i3, i4⟩ := tag_loop bs
        { s with inp := bs, lists := Function.update s.lists () (bitNat b :: s.lists ()) }
        rfl h0 h1
      simp only [Cmd.bitSem, e]
      refine ⟨i1, i2, i3, ?_⟩
      rw [i4]
      simp

theorem tag_facts (L₀ : ℕ) (x : Word) :
    (Cmd.eval (tagProg h L₀) (Cmd.init x)).outr.reverse = tagFun h L₀ x ∧
      Cmd.cost (tagProg h L₀) (Cmd.init x) + Cmd.wrapCost (Cmd.eval (tagProg h L₀) (Cmd.init x)) ≤
        20 + 10 * L₀ + 2 * treeMax h L₀ [] + 20 * x.length := by
  set s₁ : St Bool Unit := Cmd.eval (.addC true 1) (Cmd.init x) with hs₁
  have r0 : s₁.regs false = 0 := by simp [hs₁, Cmd.eval, Cmd.init]
  have r1 : s₁.regs true = 1 := by simp [hs₁, Cmd.eval, Cmd.init]
  have r3 : s₁.lists () = [] := rfl
  set s₂ : St Bool Unit :=
    Cmd.bitSem (Cmd.eval (.push () false)) (Cmd.eval (.push () true)) x s₁ with hs₂
  have j : s₂.inp = [] ∧ s₂.outr = [] ∧ s₂.regs = s₁.regs ∧
      s₂.lists () = (x.map bitNat).reverse ++ s₁.lists () := tag_loop x s₁ rfl r0 r1
  obtain ⟨j1, j2, j3, j4⟩ := j
  rw [r3, List.append_nil, ← List.map_reverse] at j4
  obtain ⟨k1, k2, k3, k4, ⟨l', k5, k6⟩, k7⟩ :=
    tree_eval h L₀ [] x.reverse s₂ j4 (by rw [j3, r0]; omega)
  have ev : Cmd.eval (tagProg h L₀) (Cmd.init x) = Cmd.eval (tree h L₀ []) s₂ := rfl
  have co : Cmd.cost (tagProg h L₀) (Cmd.init x) =
      1 + (Cmd.bitCost (Cmd.eval (.push () false)) (Cmd.eval (.push () true))
        (Cmd.cost (.push () false)) (Cmd.cost (.push () true)) x s₁ +
        Cmd.cost (tree h L₀ []) s₂) := rfl
  refine ⟨?_, ?_⟩
  · rw [ev, k1, j2, List.append_nil, List.reverse_reverse, treeOut_eq, tagFun]
    simp only [List.length_reverse, List.reverse_reverse, List.append_nil]
    by_cases hx : L₀ ≤ x.length
    · have hx' : ¬ x.length < L₀ := by omega
      simp only [hx, hx', ↓reduceIte]
    · have hx' : x.length < L₀ := by omega
      simp only [hx, hx', ↓reduceIte]
  · have hb : Cmd.bitCost (Cmd.eval (.push () false)) (Cmd.eval (.push () true))
        (Cmd.cost (.push () false)) (Cmd.cost (.push () true)) x s₁ ≤ x.length * 9 + 1 :=
      Cmd.bitCost_le (Cmd.eval (.push () false)) (Cmd.eval (.push () true))
        (Cmd.cost (.push () false)) (Cmd.cost (.push () true))
        (fun s : St Bool Unit => s.regs false = 0 ∧ s.regs true = 1) 7
        (fun s bs hs => hs)
        (fun s hs => ⟨hs, by simp [Cmd.cost, hs.1]⟩)
        (fun s hs => ⟨hs, by simp [Cmd.cost, hs.2]⟩) x s₁ ⟨r0, r1⟩
    have hw := Cmd.wrapCost_le (Cmd.eval (tree h L₀ []) s₂) 1 (2 * x.length)
      (fun r => by
        cases r
        · exact k3
        · simp [k4, j3, r1])
      (fun q => by
        cases q
        rw [k5]
        exact le_trans (length_encNats_bits l') (Nat.mul_le_mul_left 2 (by simpa using k6)))
    have ho := treeOut_len h L₀ [] x.reverse
    rw [k1, k2, j1, j2] at hw
    simp only [List.length_nil, List.append_nil, List.length_reverse, Fintype.card_bool,
      Fintype.card_unit] at hw
    rw [co, ev]
    omega

theorem tag_poly (L₀ : ℕ) : PolyTimeFun (tagFun h L₀) := by
  have hc : Cmd.WF (tagProg h L₀) :=
    ⟨trivial, ⟨trivial, trivial, fun h => h, fun h => h⟩, WF_tree h L₀ []⟩
  have p := Cmd.progOut_poly (tagProg h L₀) hc
    (Polynomial.C (20 + 10 * L₀ + 2 * treeMax h L₀ []) + Polynomial.C 20 * Polynomial.X)
    (fun x => by
      have := (tag_facts h L₀ x).2
      simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
      omega)
  have e : Cmd.progOut (tagProg h L₀) = tagFun h L₀ := by
    funext x
    exact (tag_facts h L₀ x).1
  rwa [e] at p

end Tag

section Sel

def selStep (b : Bool) : Cmd (Fin 4) Unit :=
  .ifZ 0 (.seq (.addC 0 1) (if b then .emit [] else .addC 1 1))
    (.ifZ 1
      (.ifZ 2
        (.ifZ 3 (if b then .addC 3 1 else .addC 2 1) (.seq (.emit [b]) (.subC 3 1)))
        (.emit []))
      (.emit [b]))

def selProg : Cmd (Fin 4) Unit := .eachBit (selStep false) (selStep true)

def selFun : Word → Word := Cmd.progOut selProg

local notation "SEM" => Cmd.bitSem (Cmd.eval (selStep false)) (Cmd.eval (selStep true))

theorem sel_copy : ∀ (y : Word) (s : St (Fin 4) Unit), s.regs 0 = 1 → s.regs 1 = 1 →
    (SEM y s).outr = y.reverse ++ s.outr
  | [], s, _, _ => by simp [Cmd.bitSem]
  | b :: y, s, h0, h1 => by
      simp only [Cmd.bitSem]
      rw [sel_copy y _ (by cases b <;> simp [selStep, Cmd.eval, h0, h1])
        (by cases b <;> simp [selStep, Cmd.eval, h0, h1])]
      cases b <;> simp [selStep, Cmd.eval, h0, h1]

theorem sel_done : ∀ (y : Word) (s : St (Fin 4) Unit), s.regs 0 = 1 → s.regs 1 = 0 →
    s.regs 2 = 1 → (SEM y s).outr = s.outr
  | [], s, _, _, _ => by simp [Cmd.bitSem]
  | b :: y, s, h0, h1, h2 => by
      simp only [Cmd.bitSem]
      rw [sel_done y _ (by cases b <;> simp [selStep, Cmd.eval, h0, h1, h2])
        (by cases b <;> simp [selStep, Cmd.eval, h0, h1, h2])
        (by cases b <;> simp [selStep, Cmd.eval, h0, h1, h2])]
      cases b <;> simp [selStep, Cmd.eval, h0, h1, h2]

theorem sel_dec : ∀ (z y : Word) (s : St (Fin 4) Unit), s.regs 0 = 1 → s.regs 1 = 0 →
    s.regs 2 = 0 → s.regs 3 = 0 → (SEM (dbl z ++ false :: y) s).outr = z.reverse ++ s.outr
  | [], y, s, h0, h1, h2, h3 => by
      simp only [dbl, List.nil_append, Cmd.bitSem]
      rw [sel_done y _ (by simp [selStep, Cmd.eval, h0, h1, h2, h3])
        (by simp [selStep, Cmd.eval, h0, h1, h2, h3])
        (by simp [selStep, Cmd.eval, h0, h1, h2, h3])]
      simp [selStep, Cmd.eval, h0, h1, h2, h3]
  | b :: z, y, s, h0, h1, h2, h3 => by
      simp only [dbl, List.cons_append, Cmd.bitSem]
      rw [sel_dec z y _ (by cases b <;> simp [selStep, Cmd.eval, h0, h1, h2, h3])
        (by cases b <;> simp [selStep, Cmd.eval, h0, h1, h2, h3])
        (by cases b <;> simp [selStep, Cmd.eval, h0, h1, h2, h3])
        (by cases b <;> simp [selStep, Cmd.eval, h0, h1, h2, h3])]
      cases b <;> simp [selStep, Cmd.eval, h0, h1, h2, h3]

theorem selFun_copy (y : Word) : selFun (false :: y) = y := by
  show (SEM (false :: y) (Cmd.init (false :: y))).outr.reverse = y
  simp only [Cmd.bitSem]
  rw [sel_copy y _ (by simp [selStep, Cmd.eval, Cmd.init])
    (by simp [selStep, Cmd.eval, Cmd.init])]
  simp [selStep, Cmd.eval, Cmd.init]

theorem selFun_dec (z y : Word) : selFun (true :: (dbl z ++ false :: y)) = z := by
  show (SEM (true :: (dbl z ++ false :: y)) (Cmd.init (true :: (dbl z ++ false :: y)))).outr.reverse
    = z
  simp only [Cmd.bitSem]
  rw [sel_dec z y _ (by simp [selStep, Cmd.eval, Cmd.init]) (by simp [selStep, Cmd.eval, Cmd.init])
    (by simp [selStep, Cmd.eval, Cmd.init]) (by simp [selStep, Cmd.eval, Cmd.init])]
  simp [selStep, Cmd.eval, Cmd.init]

theorem selStep_bound (b : Bool) (s : St (Fin 4) Unit) :
    Cmd.cost (selStep b) s ≤ 6 ∧
      (Cmd.eval (selStep b) s).outr.length ≤ s.outr.length + 1 ∧
      ∀ r, (Cmd.eval (selStep b) s).regs r ≤ s.regs r + 1 := by
  refine ⟨?_, ?_, fun r => ?_⟩
  · cases b <;> simp only [selStep, Cmd.cost, Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;>
      omega
  · cases b <;> simp only [selStep, Cmd.eval, Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;>
      simp
  · cases b <;> simp only [selStep, Cmd.eval, Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;>
      simp only [Function.update_apply] <;> (try split_ifs) <;> (try subst_vars) <;> omega

theorem sel_poly : PolyTimeFun selFun := by
  have hc : Cmd.WF selProg := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [selStep, Cmd.WF, Cmd.rdInp]
  refine Cmd.progOut_poly selProg hc (Polynomial.C 10 + Polynomial.C 20 * Polynomial.X)
    (fun x => ?_)
  have hb : Cmd.bitCost (Cmd.eval (selStep false)) (Cmd.eval (selStep true))
      (Cmd.cost (selStep false)) (Cmd.cost (selStep true)) x (Cmd.init x) ≤ x.length * 8 + 1 :=
    Cmd.bitCost_le (Cmd.eval (selStep false)) (Cmd.eval (selStep true))
    (Cmd.cost (selStep false)) (Cmd.cost (selStep true)) (fun _ => True) 6
    (fun _ _ _ => trivial) (fun s _ => ⟨trivial, (selStep_bound false s).1⟩)
    (fun s _ => ⟨trivial, (selStep_bound true s).1⟩) x (Cmd.init x) trivial
  have hg := Cmd.bitSem_grow (Cmd.eval (selStep false)) (Cmd.eval (selStep true))
    (fun b s => by cases b <;> exact (selStep_bound _ s).2) x (Cmd.init x)
  have hi := Cmd.bitSem_inp (Cmd.eval (selStep false)) (Cmd.eval (selStep true))
    (fun b s => by cases b <;> exact Cmd.eval_inp _ (by simp [selStep, Cmd.rdInp]) s) x
    (Cmd.init x) rfl
  have hl : (SEM x (Cmd.init x)).lists () = [] := by
    have e := Cmd.eval_lists () selProg (by simp [selProg, selStep, Cmd.touchesL])
      (Cmd.init x)
    exact e
  have hw := Cmd.wrapCost_le (SEM x (Cmd.init x)) x.length 0
    (fun r => by have := hg.2 r; simpa [Cmd.init] using this)
    (fun q => by cases q; rw [hl]; simp [encNats])
  have h0 : (Cmd.init x : St (Fin 4) Unit).outr.length = 0 := rfl
  have ho := hg.1
  rw [h0, zero_add] at ho
  rw [hi] at hw
  simp only [List.length_nil, Fintype.card_fin, Fintype.card_unit] at hw
  show Cmd.bitCost _ _ _ _ x (Cmd.init x) + Cmd.wrapCost (SEM x (Cmd.init x)) ≤ _
  simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
  omega

end Sel

theorem polyTimeFun_patch {f g : Word → Word} (hf : PolyTimeFun f) (L₀ : ℕ)
    (hg : ∀ x, L₀ ≤ x.length → g x = f x) : PolyTimeFun g := by
  have h₁ := polyTimeFun_comp (polyTimeFun_append (tag_poly g L₀) hf) sel_poly
  have e : g = selFun ∘ (fun x => tagFun g L₀ x ++ f x) := by
    funext x
    simp only [Function.comp_apply, tagFun]
    by_cases hx : L₀ ≤ x.length
    · simp only [hx, ↓reduceIte]
      rw [hg x hx]
      exact (selFun_copy (f x)).symm
    · simp only [hx, ↓reduceIte]
      rw [tagOut, List.cons_append, List.append_assoc, List.singleton_append]
      exact (selFun_dec (g x) (f x)).symm
  rw [e]
  exact h₁

end B0015.Poly
