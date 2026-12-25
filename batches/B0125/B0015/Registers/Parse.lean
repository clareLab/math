module

public import B0015.Registers.Macro
public import B0015.Machines.Cat

@[expose] public section

namespace B0015.Poly

open B0015.Statements B0015

theorem sum_update_add {α : Type} [Fintype α] [DecidableEq α] (f : α → ℕ) (a : α) (v : ℕ) :
    ∑ x, Function.update f a v x + f a = ∑ x, f x + v := by
  have h1 := Finset.sum_update_of_mem (Finset.mem_univ a) f v
  have h2 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ a)
  rw [Finset.sdiff_singleton_eq_erase] at h1
  omega

theorem sum_lists_update {Q : Type} [Fintype Q] [DecidableEq Q] (L : Q → List ℕ) (q : Q)
    (l : List ℕ) :
    ∑ x, (encNats (Function.update L q l x)).length + (encNats (L q)).length =
      ∑ x, (encNats (L x)).length + (encNats l).length := by
  have e : ∑ x, (encNats (Function.update L q l x)).length =
      ∑ x, Function.update (fun y => (encNats (L y)).length) q (encNats l).length x :=
    Finset.sum_congr rfl (fun x _ => by by_cases h : x = q <;> simp [h])
  rw [e]
  exact sum_update_add (fun y => (encNats (L y)).length) q (encNats l).length

theorem encNats_cons_length (n : ℕ) (l : List ℕ) :
    (encNats (n :: l)).length = n + 1 + (encNats l).length := by
  rw [encNats_cons]
  simp only [u, List.length_append, List.length_replicate, List.length_cons]
  omega

theorem headD_add_encNats_tail (l : List ℕ) :
    l.headD 0 + (encNats l.tail).length ≤ (encNats l).length := by
  cases l with
  | nil => simp [encNats_nil]
  | cons n l =>
      rw [encNats_cons_length]
      simp only [List.headD_cons, List.tail_cons]
      omega

theorem encNats_tail_le (l : List ℕ) : (encNats l.tail).length ≤ (encNats l).length := by
  have := headD_add_encNats_tail l
  omega

theorem headD_le_encNats (l : List ℕ) : l.headD 0 ≤ (encNats l).length := by
  have := headD_add_encNats_tail l
  omega

theorem encNats_snoc_length (l : List ℕ) (k : ℕ) :
    (encNats (l ++ [k])).length = (encNats l).length + k + 1 := by
  rw [encNats_append, List.length_append, encNats_cons_length, encNats_nil]
  simp only [List.length_nil]
  omega

theorem parse_fold_length : ∀ (bs : List Bool) (L : List ℕ) (k : ℕ),
    (encNats (bs.foldl parseStep (L, k)).1.reverse).length + (bs.foldl parseStep (L, k)).2 =
      (encNats L.reverse).length + k + bs.length
  | [], L, k => by simp
  | false :: bs, L, k => by
      have e : (false :: bs).foldl parseStep (L, k) = bs.foldl parseStep (k :: L, 0) := rfl
      rw [e, parse_fold_length bs (k :: L) 0, List.reverse_cons, encNats_snoc_length]
      simp only [List.length_cons]
      omega
  | true :: bs, L, k => by
      have e : (true :: bs).foldl parseStep (L, k) = bs.foldl parseStep (L, k + 1) := rfl
      rw [e, parse_fold_length bs L (k + 1)]
      simp only [List.length_cons]
      omega

theorem encNats_parse_length_le (w : Word) : (encNats (parse w)).length ≤ w.length := by
  have h := parse_fold_length w [] 0
  simp only [List.reverse_nil, encNats_nil, List.length_nil] at h
  unfold parse
  omega

theorem le_mul_of_one_le' (x W : ℕ) (h : 1 ≤ W) : x ≤ W * x := by nlinarith

section Size

variable {R Q : Type} [DecidableEq R] [DecidableEq Q] [Fintype R] [Fintype Q]

def St.size (s : St R Q) : ℕ :=
  ∑ r, s.regs r + ∑ q, (encNats (s.lists q)).length + s.inp.length + s.outr.length

omit [DecidableEq R] [DecidableEq Q] in
theorem St.size_inp (s : St R Q) (bs : List Bool) :
    St.size { s with inp := bs } + s.inp.length = St.size s + bs.length := by
  simp only [St.size]
  omega

end Size

namespace Cmd

def weight {R Q : Type} : Cmd R Q → ℕ
  | .emit bs => bs.length + 1
  | .addC _ c => c + 1
  | .seq c₁ c₂ => max (weight c₁) (weight c₂)
  | .rep _ b => weight b
  | .each _ _ b => weight b
  | .ifZ _ c₁ c₂ => max (weight c₁) (weight c₂)
  | .ifNil _ c₁ c₂ => max (weight c₁) (weight c₂)
  | .eachBit c₀ c₁ => max (weight c₀) (weight c₁)
  | _ => 1

section Size

variable {R Q : Type} [DecidableEq R] [DecidableEq Q] [Fintype R] [Fintype Q]

omit [DecidableEq Q] in
theorem size_repSem (f : St R Q → St R Q) (g : St R Q → ℕ) (r : R) (W : ℕ)
    (hf : ∀ s, St.size (f s) ≤ St.size s + W * g s) (hr : ∀ s, (f s).regs r = s.regs r) :
    ∀ (n : ℕ) (s : St R Q), n ≤ s.regs r →
      St.size (repSem f r n s) ≤ St.size s + W * repCost f g r n s
  | 0, s, _ => by simp [repSem, repCost]
  | n + 1, s, hn => by
      have h0 := sum_update_add s.regs r n
      have e : St.size ({ s with regs := Function.update s.regs r n } : St R Q) + s.regs r =
          St.size s + n := by
        simp only [St.size]
        omega
      have ih := size_repSem f g r W hf hr n (f { s with regs := Function.update s.regs r n })
        (by rw [hr]; simp)
      have h1 := hf { s with regs := Function.update s.regs r n }
      have hm : W * (repCost f g r n (f { s with regs := Function.update s.regs r n }) +
          g { s with regs := Function.update s.regs r n }) ≤
          W * (repCost f g r n (f { s with regs := Function.update s.regs r n }) +
            g { s with regs := Function.update s.regs r n } + 1) :=
        Nat.mul_le_mul_left W (by omega)
      rw [Nat.mul_add] at hm
      show St.size (repSem f r n (f { s with regs := Function.update s.regs r n })) ≤
        St.size s + W * (repCost f g r n (f { s with regs := Function.update s.regs r n }) +
          g { s with regs := Function.update s.regs r n } + 1)
      omega

theorem size_eachSem (f : St R Q → St R Q) (g : St R Q → ℕ) (r : R) (q : Q) (W : ℕ)
    (hf : ∀ s, St.size (f s) ≤ St.size s + W * g s) (hq : ∀ s, (f s).lists q = s.lists q) :
    ∀ (l : List ℕ) (s : St R Q), s.lists q = l →
      St.size (eachSem f r q l s) ≤ St.size s + W * eachCost f g r q l s
  | [], s, _ => by simp [eachSem, eachCost]
  | n :: ns, s, hl => by
      have h0 := sum_update_add s.regs r n
      have h0' := sum_lists_update s.lists q ns
      have hc := encNats_cons_length n ns
      rw [hl] at h0'
      have e : St.size ({ s with
          regs := Function.update s.regs r n
          lists := Function.update s.lists q ns } : St R Q) + s.regs r + 1 ≤ St.size s := by
        simp only [St.size]
        omega
      have ih := size_eachSem f g r q W hf hq ns (f { s with
          regs := Function.update s.regs r n
          lists := Function.update s.lists q ns }) (by rw [hq]; simp)
      have h1 := hf { s with
          regs := Function.update s.regs r n
          lists := Function.update s.lists q ns }
      have hm : W * (eachCost f g r q ns (f { s with
            regs := Function.update s.regs r n
            lists := Function.update s.lists q ns }) +
          g { s with
            regs := Function.update s.regs r n
            lists := Function.update s.lists q ns }) ≤
          W * (eachCost f g r q ns (f { s with
              regs := Function.update s.regs r n
              lists := Function.update s.lists q ns }) +
            (2 * s.regs r + 1 + (2 * n + 1) + g { s with
              regs := Function.update s.regs r n
              lists := Function.update s.lists q ns }) + 1) :=
        Nat.mul_le_mul_left W (by omega)
      rw [Nat.mul_add] at hm
      show St.size (eachSem f r q ns (f { s with
          regs := Function.update s.regs r n
          lists := Function.update s.lists q ns })) ≤
        St.size s + W * (eachCost f g r q ns (f { s with
            regs := Function.update s.regs r n
            lists := Function.update s.lists q ns }) +
          (2 * s.regs r + 1 + (2 * n + 1) + g { s with
            regs := Function.update s.regs r n
            lists := Function.update s.lists q ns }) + 1)
      omega

omit [DecidableEq R] [DecidableEq Q] in
theorem size_bitSem (f₀ f₁ : St R Q → St R Q) (g₀ g₁ : St R Q → ℕ) (W : ℕ)
    (h₀ : ∀ s, St.size (f₀ s) ≤ St.size s + W * g₀ s)
    (h₁ : ∀ s, St.size (f₁ s) ≤ St.size s + W * g₁ s)
    (hi : ∀ (b : Bool) s, ((if b then f₁ else f₀) s).inp = s.inp) :
    ∀ (bs : List Bool) (s : St R Q), s.inp = bs →
      St.size (bitSem f₀ f₁ bs s) ≤ St.size s + W * bitCost f₀ f₁ g₀ g₁ bs s
  | [], s, _ => by simp [bitSem, bitCost]
  | b :: bs, s, hs => by
      have e := St.size_inp s bs
      rw [hs] at e
      simp only [List.length_cons] at e
      have hf : St.size ((if b then f₁ else f₀) { s with inp := bs }) ≤
          St.size { s with inp := bs } + W * ((if b then g₁ else g₀) { s with inp := bs }) := by
        cases b
        · exact h₀ _
        · exact h₁ _
      have ih := size_bitSem f₀ f₁ g₀ g₁ W h₀ h₁ hi bs
        ((if b then f₁ else f₀) { s with inp := bs }) (by rw [hi])
      have hm : W * (bitCost f₀ f₁ g₀ g₁ bs ((if b then f₁ else f₀) { s with inp := bs }) +
          (if b then g₁ else g₀) { s with inp := bs }) ≤
          W * (bitCost f₀ f₁ g₀ g₁ bs ((if b then f₁ else f₀) { s with inp := bs }) +
            ((if b then g₁ else g₀) { s with inp := bs } + 1) + 1) :=
        Nat.mul_le_mul_left W (by omega)
      rw [Nat.mul_add] at hm
      show St.size (bitSem f₀ f₁ bs ((if b then f₁ else f₀) { s with inp := bs })) ≤
        St.size s + W * (bitCost f₀ f₁ g₀ g₁ bs ((if b then f₁ else f₀) { s with inp := bs }) +
          ((if b then g₁ else g₀) { s with inp := bs } + 1) + 1)
      omega

theorem size_eval : ∀ (c : Cmd R Q), WF c → ∀ (W : ℕ), weight c ≤ W → ∀ s : St R Q,
    St.size (eval c s) ≤ St.size s + W * cost c s
  | .emit bs, _, W, hW, s => by
      simp only [weight] at hW
      simp only [St.size, eval, cost, List.length_append, List.length_reverse]
      omega
  | .put r, _, W, hW, s => by
      simp only [weight] at hW
      have hk := le_mul_of_one_le' (4 * s.regs r + 2) W hW
      simp only [St.size, eval, cost, u, List.length_append, List.length_replicate]
      omega
  | .clr r, _, W, _, s => by
      have h := sum_update_add s.regs r 0
      simp only [St.size, eval]
      omega
  | .addC r c, _, W, hW, s => by
      simp only [weight] at hW
      have h := sum_update_add s.regs r (s.regs r + c)
      simp only [St.size, eval, cost]
      omega
  | .subC r c, _, W, _, s => by
      have h := sum_update_add s.regs r (s.regs r - c)
      simp only [St.size, eval]
      omega
  | .add r r', _, W, hW, s => by
      simp only [weight] at hW
      have hk := le_mul_of_one_le' (4 * s.regs r' + 2) W hW
      have h := sum_update_add s.regs r (s.regs r + s.regs r')
      simp only [St.size, eval, cost]
      omega
  | .sub r r', _, W, _, s => by
      have h := sum_update_add s.regs r (s.regs r - s.regs r')
      simp only [St.size, eval]
      omega
  | .push q r, _, W, hW, s => by
      simp only [weight] at hW
      have hk := le_mul_of_one_le' (1 + (4 * s.regs r + 2)) W hW
      have h := sum_lists_update s.lists q (s.regs r :: s.lists q)
      have hc := encNats_cons_length (s.regs r) (s.lists q)
      simp only [St.size, eval, cost]
      omega
  | .pop r q, _, W, _, s => by
      have h1 := sum_update_add s.regs r ((s.lists q).headD 0)
      have h2 := sum_lists_update s.lists q (s.lists q).tail
      have h3 := headD_add_encNats_tail (s.lists q)
      simp only [St.size, eval]
      omega
  | .wipe q, _, W, _, s => by
      have h := sum_lists_update s.lists q []
      simp only [encNats_nil, List.length_nil] at h
      simp only [St.size, eval]
      omega
  | .copy q q', _, W, hW, s => by
      simp only [weight] at hW
      have hk := le_mul_of_one_le' (2 * (encNats (s.lists q)).length + 1 +
        (2 * (encNats (s.lists q)).length + 1)) W hW
      have h := sum_lists_update s.lists q' (s.lists q ++ s.lists q')
      rw [encNats_append, List.length_append] at h
      simp only [St.size, eval, cost]
      omega
  | .app q q', hc, W, _, s => by
      simp only [WF] at hc
      have h1 := sum_lists_update (Function.update s.lists q []) q' (s.lists q ++ s.lists q')
      rw [Function.update_of_ne (Ne.symm hc), encNats_append, List.length_append] at h1
      have h2 := sum_lists_update s.lists q []
      simp only [encNats_nil, List.length_nil] at h2
      simp only [St.size, eval]
      omega
  | .outL q, _, W, _, s => by
      have h := sum_lists_update s.lists q []
      simp only [encNats_nil, List.length_nil] at h
      simp only [St.size, eval, List.length_append, List.length_reverse]
      omega
  | .seq c₁ c₂, hc, W, hW, s => by
      simp only [WF] at hc
      simp only [weight, max_le_iff] at hW
      have h1 := size_eval c₁ hc.1 W hW.1 s
      have h2 := size_eval c₂ hc.2 W hW.2 (eval c₁ s)
      show St.size (eval c₂ (eval c₁ s)) ≤ St.size s + W * (cost c₁ s + cost c₂ (eval c₁ s))
      rw [Nat.mul_add]
      omega
  | .rep r b, hc, W, hW, s => by
      simp only [WF] at hc
      simp only [weight] at hW
      exact size_repSem (eval b) (cost b) r W (fun s => size_eval b hc.1 W hW s)
        (fun s => eval_regs r b hc.2 s) (s.regs r) s le_rfl
  | .each r q b, hc, W, hW, s => by
      simp only [WF] at hc
      simp only [weight] at hW
      exact size_eachSem (eval b) (cost b) r q W (fun s => size_eval b hc.1 W hW s)
        (fun s => eval_lists q b hc.2 s) (s.lists q) s rfl
  | .ifZ r c₁ c₂, hc, W, hW, s => by
      simp only [WF] at hc
      simp only [weight, max_le_iff] at hW
      show St.size (if s.regs r = 0 then eval c₁ s else eval c₂ s) ≤
        St.size s + W * ((if s.regs r = 0 then cost c₁ s else cost c₂ s) + 1)
      rw [Nat.mul_add, Nat.mul_one]
      split_ifs
      · have := size_eval c₁ hc.1 W hW.1 s
        omega
      · have := size_eval c₂ hc.2 W hW.2 s
        omega
  | .ifNil q c₁ c₂, hc, W, hW, s => by
      simp only [WF] at hc
      simp only [weight, max_le_iff] at hW
      show St.size (if s.lists q = [] then eval c₁ s else eval c₂ s) ≤
        St.size s + W * ((if s.lists q = [] then cost c₁ s else cost c₂ s) + 1)
      rw [Nat.mul_add, Nat.mul_one]
      split_ifs
      · have := size_eval c₁ hc.1 W hW.1 s
        omega
      · have := size_eval c₂ hc.2 W hW.2 s
        omega
  | .eachBit c₀ c₁, hc, W, hW, s => by
      simp only [WF] at hc
      simp only [weight, max_le_iff] at hW
      exact size_bitSem (eval c₀) (eval c₁) (cost c₀) (cost c₁) W
        (fun s => size_eval c₀ hc.1 W hW.1 s) (fun s => size_eval c₁ hc.2.1 W hW.2 s)
        (fun b s => by cases b <;> simp [eval_inp _ hc.2.2.1, eval_inp _ hc.2.2.2]) s.inp s rfl

omit [DecidableEq R] [DecidableEq Q] in
theorem wrapCost_le_size (s : St R Q) :
    wrapCost s ≤ 2 * St.size s + Fintype.card R + Fintype.card Q + 3 := by
  have h1 : ((Finset.univ : Finset R).toList.map fun r => 2 * s.regs r + 1).sum =
      2 * ∑ r, s.regs r + Fintype.card R := by
    rw [Finset.sum_map_toList, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_one]
  have h2 : ((Finset.univ : Finset Q).toList.map
      fun q => 2 * (encNats (s.lists q)).length + 1).sum =
      2 * ∑ q, (encNats (s.lists q)).length + Fintype.card Q := by
    rw [Finset.sum_map_toList, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_one]
  unfold wrapCost St.size
  rw [h1, h2]
  omega

omit [DecidableEq R] in
theorem size_load (q : Q) (x : Word) :
    St.size (load q x : St R Q) = (encNats (parse x)).length := by
  have h := sum_lists_update (fun _ : Q => ([] : List ℕ)) q (parse x)
  simp only [encNats_nil, List.length_nil, Finset.sum_const_zero, add_zero, zero_add] at h
  simp only [St.size, load, Finset.sum_const_zero, List.length_nil, add_zero, zero_add]
  exact h

theorem poly_of_cost (c : Cmd R Q) (hc : WF c) {q t : Q} (h : q ≠ t) (a : R)
    (P : Polynomial ℕ) (hP : ∀ l, cost c (load q (encNats l)) ≤ P.eval (encNats l).length) :
    PolyTimeFun (fun x => out (eval c (load q x))) := by
  refine progPoly c hc h a _ (fun _ => rfl)
    (Polynomial.C (2 * weight c + 1) * P + Polynomial.C 2 * Polynomial.X +
      Polynomial.C (Fintype.card R + Fintype.card Q + 3)) (fun x => ?_)
  have e : (load q x : St R Q) = load q (encNats (parse x)) := by
    simp only [load, parse_encNats]
  have h1 := hP (parse x)
  rw [← e] at h1
  have h2 : P.eval (encNats (parse x)).length ≤ P.eval x.length :=
    Comp.eval_mono_nat P (encNats_parse_length_le x)
  have h3 := size_eval c hc (weight c) le_rfl (load q x)
  have h4 := wrapCost_le_size (eval c (load q x))
  have h5 := size_load (R := R) q x
  have h6 := encNats_parse_length_le x
  have h8 : (2 * weight c + 1) * cost c (load q x) ≤ (2 * weight c + 1) * P.eval x.length :=
    Nat.mul_le_mul_left _ (le_trans h1 h2)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  nlinarith

end Size

end Cmd

def PolyMap {X Y : Type} (sx : X → List ℕ) (sy : Y → List ℕ) (f : X → Y) : Prop :=
  ∃ F : Word → Word, PolyTimeFun F ∧ ∀ x, F (encNats (sx x)) = encNats (sy (f x))

namespace PolyMap

variable {X Y Z V : Type} {sx : X → List ℕ} {sy : Y → List ℕ} {sz : Z → List ℕ}

theorem comp {f : X → Y} {g : Y → Z} (h₁ : PolyMap sx sy f) (h₂ : PolyMap sy sz g) :
    PolyMap sx sz (g ∘ f) := by
  obtain ⟨F₁, p₁, e₁⟩ := h₁
  obtain ⟨F₂, p₂, e₂⟩ := h₂
  refine ⟨F₂ ∘ F₁, polyTimeFun_comp p₁ p₂, fun x => ?_⟩
  show F₂ (F₁ (encNats (sx x))) = _
  rw [e₁, e₂]
  rfl

theorem pair {f : X → Y} {g : X → Z} (h₁ : PolyMap sx sy f) (h₂ : PolyMap sx sz g) :
    PolyMap sx (fun p : Y × Z => sy p.1 ++ sz p.2) (fun x => (f x, g x)) := by
  obtain ⟨F₁, p₁, e₁⟩ := h₁
  obtain ⟨F₂, p₂, e₂⟩ := h₂
  refine ⟨fun w => F₁ w ++ F₂ w, polyTimeFun_append p₁ p₂, fun x => ?_⟩
  simp only [e₁, e₂, encNats_append]

theorem congr {f : X → Y} {g : X → Z} (h : PolyMap sx sy f) (e : ∀ x, sy (f x) = sz (g x)) :
    PolyMap sx sz g := by
  obtain ⟨F, p, e₁⟩ := h
  exact ⟨F, p, fun x => by rw [e₁, e x]⟩

theorem pre {f : X → Y} (h : PolyMap sx sy f) (k : V → X) (sv : V → List ℕ)
    (e : ∀ v, sx (k v) = sv v) : PolyMap sv sy (f ∘ k) := by
  obtain ⟨F, p, e₁⟩ := h
  exact ⟨F, p, fun v => by rw [← e v, e₁]; rfl⟩

theorem id' : PolyMap sx sx id := ⟨id, polyTimeFun_id, fun _ => rfl⟩

theorem of_cmd {R Q : Type} [DecidableEq R] [DecidableEq Q] [Fintype R] [Fintype Q]
    {f : X → Y} (c : Cmd R Q) (hc : Cmd.WF c) {q t : Q} (h : q ≠ t) (a : R) (P : Polynomial ℕ)
    (hP : ∀ l, Cmd.cost c (Cmd.load q (encNats l)) ≤ P.eval (encNats l).length)
    (hf : ∀ x, Cmd.out (Cmd.eval c (Cmd.load q (encNats (sx x)))) = encNats (sy (f x))) :
    PolyMap sx sy f :=
  ⟨_, Cmd.poly_of_cost c hc h a P hP, hf⟩

theorem const (y : Y) : PolyMap sx sy (fun _ => y) := by
  refine of_cmd (R := Unit) (Q := Bool) (.emit (encNats (sy y))) trivial (q := false) (t := true)
    (by decide) () (Polynomial.C 1) (fun _ => by simp [Cmd.cost]) (fun x => ?_)
  simp [Cmd.out, Cmd.eval, Cmd.load]

end PolyMap

section Read

def readLits : ℕ → List ℕ → Clause × List ℕ
  | 0, l => ([], l)
  | k + 1, v :: b :: l => ((v, b == 1) :: (readLits k l).1, (readLits k l).2)
  | _ + 1, _ => ([], [])

def readClause : List ℕ → Clause × List ℕ
  | [] => ([], [])
  | k :: l => readLits k l

def readClauses : ℕ → List ℕ → CNF × List ℕ
  | 0, l => ([], l)
  | m + 1, l => ((readClause l).1 :: (readClauses m (readClause l).2).1,
      (readClauses m (readClause l).2).2)

def deCNF : List ℕ → CNF
  | [] => []
  | m :: l => (readClauses m l).1

theorem bitNat_beq (b : Bool) : (bitNat b == 1) = b := by cases b <;> rfl

theorem readLits_ser : ∀ (c : Clause) (rest : List ℕ),
    readLits c.length (c.flatMap (fun l => [l.1, bitNat l.2]) ++ rest) = (c, rest)
  | [], rest => rfl
  | (v, b) :: c, rest => by
      simp only [List.length_cons, List.flatMap_cons, List.cons_append, List.nil_append,
        readLits, readLits_ser c rest, bitNat_beq]

theorem readClause_ser (c : Clause) (rest : List ℕ) :
    readClause (serClause c ++ rest) = (c, rest) := by
  simp only [serClause, List.cons_append, readClause, readLits_ser]

theorem readClauses_ser : ∀ (G : CNF) (rest : List ℕ),
    readClauses G.length (G.flatMap serClause ++ rest) = (G, rest)
  | [], rest => rfl
  | c :: G, rest => by
      simp only [List.length_cons, List.flatMap_cons, List.append_assoc, readClauses,
        readClause_ser, readClauses_ser G rest]

theorem deCNF_serCNF (G : CNF) : deCNF (serCNF G) = G := by
  have h := readClauses_ser G []
  rw [List.append_nil] at h
  simp only [serCNF, deCNF, h]

theorem serCNF_injective : Function.Injective serCNF := fun G H h => by
  rw [← deCNF_serCNF G, h, deCNF_serCNF]

end Read

local macro "update_inj" h:term : tactic =>
  `(tactic| ((try simp only [B0015.Poly.Cmd.eval, B0015.Poly.Cmd.cost, Function.update_apply]) <;>
    (try split_ifs) <;> subst_vars <;> (try simp_all [($h).eq_iff]) <;> (try omega)))

theorem pairs_length : ∀ c : Clause, (c.flatMap (fun l => [l.1, bitNat l.2])).length = 2 * c.length
  | [] => rfl
  | _ :: c => by
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil,
        pairs_length c]
      omega

theorem flatMap_single : ∀ l : List ℕ, l.flatMap (fun v => [v]) = l
  | [] => rfl
  | v :: l => by simp only [List.flatMap_cons, List.singleton_append, flatMap_single l]

theorem flatMap_single_map (f : ℕ → ℕ) : ∀ l : List ℕ, l.flatMap (fun v => [f v]) = l.map f
  | [] => rfl
  | v :: l => by simp only [List.flatMap_cons, List.singleton_append, List.map_cons,
      flatMap_single_map f l]

namespace Cmd

section Stream

variable {R Q : Type} [DecidableEq R] [DecidableEq Q]

def moveSt (s : St R Q) (q : Q) (rest : List ℕ) (o : Q) (X : List ℕ) : St R Q :=
  { s with lists := Function.update (Function.update s.lists q rest) o (X.reverse ++ s.lists o) }

omit [DecidableEq R] in
theorem moveSt_regs (s : St R Q) (q : Q) (rest : List ℕ) (o : Q) (X : List ℕ) :
    (moveSt s q rest o X).regs = s.regs := rfl

omit [DecidableEq R] in
theorem moveSt_lists_q {q o : Q} (hqo : q ≠ o) (s : St R Q) (rest : List ℕ) (X : List ℕ) :
    (moveSt s q rest o X).lists q = rest := by
  simp [moveSt, hqo]

omit [DecidableEq R] in
theorem moveSt_lists_o (s : St R Q) (q : Q) (rest : List ℕ) (o : Q) (X : List ℕ) :
    (moveSt s q rest o X).lists o = X.reverse ++ s.lists o := by
  simp [moveSt]

omit [DecidableEq R] in
theorem moveSt_with_regs (s : St R Q) (q : Q) (rest : List ℕ) (o : Q) (X : List ℕ)
    (f : R → ℕ) : ({ moveSt s q rest o X with regs := f } : St R Q) =
      moveSt { s with regs := f } q rest o X := rfl

omit [DecidableEq R] in
theorem moveSt_moveSt {q o : Q} (hqo : q ≠ o) (s : St R Q) (r₁ r₂ X₁ X₂ : List ℕ) :
    moveSt (moveSt s q r₁ o X₁) q r₂ o X₂ = moveSt s q r₂ o (X₁ ++ X₂) := by
  refine St.eq_of (fun _ => rfl) (fun x => ?_) rfl rfl
  simp only [moveSt]
  update_fin

omit [DecidableEq R] in
theorem moveSt_nil {q : Q} (o : Q) (s : St R Q) (rest : List ℕ) (h : s.lists q = rest) :
    moveSt s q rest o [] = s := by
  refine St.eq_of (fun _ => rfl) (fun x => ?_) rfl rfl
  simp only [moveSt]
  update_fin

theorem eval_pop_move {q o : Q} (hqo : q ≠ o) (r : R) (s : St R Q) (v : ℕ) (rest : List ℕ)
    (hq : s.lists q = v :: rest) :
    eval (.pop r q) s = moveSt { s with regs := Function.update s.regs r v } q rest o [] := by
  refine St.eq_of (fun x => ?_) (fun x => ?_) rfl rfl <;> simp only [moveSt] <;> update_fin

theorem eval_subC (r : R) (c : ℕ) (s : St R Q) :
    eval (.subC r c) s = { s with regs := Function.update s.regs r (s.regs r - c) } := rfl

theorem ifZ_pos {r : R} {c₁ c₂ : Cmd R Q} (s : St R Q) (h : s.regs r = 0) :
    eval (.ifZ r c₁ c₂) s = eval c₁ s := by
  simp [eval_ifZ, h]

theorem ifZ_neg {r : R} {c₁ c₂ : Cmd R Q} (s : St R Q) (h : s.regs r ≠ 0) :
    eval (.ifZ r c₁ c₂) s = eval c₂ s := by
  simp [eval_ifZ, h]

theorem rep_move {q o : Q} (hqo : q ≠ o) {α : Type} (b : Cmd R Q) (r : R)
    (ser F : α → List ℕ) (P : St R Q → Prop)
    (hP : ∀ s k, P s → P { s with regs := Function.update s.regs r k })
    (hPm : ∀ s rest X, P s → P (moveSt s q rest o X))
    (hb : ∀ s e rest, P s → s.lists q = ser e ++ rest → eval b s = moveSt s q rest o (F e)) :
    ∀ (es : List α) (s : St R Q) (rest : List ℕ), P s → s.lists q = es.flatMap ser ++ rest →
      s.regs r = es.length →
      eval (.rep r b) s =
        moveSt { s with regs := Function.update s.regs r 0 } q rest o (es.flatMap F)
  | [], s, rest, _, hq, hr => by
      simp only [List.flatMap_nil, List.nil_append] at hq ⊢
      simp only [List.length_nil] at hr
      have e : Function.update s.regs r 0 = s.regs := by
        rw [← hr]
        exact Function.update_eq_self r s.regs
      rw [eval_rep, hr, e]
      exact (moveSt_nil o s rest hq).symm
  | e :: es, s, rest, hs, hq, hr => by
      have hq1 : ({ s with regs := Function.update s.regs r es.length } : St R Q).lists q =
          ser e ++ (es.flatMap ser ++ rest) := by
        simp only [List.flatMap_cons, List.append_assoc] at hq
        exact hq
      have h1 := hb _ e _ (hP s es.length hs) hq1
      have ih := rep_move hqo b r ser F P hP hPm hb es
        (moveSt { s with regs := Function.update s.regs r es.length } q
          (es.flatMap ser ++ rest) o (F e)) rest (hPm _ _ _ (hP s es.length hs))
        (moveSt_lists_q hqo _ _ _) (by simp [moveSt])
      have e1 : eval (.rep r b) s = eval (.rep r b)
          (moveSt { s with regs := Function.update s.regs r es.length } q
            (es.flatMap ser ++ rest) o (F e)) := by
        rw [eval_rep, eval_rep, hr]
        show repSem (eval b) r es.length
          (eval b { s with regs := Function.update s.regs r es.length }) = _
        rw [h1]
        congr 1
        simp [moveSt]
      rw [e1, ih]
      refine St.eq_of (fun x => ?_) (fun x => ?_) rfl rfl <;> simp only [moveSt] <;> update_fin

end Stream

section Bound

variable {R Q : Type} [DecidableEq R] [DecidableEq Q]

def Triple (I J : St R Q → Prop) (c : Cmd R Q) (B : ℕ) : Prop :=
  ∀ s, I s → J (eval c s) ∧ cost c s ≤ B

theorem Triple.seq {I J K : St R Q → Prop} {c₁ c₂ : Cmd R Q} {B₁ B₂ : ℕ} (h₁ : Triple I J c₁ B₁)
    (h₂ : Triple J K c₂ B₂) : Triple I K (.seq c₁ c₂) (B₁ + B₂) := by
  intro s hs
  obtain ⟨hJ, hc₁⟩ := h₁ s hs
  obtain ⟨hK, hc₂⟩ := h₂ _ hJ
  exact ⟨hK, by rw [cost_seq]; omega⟩

theorem Triple.mono {I I' J J' : St R Q → Prop} {c : Cmd R Q} {B B' : ℕ} (h : Triple I J c B)
    (hI : ∀ s, I' s → I s) (hJ : ∀ s, J s → J' s) (hB : B ≤ B') : Triple I' J' c B' := by
  intro s hs
  obtain ⟨h1, h2⟩ := h s (hI s hs)
  exact ⟨hJ _ h1, le_trans h2 hB⟩

theorem Triple.ifZ {I J : St R Q → Prop} {c₁ c₂ : Cmd R Q} {B : ℕ} (r : R) (h₁ : Triple I J c₁ B)
    (h₂ : Triple I J c₂ B) : Triple I J (.ifZ r c₁ c₂) (B + 1) := by
  intro s hs
  by_cases h : s.regs r = 0
  · obtain ⟨a, b⟩ := h₁ s hs
    exact ⟨by rw [ifZ_pos s h]; exact a, by rw [cost_ifZ]; split_ifs; omega⟩
  · obtain ⟨a, b⟩ := h₂ s hs
    exact ⟨by rw [ifZ_neg s h]; exact a, by rw [cost_ifZ]; split_ifs; omega⟩

theorem Triple.rep {I : St R Q → Prop} {b : Cmd R Q} {B N : ℕ} (r : R) (hb : Triple I I b B)
    (hr : ¬ touches r b)
    (hdown : ∀ s k, I s → k ≤ s.regs r → I { s with regs := Function.update s.regs r k })
    (hN : ∀ s, I s → s.regs r ≤ N) : Triple I I (.rep r b) (N * (B + 1) + 1) := by
  intro s hs
  let J : ℕ → St R Q → Prop := fun k st => I st ∧ k ≤ st.regs r
  have step : ∀ k st, J (k + 1) st →
      J k (eval b { st with regs := Function.update st.regs r k }) ∧
        cost b { st with regs := Function.update st.regs r k } ≤ B := by
    rintro k st ⟨h1, h2⟩
    obtain ⟨h4, h5⟩ := hb _ (hdown st k h1 (by omega))
    refine ⟨⟨h4, ?_⟩, h5⟩
    rw [eval_regs r b hr]
    simp
  have hJ : J (s.regs r) s := ⟨hs, le_rfl⟩
  refine ⟨(repSem_induct _ r J (fun k st h => (step k st h).1) _ s hJ).1, ?_⟩
  have h1 := repCost_le _ (cost b) r J B step _ s hJ
  have h2 : s.regs r * (B + 1) ≤ N * (B + 1) := Nat.mul_le_mul_right _ (hN s hs)
  rw [cost_rep]
  omega

end Bound

theorem lists_le_size {R Q : Type} [Fintype R] [Fintype Q] (s : St R Q) (q : Q) :
    (encNats (s.lists q)).length ≤ St.size s := by
  have h : (encNats (s.lists q)).length ≤ ∑ x, (encNats (s.lists x)).length :=
    Finset.single_le_sum (f := fun x => (encNats (s.lists x)).length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
  unfold St.size
  omega

theorem encNats_reverse_length (l : List ℕ) :
    (encNats l.reverse).length = (encNats l).length := by
  rw [encNats_length, encNats_length, List.sum_reverse, List.length_reverse]

end Cmd

end B0015.Poly
