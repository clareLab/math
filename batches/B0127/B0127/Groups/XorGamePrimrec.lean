module

public import B0127.Groups.XorGame
public import B0127.Complexity.Primrec
public import B0127.Coding.GamePrimrec

@[expose] public section

namespace B0127.Groups

open HaltingGameValue Primrec

abbrev TripleList : Type := List (ℕ × ℕ × ℕ × Bool)

section Basic

variable {α : Type} [Primcodable α]

theorem primrec_ansBit {f : α → ℕ} (hf : Primrec f) (i : ℕ) : Primrec fun x => ansBit (f x) i :=
  primrec_decide_eq (nat_mod.comp (nat_div.comp hf (const (2 ^ i))) (const 2)) (const 1)

theorem primrec_xor {f g : α → Bool} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun x => f x ^^ g x :=
  (Primrec.dom_bool₂ fun a b : Bool => a ^^ b).comp hf hg

theorem primrec_xor_bits {f : α → ℕ} (hf : Primrec f) :
    Primrec fun x => ansBit (f x) 0 ^^ ansBit (f x) 1 ^^ ansBit (f x) 2 :=
  primrec_xor (primrec_xor (primrec_ansBit hf 0) (primrec_ansBit hf 1)) (primrec_ansBit hf 2)

theorem primrec_imp {f g : α → Bool} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun x => (!f x || g x) :=
  (Primrec.dom_bool₂ fun a b : Bool => (!a || b)).comp hf hg

end Basic

theorem primrec_validAns :
    Primrec fun q : (ℕ × TripleList) × ℕ × ℕ => validAns q.1.1 q.1.2 q.2.1 q.2.2 := by
  have hm : Primrec fun q : (ℕ × TripleList) × ℕ × ℕ => q.1.1 := fst.comp fst
  have hT : Primrec fun q : (ℕ × TripleList) × ℕ × ℕ => q.1.2 := snd.comp fst
  have hx : Primrec fun q : (ℕ × TripleList) × ℕ × ℕ => q.2.1 := fst.comp snd
  have ha : Primrec fun q : (ℕ × TripleList) × ℕ × ℕ => q.2.2 := snd.comp snd
  have hd := nat_sub.comp hx hm
  have ht : Primrec fun q : (ℕ × TripleList) × ℕ × ℕ => (q.1.2.getI (q.2.1 - q.1.1)).2.2.2 :=
    snd.comp (snd.comp (snd.comp (list_getI.comp hT hd)))
  exact (Primrec.ite (PrimrecRel.comp Primrec.nat_lt hx hm) (primrec_decide_lt ha (const 2))
    (Primrec.ite (PrimrecRel.comp Primrec.nat_lt hd (list_length.comp hT))
      (primrec_decide_eq (primrec_xor_bits ha) ht) (primrec_decide_eq ha (const 0)))).of_eq
    fun _ => rfl

theorem primrec_matchAns :
    Primrec fun q : (ℕ × ℕ × ℕ × Bool) × ℕ × ℕ × ℕ => matchAns q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  have hy : Primrec fun q : (ℕ × ℕ × ℕ × Bool) × ℕ × ℕ × ℕ => q.2.1 := fst.comp snd
  have ha : Primrec fun q : (ℕ × ℕ × ℕ × Bool) × ℕ × ℕ × ℕ => q.2.2.1 := fst.comp (snd.comp snd)
  have hb : Primrec fun q : (ℕ × ℕ × ℕ × Bool) × ℕ × ℕ × ℕ => q.2.2.2 := snd.comp (snd.comp snd)
  have h0 : Primrec fun q : (ℕ × ℕ × ℕ × Bool) × ℕ × ℕ × ℕ => q.1.1 := fst.comp fst
  have h1 : Primrec fun q : (ℕ × ℕ × ℕ × Bool) × ℕ × ℕ × ℕ => q.1.2.1 := fst.comp (snd.comp fst)
  have h2 : Primrec fun q : (ℕ × ℕ × ℕ × Bool) × ℕ × ℕ × ℕ => q.1.2.2.1 :=
    fst.comp (snd.comp (snd.comp fst))
  have hc : ∀ (k : ℕ) {f : (ℕ × ℕ × ℕ × Bool) × ℕ × ℕ × ℕ → ℕ}, Primrec f →
      Primrec fun q : (ℕ × ℕ × ℕ × Bool) × ℕ × ℕ × ℕ =>
        (!decide (q.2.1 = f q) || decide (ansBit q.2.2.1 k = ansBit q.2.2.2 0)) :=
    fun k _ hf => primrec_imp (primrec_decide_eq hy hf)
      (primrec_decide_eq (primrec_ansBit ha k) (primrec_ansBit hb 0))
  refine (Primrec.and.comp (Primrec.and.comp (hc 0 h0) (hc 1 h1)) (hc 2 h2)).of_eq fun q => ?_
  unfold matchAns
  by_cases e0 : q.2.1 = q.1.1 <;> by_cases e1 : q.2.1 = q.1.2.1 <;>
    by_cases e2 : q.2.1 = q.1.2.2.1 <;> simp [e0, e1, e2, Bool.and_assoc]

theorem primrec_consistentAns :
    Primrec fun q : (ℕ × TripleList) × (ℕ × ℕ) × ℕ × ℕ =>
      consistentAns q.1.1 q.1.2 q.2.1.1 q.2.1.2 q.2.2.1 q.2.2.2 := by
  have hm : Primrec fun q : (ℕ × TripleList) × (ℕ × ℕ) × ℕ × ℕ => q.1.1 := fst.comp fst
  have hT : Primrec fun q : (ℕ × TripleList) × (ℕ × ℕ) × ℕ × ℕ => q.1.2 := snd.comp fst
  have hx : Primrec fun q : (ℕ × TripleList) × (ℕ × ℕ) × ℕ × ℕ => q.2.1.1 := fst.comp (fst.comp snd)
  have hy : Primrec fun q : (ℕ × TripleList) × (ℕ × ℕ) × ℕ × ℕ => q.2.1.2 := snd.comp (fst.comp snd)
  have ha : Primrec fun q : (ℕ × TripleList) × (ℕ × ℕ) × ℕ × ℕ => q.2.2.1 := fst.comp (snd.comp snd)
  have hb : Primrec fun q : (ℕ × TripleList) × (ℕ × ℕ) × ℕ × ℕ => q.2.2.2 := snd.comp (snd.comp snd)
  have hcond : ∀ {f g : (ℕ × TripleList) × (ℕ × ℕ) × ℕ × ℕ → ℕ}, Primrec f → Primrec g →
      PrimrecPred fun q : (ℕ × TripleList) × (ℕ × ℕ) × ℕ × ℕ =>
        q.1.1 ≤ f q ∧ f q - q.1.1 < q.1.2.length ∧ g q < q.1.1 := fun hf hg =>
    Primrec.primrecPred ((Primrec.and.comp (Primrec.and.comp (primrec_decide_le hm hf)
      (primrec_decide_lt (nat_sub.comp hf hm) (list_length.comp hT)))
      (primrec_decide_lt hg hm)).of_eq fun _ => by simp [Bool.decide_and, Bool.and_assoc])
  have hmatch : ∀ {f g k l : (ℕ × TripleList) × (ℕ × ℕ) × ℕ × ℕ → ℕ}, Primrec f → Primrec g →
      Primrec k → Primrec l → Primrec fun q : (ℕ × TripleList) × (ℕ × ℕ) × ℕ × ℕ =>
        matchAns (q.1.2.getI (f q - q.1.1)) (g q) (k q) (l q) := fun hf hg hk hl =>
    primrec_matchAns.comp (Primrec.pair (list_getI.comp hT (nat_sub.comp hf hm))
      (Primrec.pair hg (Primrec.pair hk hl)))
  exact (Primrec.ite (hcond hx hy) (hmatch hx hy ha hb)
    (Primrec.ite (hcond hy hx) (hmatch hy hx hb ha) (const true))).of_eq fun _ => rfl

theorem primrec_accAns :
    Primrec fun q : (ℕ × TripleList) × (ℕ × ℕ) × ℕ × ℕ =>
      accAns q.1.1 q.1.2 q.2.1.1 q.2.1.2 q.2.2.1 q.2.2.2 := by
  have hp : Primrec fun q : (ℕ × TripleList) × (ℕ × ℕ) × ℕ × ℕ => q.1 := fst
  have hx : Primrec fun q : (ℕ × TripleList) × (ℕ × ℕ) × ℕ × ℕ => q.2.1.1 := fst.comp (fst.comp snd)
  have hy : Primrec fun q : (ℕ × TripleList) × (ℕ × ℕ) × ℕ × ℕ => q.2.1.2 := snd.comp (fst.comp snd)
  have ha : Primrec fun q : (ℕ × TripleList) × (ℕ × ℕ) × ℕ × ℕ => q.2.2.1 := fst.comp (snd.comp snd)
  have hb : Primrec fun q : (ℕ × TripleList) × (ℕ × ℕ) × ℕ × ℕ => q.2.2.2 := snd.comp (snd.comp snd)
  exact (Primrec.and.comp (Primrec.and.comp
    (primrec_validAns.comp (Primrec.pair hp (Primrec.pair hx ha)))
    (primrec_validAns.comp (Primrec.pair hp (Primrec.pair hy hb)))) primrec_consistentAns).of_eq
    fun _ => rfl

theorem primrec_xorGame : Primrec fun p : ℕ × TripleList => xorGame p.1 p.2 := by
  have hN : Primrec fun p : ℕ × TripleList => p.1 + p.2.length + 1 :=
    succ.comp (nat_add.comp fst (list_length.comp snd))
  have hw : Primrec fun p : ℕ × TripleList => (List.range (p.1 + p.2.length + 1)).flatMap fun x =>
      (List.range (p.1 + p.2.length + 1)).map fun y => (x, y, 1) :=
    list_flatMap (list_range.comp hN) (list_map (list_range.comp (hN.comp fst))
      (Primrec.pair (snd.comp fst) (Primrec.pair snd (const 1))).to₂).to₂
  have hP : Primrec fun c : ((((ℕ × TripleList) × ℕ) × ℕ) × ℕ) × ℕ => c.1.1.1.1 :=
    fst.comp (fst.comp (fst.comp fst))
  have hX : Primrec fun c : ((((ℕ × TripleList) × ℕ) × ℕ) × ℕ) × ℕ => c.1.1.1.2 :=
    snd.comp (fst.comp (fst.comp fst))
  have hY : Primrec fun c : ((((ℕ × TripleList) × ℕ) × ℕ) × ℕ) × ℕ => c.1.1.2 :=
    snd.comp (fst.comp fst)
  have hA : Primrec fun c : ((((ℕ × TripleList) × ℕ) × ℕ) × ℕ) × ℕ => c.1.2 := snd.comp fst
  have hB : Primrec fun c : ((((ℕ × TripleList) × ℕ) × ℕ) × ℕ) × ℕ => c.2 := snd
  have hin : Primrec fun c : ((((ℕ × TripleList) × ℕ) × ℕ) × ℕ) × ℕ =>
      if accAns c.1.1.1.1.1 c.1.1.1.1.2 c.1.1.1.2 c.1.1.2 c.1.2 c.2 = true
        then [(c.1.1.1.2, c.1.1.2, c.1.2, c.2)] else [] :=
    Primrec.ite (PrimrecRel.comp Primrec.eq (primrec_accAns.comp (Primrec.pair hP
      (Primrec.pair (Primrec.pair hX hY) (Primrec.pair hA hB)))) (const true))
      (list_cons.comp (Primrec.pair hX (Primrec.pair hY (Primrec.pair hA hB))) (const []))
      (const [])
  have hacc : Primrec fun p : ℕ × TripleList => (List.range (p.1 + p.2.length + 1)).flatMap
      fun x => (List.range (p.1 + p.2.length + 1)).flatMap fun y => (List.range 8).flatMap
        fun a => (List.range 8).flatMap fun b =>
          if accAns p.1 p.2 x y a b = true then [(x, y, a, b)] else [] :=
    (list_flatMap (list_range.comp hN) (list_flatMap (list_range.comp (hN.comp fst))
      (list_flatMap (const (List.range 8)) (list_flatMap (const (List.range 8))
        hin.to₂).to₂).to₂).to₂).of_eq fun _ => rfl
  exact ((Primrec.of_equiv_symm (e := GameData.equivTuple)).comp (Primrec.pair
    (nat_add.comp fst (list_length.comp snd))
    (Primrec.pair (const 7) (Primrec.pair hw hacc)))).of_eq fun _ => rfl

end B0127.Groups
