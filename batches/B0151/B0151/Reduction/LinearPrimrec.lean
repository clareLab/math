module

public import B0151.Reduction.RawSystem

@[expose] public section

namespace B0151

open B0040

variable {α : Type*} [Primcodable α]

theorem primrec_constraint_tri {m : ℕ} {fx fy fz : α → ℕ} {fc : α → Fin m} (hx : Primrec fx)
    (hy : Primrec fy) (hz : Primrec fz) (hc : Primrec fc) :
    Primrec fun a => Constraint.tri (fx a) (fy a) (fz a) (fc a) := by
  have h := (Primrec.of_equiv_symm (e := Constraint.equivSum m)).comp
    (Primrec.sumInr.comp (hx.pair (hy.pair (hz.pair hc))))
  exact h.of_eq fun _ => rfl

theorem primrec_constraint_zero {m : ℕ} {fx : α → ℕ} (hx : Primrec fx) :
    Primrec fun a => (Constraint.zero (fx a) : Constraint m) := by
  have h := (Primrec.of_equiv_symm (e := Constraint.equivSum m)).comp
    (Primrec.sumInl (β := ℕ × ℕ × ℕ × Fin m) |>.comp hx)
  exact h.of_eq fun _ => rfl

theorem primrec_pair {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => Nat.pair (f a) (g a) :=
  Primrec₂.natPair.comp hf hg

theorem primrec_sigCode {f g h : α → ℕ} (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec fun a => sigCode (f a) (g a) (h a) :=
  Primrec.ite ((Primrec.nat_lt.comp (Primrec.const 0) hh).and (Primrec.nat_le.comp hh hg))
    (primrec_pair (Primrec.const 3) (primrec_pair hf (Primrec.nat_sub.comp hh (Primrec.const 1))))
    (Primrec.const _)

theorem primrec_sigCode' (q : ℕ) {f h : α → ℕ} (hf : Primrec f) (hh : Primrec h) :
    Primrec fun a => sigCode' q (f a) (h a) :=
  Primrec.ite ((Primrec.nat_lt.comp (Primrec.const 0) hh).and
    (Primrec.nat_le.comp hh (Primrec.const q)))
    (primrec_pair (Primrec.const 5) (primrec_pair hf (Primrec.nat_sub.comp hh (Primrec.const 1))))
    (Primrec.const _)

theorem replicate_eq_map_range {β : Type*} (k : ℕ) (b : β) :
    List.replicate k b = (List.range k).map fun _ => b := by
  simp [List.map_const']

theorem primrec_expandCode : Primrec expandCode := by
  refine (Primrec.list_flatMap (f := id) (g := fun _ (x : ℕ × ℕ) =>
    (List.range x.2).map fun _ => x.1) Primrec.id
    (Primrec.list_map (Primrec.list_range.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))).of_eq ?_
  intro row
  simp only [expandCode, id, replicate_eq_map_range]

theorem primrec_list2 {β : Type*} [Primcodable β] {f g : α → β} (hf : Primrec f)
    (hg : Primrec g) : Primrec fun a => [f a, g a] :=
  Primrec.list_cons.comp hf (Primrec.list_cons.comp hg (Primrec.const []))

theorem primrec_list3 {β : Type*} [Primcodable β] {f g h : α → β} (hf : Primrec f)
    (hg : Primrec g) (hh : Primrec h) : Primrec fun a => [f a, g a, h a] :=
  Primrec.list_cons.comp hf (primrec_list2 hg hh)

variable (m : ℕ) [NeZero m] (q : ℕ)

theorem primrec_zeroRhs : Primrec fun _ : α => zeroRhs m := Primrec.const _

theorem primrec_pairConsCode : Primrec₂ (pairConsCode m) := by
  have hrow : Primrec fun c : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ => c.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hri : Primrec fun c : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ => c.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hi : Primrec fun c : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ => c.1.2 :=
    Primrec.snd.comp Primrec.fst
  have hi' : Primrec fun c : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ => c.2 := Primrec.snd
  have hget : ∀ {f : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ → ℕ}, Primrec f →
      Primrec fun c : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ => (c.1.1.2.getD (f c) (0, 0)).1 := fun hf =>
    Primrec.fst.comp ((Primrec.list_getD (0, 0)).comp hrow hf)
  have hin : Primrec₂ fun (a : (ℕ × List (ℕ × ℕ)) × ℕ) (i' : ℕ) =>
      if a.2 = i' then none else some (Constraint.tri (Nat.pair 0 (a.1.2.getD a.2 (0, 0)).1)
        (Nat.pair 0 (a.1.2.getD i' (0, 0)).1) (Nat.pair 2 (Nat.pair a.1.1 (Nat.pair a.2 i')))
          (zeroRhs m)) :=
    Primrec.ite (Primrec.eq.comp hi hi') (Primrec.const none)
      (Primrec.option_some.comp (primrec_constraint_tri
        (primrec_pair (Primrec.const 0) (hget hi)) (primrec_pair (Primrec.const 0) (hget hi'))
        (primrec_pair (Primrec.const 2) (primrec_pair hri (primrec_pair hi hi')))
        (primrec_zeroRhs m)))
  have hout : Primrec₂ fun (a : ℕ × List (ℕ × ℕ)) (i : ℕ) =>
      (List.range a.2.length).filterMap fun i' =>
        if i = i' then none else some (Constraint.tri (Nat.pair 0 (a.2.getD i (0, 0)).1)
          (Nat.pair 0 (a.2.getD i' (0, 0)).1) (Nat.pair 2 (Nat.pair a.1 (Nat.pair i i')))
            (zeroRhs m)) :=
    Primrec.listFilterMap (Primrec.list_range.comp (Primrec.list_length.comp
      (Primrec.snd.comp Primrec.fst))) hin
  exact Primrec.list_flatMap (Primrec.list_range.comp (Primrec.list_length.comp Primrec.snd)) hout

theorem primrec_chainConsCode : Primrec₂ (chainConsCode m) := by
  have he : Primrec fun c : (ℕ × List (ℕ × ℕ)) × ℕ => expandCode c.1.2 :=
    primrec_expandCode.comp (Primrec.snd.comp Primrec.fst)
  have hri : Primrec fun c : (ℕ × List (ℕ × ℕ)) × ℕ => c.1.1 := Primrec.fst.comp Primrec.fst
  have hi : Primrec fun c : (ℕ × List (ℕ × ℕ)) × ℕ => c.2 := Primrec.snd
  have hng := primrec_pair (Primrec.const 4) (primrec_pair hri hi)
  have hin : Primrec₂ fun (a : ℕ × List (ℕ × ℕ)) (i : ℕ) =>
      [Constraint.tri (sigCode a.1 (expandCode a.2).length i)
        (Nat.pair 0 ((expandCode a.2).getD i 0)) (Nat.pair 4 (Nat.pair a.1 i)) (zeroRhs m),
       Constraint.tri (Nat.pair 4 (Nat.pair a.1 i)) (Nat.pair 3 (Nat.pair a.1 i))
        (Nat.pair 1 0) (zeroRhs m)] :=
    Primrec.list_cons.comp (primrec_constraint_tri (primrec_sigCode hri
      (Primrec.list_length.comp he) hi) (primrec_pair (Primrec.const 0)
        ((Primrec.list_getD 0).comp he hi)) hng (primrec_zeroRhs m))
      (Primrec.list_cons.comp (primrec_constraint_tri hng
        (primrec_pair (Primrec.const 3) (primrec_pair hri hi)) (Primrec.const _)
        (primrec_zeroRhs m)) (Primrec.const []))
  exact Primrec.list_flatMap (Primrec.list_range.comp (Primrec.list_length.comp
    (primrec_expandCode.comp Primrec.snd))) hin

theorem primrec_rowConsCode :
    Primrec fun x : ℕ × List (ℕ × ℕ) × ℕ => rowConsCode m q x.1 x.2.1 x.2.2 := by
  have hri : Primrec fun x : ℕ × List (ℕ × ℕ) × ℕ => x.1 := Primrec.fst
  have hrow : Primrec fun x : ℕ × List (ℕ × ℕ) × ℕ => x.2.1 := Primrec.fst.comp Primrec.snd
  have hrhs : Primrec fun x : ℕ × List (ℕ × ℕ) × ℕ => x.2.2 := Primrec.snd.comp Primrec.snd
  have hlen : Primrec fun x : ℕ × List (ℕ × ℕ) × ℕ => (expandCode x.2.1).length :=
    Primrec.list_length.comp (primrec_expandCode.comp hrow)
  have hc : Primrec fun x : ℕ × List (ℕ × ℕ) × ℕ =>
      (⟨m / q * x.2.2 % m, Nat.mod_lt _ (NeZero.pos m)⟩ : Fin m) :=
    Primrec.fin_val_iff.mp (Primrec.nat_mod.comp (Primrec.nat_mul.comp (Primrec.const _) hrhs)
      (Primrec.const m))
  exact Primrec.list_append.comp (Primrec.list_append.comp
    ((primrec_pairConsCode m).comp hri hrow) ((primrec_chainConsCode m).comp hri hrow))
    (Primrec.list_cons.comp (primrec_constraint_tri (primrec_sigCode hri hlen hlen)
      (Primrec.const _) (Primrec.const _) hc) (Primrec.const []))

theorem primrec_varConsCode : Primrec (varConsCode m q) := by
  have hv : Primrec fun c : ℕ × ℕ => c.1 := Primrec.fst
  have hi : Primrec fun c : ℕ × ℕ => c.2 := Primrec.snd
  have hng := primrec_pair (Primrec.const 6) (primrec_pair hv hi)
  have hin : Primrec₂ fun (v i : ℕ) =>
      [Constraint.tri (sigCode' q v i) (Nat.pair 0 v) (Nat.pair 6 (Nat.pair v i)) (zeroRhs m),
       Constraint.tri (Nat.pair 6 (Nat.pair v i)) (Nat.pair 5 (Nat.pair v i)) (Nat.pair 1 0)
        (zeroRhs m)] :=
    Primrec.list_cons.comp (primrec_constraint_tri (primrec_sigCode' q hv hi)
      (primrec_pair (Primrec.const 0) hv) hng (primrec_zeroRhs m))
      (Primrec.list_cons.comp (primrec_constraint_tri hng
        (primrec_pair (Primrec.const 5) (primrec_pair hv hi)) (Primrec.const _)
        (primrec_zeroRhs m)) (Primrec.const []))
  exact Primrec.list_append.comp (Primrec.list_flatMap (Primrec.const (List.range q)) hin)
    (Primrec.list_cons.comp (primrec_constraint_tri (primrec_sigCode' q Primrec.id
      (Primrec.const q)) (Primrec.const _) (Primrec.const _) (primrec_zeroRhs m))
      (Primrec.const []))

theorem primrec_linCode : Primrec (linCode m q) :=
  Primrec.list_cons.comp (Primrec.const _) (Primrec.list_append.comp
    (Primrec.list_flatMap Primrec.snd ((primrec_rowConsCode m q).comp Primrec.snd))
    (Primrec.list_flatMap Primrec.fst ((primrec_varConsCode m q).comp Primrec.snd)))

end B0151
