module

public import B0001.CookLevin.Out

@[expose] public section

noncomputable section

namespace B0001.CL

open Turing Computability B0001.Statements.PNP B0001.Statements.Logic Classical B0001.TM2Block
open B0001.TM2Block.Cmd

attribute [local instance] Turing.FinTM2.kFin Turing.FinTM2.ΛFin Turing.FinTM2.σFin
  Turing.FinTM2.Γk₀Fin

section BoundaryFinal

variable {V : List Bool × List Bool → Bool}
  (M : TM2ComputableInPolyTime (encodingProd (encodingList Bool) (encodingList Bool)).encode
    encodingBoolBool.encode V) (q : Polynomial ℕ)

theorem bf_eval_cons (c : Cmd GR) (cs : List (Cmd GR)) (s : St GR) :
    eval (cseq (c :: cs)) s = eval (cseq cs) (eval c s) := rfl

theorem bf_eval_nil (s : St GR) : eval (cseq ([] : List (Cmd GR))) s = s := eval_emit_nil s

theorem bf_cost_cons (c : Cmd GR) (cs : List (Cmd GR)) (s : St GR) :
    cost (cseq (c :: cs)) s = cost c s + cost (cseq cs) (eval c s) := rfl

theorem bf_cost_nil (s : St GR) : cost (cseq ([] : List (Cmd GR))) s = 1 := rfl

theorem bf_rep_eval (b : Cmd GR) : ∀ (n : ℕ) (s : St GR),
    eval (cseq (List.replicate n b)) s = (eval b)^[n] s
  | 0, s => bf_eval_nil s
  | n + 1, s => by
      rw [List.replicate_succ, bf_eval_cons, bf_rep_eval b n, Function.iterate_succ_apply]

theorem bf_rep_cost (b : Cmd GR) : ∀ (n : ℕ) (s : St GR),
    cost (cseq (List.replicate n b)) s = (∑ j ∈ Finset.range n, cost b ((eval b)^[j] s)) + 1
  | 0, s => by simp [bf_cost_nil]
  | n + 1, s => by
      rw [List.replicate_succ, bf_cost_cons, bf_rep_cost b n, Finset.sum_range_succ']
      simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq]
      ring

theorem bf_sum_le (f : ℕ → ℕ) (C : ℕ) : ∀ n, (∀ j < n, f j ≤ C) →
    ∑ j ∈ Finset.range n, f j ≤ n * C
  | 0, _ => by simp
  | n + 1, h => by
      rw [Finset.sum_range_succ, add_mul, one_mul]
      have h1 := bf_sum_le f C n (fun j hj => h j (by omega))
      grind

theorem bf_cls1 {α : Type} (rs : List GR) (g : α → ℕ) (b : Bool) : ∀ (l : List α) (u : St GR),
    eval (cseq (l.map fun a => clause [(rs, g a, b)])) u =
      ⟨u.regs, u.inp, (l.flatMap fun a => clauseBits [((rs.map u.regs).sum + g a, b)]).reverse ++
        u.outr⟩
  | [], u => by cases u; simp [bf_eval_nil]
  | a :: l, u => by
      simp only [List.map_cons, bf_eval_cons]
      rw [eval_clause, bf_cls1 rs g b l]
      simp

theorem bf_cls1_cost {α : Type} (rs : List GR) (g : α → ℕ) (b : Bool) :
    ∀ (l : List α) (u : St GR),
    cost (cseq (l.map fun a => clause [(rs, g a, b)])) u =
      l.length * ((rs.map fun r => 4 * u.regs r + 2).sum + 4) + 1
  | [], u => by simp [bf_cost_nil]
  | a :: l, u => by
      simp only [List.map_cons, bf_cost_cons]
      rw [bf_cls1_cost rs g b l, cost_clause, eval_clause]
      grind

theorem bf_evalB (c δ : ℕ) (u : St GR) :
    eval (cseq [clause [([.base, .cg], c, true)], .addC .cg δ]) u =
      ⟨Function.update u.regs .cg (u.regs .cg + δ), u.inp,
        (clauseBits [(u.regs .base + u.regs .cg + c, true)]).reverse ++ u.outr⟩ := by
  rw [bf_eval_cons, bf_eval_cons, bf_eval_nil, eval_clause]
  simp only [eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]

theorem bf_costB (c δ : ℕ) (u : St GR) :
    cost (cseq [clause [([.base, .cg], c, true)], .addC .cg δ]) u =
      4 * u.regs .base + 4 * u.regs .cg + 10 := by
  rw [bf_cost_cons, bf_cost_cons, bf_cost_nil, cost_clause]
  aesop

theorem bf_iterB (k : M.tm.K) (rg : GR → ℕ) (i : List Bool) : ∀ (j c : ℕ) (o : List Bool),
    (eval (cseq [clause [([.base, .cg], cOff M.tm k none, true)], .addC .cg (cK M.tm)]))^[j]
      ⟨Function.update rg .cg c, i, o⟩ =
    ⟨Function.update rg .cg (c + j * cK M.tm), i,
      ((List.range j).flatMap fun t =>
        clauseBits [(rg .base + (c + t * cK M.tm) + cOff M.tm k none, true)]).reverse ++ o⟩ := by
  refine iter_adv _ .cg (cK M.tm) (fun c => clauseBits [(rg .base + c + cOff M.tm k none, true)])
    rg i ?_
  intro c o
  rw [bf_evalB]
  simp

theorem bf_evalK (k : M.tm.K) (u : St GR) :
    eval (boundaryK M k) u =
      ⟨Function.update u.regs .cg (u.regs .bd + slack M.tm * cK M.tm), u.inp,
        ((List.range (slack M.tm)).flatMap fun t => clauseBits
          [(u.regs .base + (u.regs .bd + t * cK M.tm) + cOff M.tm k none, true)]).reverse ++
          u.outr⟩ := by
  rw [boundaryK, bf_eval_cons, bf_eval_cons, bf_eval_nil, eval_copyR (by decide), List.map_const',
    List.length_range, bf_rep_eval, bf_iterB]

theorem bf_evalKs : ∀ (ks : List M.tm.K) (u : St GR),
    (eval (cseq (ks.map (boundaryK M))) u).outr =
        (ks.flatMap fun k => (List.range (slack M.tm)).flatMap fun t => clauseBits
          [(u.regs .base + (u.regs .bd + t * cK M.tm) + cOff M.tm k none, true)]).reverse ++
          u.outr ∧
      (eval (cseq (ks.map (boundaryK M))) u).inp = u.inp ∧
      (∀ r, r ≠ .cg → (eval (cseq (ks.map (boundaryK M))) u).regs r = u.regs r) ∧
      ((eval (cseq (ks.map (boundaryK M))) u).regs .cg = u.regs .cg ∨
        (eval (cseq (ks.map (boundaryK M))) u).regs .cg = u.regs .bd + slack M.tm * cK M.tm)
  | [], u => by simp [bf_eval_nil]
  | k :: ks, u => by
      obtain ⟨h1, h2, h3, h4⟩ := bf_evalKs ks (eval (boundaryK M k) u)
      rw [bf_evalK] at h1 h2 h3 h4
      simp only [List.map_cons, bf_eval_cons, bf_evalK]
      simp_all

def bf_body : Cmd GR := cseq [cseq ((kList M.tm).map (boundaryK M)), .add .base .w]

theorem bf_boundaryP_eq :
    boundaryP M = cseq [.clr .base, copyR .c1 .t, .addC .c1 1, .rep .c1 (bf_body M)] := rfl

theorem bf_evalBody (u : St GR) :
    (eval (bf_body M) u).outr =
        ((kList M.tm).flatMap fun k => (List.range (slack M.tm)).flatMap fun t => clauseBits
          [(u.regs .base + (u.regs .bd + t * cK M.tm) + cOff M.tm k none, true)]).reverse ++
          u.outr ∧
      (eval (bf_body M) u).inp = u.inp ∧
      (eval (bf_body M) u).regs .base = u.regs .base + u.regs .w ∧
      (∀ r, r ≠ .cg → r ≠ .base → (eval (bf_body M) u).regs r = u.regs r) ∧
      ((eval (bf_body M) u).regs .cg = u.regs .cg ∨
        (eval (bf_body M) u).regs .cg = u.regs .bd + slack M.tm * cK M.tm) := by
  obtain ⟨h1, h2, h3, h4⟩ := bf_evalKs M (kList M.tm) u
  rw [bf_body, bf_eval_cons, bf_eval_cons, bf_eval_nil]
  have e : ∀ v : St GR, eval (Cmd.add GR.base GR.w) v =
      ⟨Function.update v.regs .base (v.regs .base + v.regs .w), v.inp, v.outr⟩ := fun v => rfl
  simp_all

def bf_s3 (s : St GR) : St GR :=
  ⟨Function.update (Function.update s.regs .base 0) .c1 (s.regs .t + 1), s.inp, s.outr⟩

theorem bf_setup (s : St GR) :
    eval (.addC .c1 1) (eval (copyR .c1 .t) (eval (.clr .base) s)) = bf_s3 s := by
  rw [eval_copyR (by decide)]
  simp only [eval, bf_s3, Function.update_idem, Function.update_self,
    Function.update_of_ne (show GR.t ≠ GR.base by decide)]

theorem bf_nt_body : ¬ touches GR.c1 (bf_body M) := by
  rw [bf_body]
  refine not_touch_cseq ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro c (rfl | rfl)
  · refine not_touch_cseq ?_
    simp only [List.mem_map]
    rintro c ⟨k, -, rfl⟩
    refine not_touch_cseq ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro c (rfl | rfl)
    · simp [copyR, touches]
    · refine not_touch_cseq ?_
      simp only [List.mem_map, List.mem_range]
      rintro c ⟨j, -, rfl⟩
      refine not_touch_cseq ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro c (rfl | rfl)
      · exact not_touch_clause (by simp)
      · simp [touches]
  · simp [touches]

def bf_rowBits (W D j : ℕ) : List Bool :=
  (kList M.tm).flatMap fun k => (List.range (slack M.tm)).flatMap fun t =>
    clauseBits [(j * W + (D + t * cK M.tm) + cOff M.tm k none, true)]

abbrev bf_inv (s : St GR) (t : ℕ) (u : St GR) : Prop :=
  u.regs .base = t * s.regs .w ∧ u.inp = s.inp ∧
    (∀ r, r ≠ .cg → r ≠ .base → u.regs r = (bf_s3 s).regs r) ∧
    (u.regs .cg = s.regs .cg ∨ u.regs .cg = s.regs .bd + slack M.tm * cK M.tm)

theorem bf_iter (s : St GR) (j : ℕ) :
    bf_inv M s j ((eval (bf_body M))^[j] (bf_s3 s)) ∧
      ((eval (bf_body M))^[j] (bf_s3 s)).outr =
        ((List.range j).flatMap fun i => bf_rowBits M (s.regs .w) (s.regs .bd) i).reverse ++
          s.outr := by
  have hw : (bf_s3 s).regs .w = s.regs .w := by simp [bf_s3]
  have hd : (bf_s3 s).regs .bd = s.regs .bd := by simp [bf_s3]
  have hc : (bf_s3 s).regs .cg = s.regs .cg := by simp [bf_s3]
  have hb : ∀ t u, bf_inv M s t u → bf_inv M s (t + 1) (eval (bf_body M) u) ∧
      (eval (bf_body M) u).outr = (bf_rowBits M (s.regs .w) (s.regs .bd) t).reverse ++ u.outr := by
    intro t u hu
    obtain ⟨i1, i2, i3, i4⟩ := hu
    obtain ⟨b1, b2, b3, b4, b5⟩ := bf_evalBody M u
    have uw : u.regs .w = s.regs .w := by rw [i3 .w (by decide) (by decide), hw]
    have ud : u.regs .bd = s.regs .bd := by rw [i3 .bd (by decide) (by decide), hd]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [b3, i1, uw]; ring
    · rw [b2, i2]
    · intro r h1 h2; rw [b4 r h1 h2, i3 r h1 h2]
    · rcases b5 with b5 | b5
      · rw [b5]; exact i4
      · right; rw [b5, ud]
    · rw [b1, i1, ud]; rfl
  have h0 : bf_inv M s 0 (bf_s3 s) :=
    ⟨by simp [bf_s3], rfl, fun r _ _ => rfl, Or.inl hc⟩
  obtain ⟨k1, k2⟩ := iter_idx (bf_body M) (bf_inv M s) (bf_rowBits M (s.regs .w) (s.regs .bd))
    hb j 0 (bf_s3 s) h0
  rw [Nat.zero_add] at k1
  refine ⟨k1, ?_⟩
  rw [k2]
  simp only [Nat.zero_add]
  rfl

theorem bf_evalBoundary (s : St GR) :
    eval (boundaryP M) s =
      ⟨Function.update ((eval (bf_body M))^[s.regs .t + 1] (bf_s3 s)).regs .c1 0,
      ((eval (bf_body M))^[s.regs .t + 1] (bf_s3 s)).inp,
      ((eval (bf_body M))^[s.regs .t + 1] (bf_s3 s)).outr⟩ := by
  rw [bf_boundaryP_eq, bf_eval_cons, bf_eval_cons, bf_eval_cons, bf_eval_cons, bf_eval_nil,
    bf_setup, eval_rep _ _ (bf_nt_body M)]
  rfl

theorem bf_filt (a : ℕ) : ∀ n : ℕ,
    (List.range (a + n)).filter (a ≤ ·) = (List.range n).map (fun j => a + j)
  | 0 => by simp [List.filter_eq_nil_iff]
  | n + 1 => by
      simp only [← Nat.add_assoc, List.range_succ, List.filter_append, List.map_append]
      rw [bf_filt a n]
      simp

theorem bf_filter (H S : ℕ) (h : S ≤ H) :
    (List.range H).filter (H - S ≤ ·) = (List.range S).map (fun j => H - S + j) := by
  have e := bf_filt (H - S) S
  rwa [Nat.sub_add_cancel h] at e

theorem bf_boundaryCl_enc (T H : ℕ) (hS : slack M.tm ≤ H) :
    encG M.tm H (boundaryCl M.tm T H) =
      (List.range (T + 1)).flatMap fun r =>
        bf_rowBits M (Wd M.tm H) ((H - slack M.tm) * cK M.tm) r := by
  rw [boundaryCl, encG_flatMap]
  congr 1
  funext r
  rw [encG_flatMap, bf_rowBits]
  congr 1
  funext k
  rw [bf_filter H (slack M.tm) hS]
  simp only [encG, List.flatMap_map, List.map_cons, List.map_nil, ν, add_mul]

theorem out_boundaryP : OutBoundaryP M := by
  intro T H s hT hW hD hS s'
  obtain ⟨⟨k1, k2, k3, k4⟩, k5⟩ := bf_iter M s (s.regs .t + 1)
  have hs' : s' = _ := bf_evalBoundary M s
  rw [hs']
  refine ⟨?_, k2, ?_⟩
  · dsimp only
    rw [k5, bf_boundaryCl_enc M T H hS, hT, hW, hD]
  · intro r h1 h2 h3
    dsimp only
    rw [Function.update_of_ne h2, k3 r h1 h3]
    simp [bf_s3, Function.update_of_ne h2, Function.update_of_ne h3]

def bf_vf (k : M.tm.K) (e : Option (M.tm.Γ k)) : List (Option (M.tm.Γ k)) :=
  (vlist M.tm k).filter (· ≠ e)

theorem bf_vf_eq (k : M.tm.K) (e : Option (M.tm.Γ k)) :
    (vset M.tm k).toList.filter (· ≠ e) = bf_vf M k e := rfl

theorem bf_vf_len (k : M.tm.K) (e : Option (M.tm.Γ k)) : (bf_vf M k e).length ≤ NV M.tm := by
  refine le_trans (List.length_filter_le _ _) ?_
  simp only [vlist, Finset.length_toList, NV]
  exact Finset.le_sup (f := fun k => (vset M.tm k).card) (Finset.mem_univ k)

theorem bf_finCls (k : M.tm.K) (e : Option (M.tm.Γ k)) (u : St GR) :
    eval (finCls M k e) u = ⟨u.regs, u.inp, ((bf_vf M k e).flatMap fun a =>
      clauseBits [(u.regs .base + u.regs .cg + cOff M.tm k a, false)]).reverse ++ u.outr⟩ := by
  rw [finCls, bf_cls1]
  simp only [bf_vf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]

theorem bf_finCls_cost (k : M.tm.K) (e : Option (M.tm.Γ k)) (u : St GR) :
    cost (finCls M k e) u =
      (bf_vf M k e).length * (4 * u.regs .base + 4 * u.regs .cg + 8) + 1 := by
  rw [finCls, bf_cls1_cost]
  simp only [bf_vf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

theorem bf_cost_copyR (d src : GR) (h : d ≠ src) (st : St GR) :
    cost (copyR d src) st = 2 * st.regs d + 1 + (4 * st.regs src + 2) := by
  simp only [copyR, cost, eval, Function.update_of_ne (Ne.symm h)]

theorem bf_nt_fbody (k : M.tm.K) :
    ¬ touches GR.c1 (cseq [finCls M k none, .addC .cg (cK M.tm)]) := by
  refine not_touch_cseq ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro c (rfl | rfl)
  · refine not_touch_cseq ?_
    simp only [List.mem_map]
    rintro c ⟨a, -, rfl⟩
    exact not_touch_clause (by simp)
  · simp [touches]

theorem bf_iterF (k : M.tm.K) (rg : GR → ℕ) (i : List Bool) : ∀ (j c : ℕ) (o : List Bool),
    (eval (cseq [finCls M k none, .addC .cg (cK M.tm)]))^[j] ⟨Function.update rg .cg c, i, o⟩ =
    ⟨Function.update rg .cg (c + j * cK M.tm), i,
      ((List.range j).flatMap fun t => (bf_vf M k none).flatMap fun a =>
        clauseBits [(rg .base + (c + t * cK M.tm) + cOff M.tm k a, false)]).reverse ++ o⟩ := by
  refine iter_adv _ .cg (cK M.tm) (fun c => (bf_vf M k none).flatMap fun a =>
    clauseBits [(rg .base + c + cOff M.tm k a, false)]) rg i ?_
  intro c o
  rw [bf_eval_cons, bf_eval_cons, bf_eval_nil, bf_finCls]
  simp only [eval, Function.update_idem, Function.update_self,
    Function.update_of_ne (show GR.base ≠ GR.cg by decide)]

theorem bf_iterF' (k : M.tm.K) (w : St GR) (j : ℕ) :
    (eval (cseq [finCls M k none, .addC .cg (cK M.tm)]))^[j] w =
    ⟨Function.update w.regs .cg (w.regs .cg + j * cK M.tm), w.inp,
      ((List.range j).flatMap fun t => (bf_vf M k none).flatMap fun a =>
        clauseBits [(w.regs .base + (w.regs .cg + t * cK M.tm) + cOff M.tm k a, false)]).reverse ++
        w.outr⟩ := by
  have h := bf_iterF M k w.regs w.inp j (w.regs .cg) w.outr
  simp_all

def bf_u5s (k : M.tm.K) (u : St GR) : St GR :=
  eval (.subC .c1 1) (eval (copyR .c1 .h) (eval (.addC .cg (cK M.tm))
    (eval (finCls M k ((hcfg M).stk k)[0]?) (eval (.clr .cg) u))))

theorem bf_u5 (k : M.tm.K) (u : St GR) :
    (bf_u5s M k u).regs .cg = cK M.tm ∧ (bf_u5s M k u).regs .c1 = u.regs .h - 1 ∧
      (∀ r, r ≠ .cg → r ≠ .c1 → (bf_u5s M k u).regs r = u.regs r) ∧ (bf_u5s M k u).inp = u.inp ∧
      (bf_u5s M k u).outr = ((bf_vf M k ((hcfg M).stk k)[0]?).flatMap fun a =>
        clauseBits [(u.regs .base + cOff M.tm k a, false)]).reverse ++ u.outr := by
  simp only [bf_u5s]
  rw [eval_copyR (by decide), bf_finCls]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [eval]
  · simp [eval]
  · intro r h1 h2
    simp [eval, h1, h2]
  all_goals rfl

def bf_fbits (b h : ℕ) (k : M.tm.K) : List Bool :=
  ((bf_vf M k ((hcfg M).stk k)[0]?).flatMap fun a => clauseBits [(b + cOff M.tm k a, false)]) ++
    (List.range (h - 1)).flatMap fun t => (bf_vf M k none).flatMap fun a =>
      clauseBits [(b + (cK M.tm + t * cK M.tm) + cOff M.tm k a, false)]

theorem bf_evalFK (k : M.tm.K) (u : St GR) :
    (eval (finalK M k) u).outr = (bf_fbits M (u.regs .base) (u.regs .h) k).reverse ++ u.outr ∧
      (eval (finalK M k) u).inp = u.inp ∧
      (∀ r, r ≠ .cg → r ≠ .c1 → (eval (finalK M k) u).regs r = u.regs r) ∧
      (eval (finalK M k) u).regs .cg = cK M.tm + (u.regs .h - 1) * cK M.tm ∧
      (eval (finalK M k) u).regs .c1 = 0 := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := bf_u5 M k u
  have hsplit : eval (finalK M k) u =
      eval (.rep .c1 (cseq [finCls M k none, .addC .cg (cK M.tm)])) (bf_u5s M k u) := by rfl
  rw [hsplit, eval_rep _ _ (bf_nt_fbody M k), bf_iterF', e1, e2]
  refine ⟨?_, e4, ?_, ?_, ?_⟩
  · dsimp only
    rw [e5, bf_fbits, e3 .base (by decide) (by decide), List.reverse_append, List.append_assoc]
  all_goals simp_all

theorem bf_evalFKs : ∀ (ks : List M.tm.K) (u : St GR),
    (eval (cseq (ks.map (finalK M))) u).outr =
        (ks.flatMap fun k => bf_fbits M (u.regs .base) (u.regs .h) k).reverse ++ u.outr ∧
      (eval (cseq (ks.map (finalK M))) u).inp = u.inp
  | [], u => by simp [bf_eval_nil]
  | k :: ks, u => by
      obtain ⟨a1, a2, a3, -, -⟩ := bf_evalFK M k u
      obtain ⟨h1, h2⟩ := bf_evalFKs ks (eval (finalK M k) u)
      aesop

theorem bf_e1 (t : ℕ) : (t + 1) * cK M.tm = cK M.tm + t * cK M.tm := by ring

theorem bf_fbits_enc (T H : ℕ) (k : M.tm.K) :
    bf_fbits M (T * Wd M.tm (H + 1)) (H + 1) k =
      encG M.tm (H + 1) ((List.range (H + 1)).flatMap fun i =>
        (bf_vf M k ((hcfg M).stk k)[i]?).map fun a => [(D.cell T k i a, false)]) := by
  have hn : ∀ t : ℕ, bf_vf M k ((hcfg M).stk k)[t + 1]? = bf_vf M k none := by
    intro t
    have hl : ((hcfg M).stk k).length ≤ 1 := halt_len M [outA M true] k
    rw [List.getElem?_eq_none (by omega)]
  rw [encG_flatMap, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, bf_fbits]
  simp only [Nat.succ_eq_add_one, hn, Nat.add_sub_cancel, encG, List.flatMap_map, List.map_cons,
    List.map_nil, ν, Nat.zero_mul, Nat.add_zero, bf_e1]

theorem out_finalP : OutFinalP M := by
  intro T H s hb hh hH s'
  obtain ⟨H', rfl⟩ : ∃ H', H = H' + 1 := ⟨H - 1, by omega⟩
  have hs' : s' = eval (finalP M) s := rfl
  rw [hs', finalP, bf_eval_cons, bf_eval_cons, bf_eval_nil, bf_cls1]
  refine ⟨?_, (bf_evalFKs M (kList M.tm) _).2⟩
  rw [(bf_evalFKs M (kList M.tm) _).1]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  rw [hb, hh, finalCl, encG_append, encG_flatMap, List.reverse_append, List.append_assoc]
  simp only [bf_vf_eq, ← bf_fbits_enc]
  simp only [encG, List.flatMap_map, List.map_cons, List.map_nil, ν]

theorem bf_regs_le (B x κ C : ℕ) (hx : x ≤ (B + 1) * (B + 1) + κ) :
    x ≤ (C + 1 + κ) * (B + 1) ^ 4 := by
  have hX : 1 ≤ B + 1 := by omega
  have h1 : (B + 1) * (B + 1) ≤ (B + 1) ^ 4 := by
    rw [← pow_two]; exact Nat.pow_le_pow_right hX (by norm_num)
  have h2 : κ ≤ κ * (B + 1) ^ 4 := Nat.le_mul_of_pos_right κ (by positivity)
  grind

theorem bf_arD (B T L S κ G : ℕ) (hT : T ≤ B) (hG : G = B * B + B + κ) :
    9 * B + 8 + (T + 1) * (L * (6 * G + 5 + S * (8 * G + 10)) + 1 + (4 * G + 3)) ≤
      (9 + (11 * L + 18 * L * S + 8) * (1 + κ) + 1 + κ) * (B + 1) ^ 4 := by
  have hX : 1 ≤ B + 1 := by omega
  have hCb : L * (6 * G + 5 + S * (8 * G + 10)) + 1 + (4 * G + 3) ≤
      (11 * L + 18 * L * S + 8) * (G + 1) := by grind
  have hG1 : G + 1 ≤ (1 + κ) * (B + 1) ^ 2 := by
    have : G + 1 + (B + κ * B * B + 2 * κ * B) = (1 + κ) * (B + 1) ^ 2 := by rw [hG]; ring
    omega
  have h1 : (T + 1) * (L * (6 * G + 5 + S * (8 * G + 10)) + 1 + (4 * G + 3)) ≤
      (B + 1) * ((11 * L + 18 * L * S + 8) * ((1 + κ) * (B + 1) ^ 2)) :=
    Nat.mul_le_mul (by omega) (le_trans hCb (Nat.mul_le_mul le_rfl hG1))
  have h2 : (B + 1) * ((11 * L + 18 * L * S + 8) * ((1 + κ) * (B + 1) ^ 2)) =
      (11 * L + 18 * L * S + 8) * (1 + κ) * (B + 1) ^ 3 := by ring
  have h3 : (B + 1) ^ 3 ≤ (B + 1) ^ 4 := Nat.pow_le_pow_right hX (by norm_num)
  have h4 : (B + 1) ^ 1 ≤ (B + 1) ^ 4 := Nat.pow_le_pow_right hX (by norm_num)
  rw [pow_one] at h4
  have h5 := Nat.mul_le_mul (le_refl ((11 * L + 18 * L * S + 8) * (1 + κ))) h3
  grind

theorem bf_costK (k : M.tm.K) (u : St GR) (G : ℕ) (hb : u.regs .base ≤ G) (hc : u.regs .cg ≤ G)
    (hd : u.regs .bd + slack M.tm * cK M.tm ≤ G) :
    cost (boundaryK M k) u ≤ 6 * G + 5 + slack M.tm * (8 * G + 10) := by
  rw [boundaryK, bf_cost_cons, bf_cost_cons, bf_cost_nil, bf_cost_copyR _ _ (by decide),
    eval_copyR (by decide), List.map_const', List.length_range, bf_rep_cost]
  have hsum : (∑ j ∈ Finset.range (slack M.tm),
      cost (cseq [clause [([.base, .cg], cOff M.tm k none, true)], .addC .cg (cK M.tm)])
        ((eval (cseq [clause [([.base, .cg], cOff M.tm k none, true)], .addC .cg (cK M.tm)]))^[j]
          ⟨Function.update u.regs .cg (u.regs .bd), u.inp, u.outr⟩)) ≤
      slack M.tm * (8 * G + 10) := by
    apply bf_sum_le
    intro j hj
    rw [bf_iterB, bf_costB]
    simp only [Function.update_of_ne (show GR.base ≠ GR.cg by decide), Function.update_self]
    have : j * cK M.tm ≤ slack M.tm * cK M.tm := Nat.mul_le_mul (le_of_lt hj) le_rfl
    omega
  omega

theorem bf_costKs (G : ℕ) : ∀ (ks : List M.tm.K) (u : St GR), u.regs .base ≤ G →
    u.regs .cg ≤ G → u.regs .bd + slack M.tm * cK M.tm ≤ G →
    cost (cseq (ks.map (boundaryK M))) u ≤ ks.length * (6 * G + 5 + slack M.tm * (8 * G + 10)) + 1
  | [], u, _, _, _ => by simp [bf_cost_nil]
  | k :: ks, u, hb, hc, hd => by
      rw [List.map_cons, bf_cost_cons, List.length_cons, add_mul, one_mul]
      have h1 := bf_costK M k u G hb hc hd
      have h2 := bf_costKs G ks (eval (boundaryK M k) u)
        (by rw [bf_evalK]; simp_all)
        (by rw [bf_evalK]; simpa only [Function.update_self] using hd)
        (by rw [bf_evalK]; simp_all)
      omega

theorem bf_costBody (u : St GR) (G : ℕ) (hb : u.regs .base ≤ G) (hc : u.regs .cg ≤ G)
    (hd : u.regs .bd + slack M.tm * cK M.tm ≤ G) (hw : u.regs .w ≤ G) :
    cost (bf_body M) u ≤
      (kList M.tm).length * (6 * G + 5 + slack M.tm * (8 * G + 10)) + 1 + (4 * G + 3) := by
  rw [bf_body, bf_cost_cons, bf_cost_cons, bf_cost_nil]
  have h1 := bf_costKs M G (kList M.tm) u hb hc hd
  have h2 : cost (Cmd.add GR.base GR.w) (eval (cseq ((kList M.tm).map (boundaryK M))) u) =
      4 * u.regs .w + 2 := by
    show 4 * (eval _ u).regs .w + 2 = _
    rw [(bf_evalKs M (kList M.tm) u).2.2.1 .w (by decide)]
  omega

theorem pb_boundaryP : PhaseBound (boundaryP M) := by
  refine ⟨9 + (11 * (kList M.tm).length + 18 * (kList M.tm).length * slack M.tm + 8) *
    (1 + slack M.tm * cK M.tm) + 1 + slack M.tm * cK M.tm, fun s B hB => ?_⟩
  have hT := hB .t
  have hW := hB .w
  have hD := hB .bd
  have hC := hB .cg
  have h3w : (bf_s3 s).regs .w = s.regs .w := by simp [bf_s3]
  have h3d : (bf_s3 s).regs .bd = s.regs .bd := by simp [bf_s3]
  refine ⟨?_, ?_⟩
  · rw [bf_boundaryP_eq, bf_cost_cons, bf_cost_cons, bf_cost_cons, bf_cost_cons, bf_cost_nil,
      bf_setup, cost_rep _ _ (bf_nt_body M), bf_cost_copyR _ _ (by decide)]
    have hs3 : (bf_s3 s).regs .c1 = s.regs .t + 1 := by simp [bf_s3]
    have c1 : cost (Cmd.clr GR.base) s = 2 * s.regs .base + 1 := rfl
    have c2 : cost (Cmd.addC GR.c1 1) (eval (copyR .c1 .t) (eval (.clr .base) s)) = 1 := rfl
    have p1 : (eval (Cmd.clr GR.base) s).regs .c1 = s.regs .c1 := by simp [eval]
    have p2 : (eval (Cmd.clr GR.base) s).regs .t = s.regs .t := by simp [eval]
    rw [c1, c2, p1, p2, hs3]
    have hsum : (∑ j ∈ Finset.range (s.regs .t + 1),
        cost (bf_body M) ((eval (bf_body M))^[j] (bf_s3 s))) ≤
        (s.regs .t + 1) * ((kList M.tm).length *
          (6 * (B * B + B + slack M.tm * cK M.tm) + 5 +
            slack M.tm * (8 * (B * B + B + slack M.tm * cK M.tm) + 10)) + 1 +
          (4 * (B * B + B + slack M.tm * cK M.tm) + 3)) := by
      apply bf_sum_le
      intro j hj
      obtain ⟨⟨i1, -, i3, i4⟩, -⟩ := bf_iter M s j
      have hjB : j ≤ B := by omega
      have hjw : j * s.regs .w ≤ B * B := Nat.mul_le_mul hjB hW
      apply bf_costBody M _ _
      all_goals grind
    have key := bf_arD B (s.regs .t) (kList M.tm).length (slack M.tm) (slack M.tm * cK M.tm)
      (B * B + B + slack M.tm * cK M.tm) hT rfl
    grind
  · intro r
    rw [bf_evalBoundary]
    obtain ⟨⟨i1, -, i3, i4⟩, -⟩ := bf_iter M s (s.regs .t + 1)
    have hBB : B + 1 ≤ (B + 1) * (B + 1) := Nat.le_mul_of_pos_right _ (by omega)
    apply bf_regs_le
    dsimp only
    by_cases h1 : r = .c1
    · subst h1; rw [Function.update_self]; omega
    · rw [Function.update_of_ne h1]
      by_cases h2 : r = .base
      · subst h2; rw [i1]
        have := Nat.mul_le_mul (show s.regs .t + 1 ≤ B + 1 by omega)
          (show s.regs .w ≤ B + 1 by omega)
        omega
      · by_cases h3 : r = .cg
        · subst h3; rcases i4 with h | h <;> rw [h] <;> omega
        · rw [i3 r h3 h2]
          simp only [bf_s3, Function.update_of_ne h1, Function.update_of_ne h2]
          grind

theorem bf_costFbody (k : M.tm.K) (w : St GR) :
    cost (cseq [finCls M k none, .addC .cg (cK M.tm)]) w =
      (bf_vf M k none).length * (4 * w.regs .base + 4 * w.regs .cg + 8) + 3 := by
  rw [bf_cost_cons, bf_cost_cons, bf_cost_nil, bf_finCls_cost]
  simp only [cost]

theorem bf_costFK (k : M.tm.K) (u : St GR) (G : ℕ) (hG : ∀ r, u.regs r ≤ G) :
    cost (finalK M k) u ≤ 9 * G + 9 + NV M.tm * (4 * G + 8) +
      G * (NV M.tm * (4 * G + 4 * (cK M.tm + G * cK M.tm) + 8) + 3) := by
  obtain ⟨e1, e2, e3, -, -⟩ := bf_u5 M k u
  have hsplit : cost (finalK M k) u = cost (.clr .cg) u +
      (cost (finCls M k ((hcfg M).stk k)[0]?) (eval (.clr .cg) u) + (1 +
      (cost (copyR .c1 .h) (eval (.addC .cg (cK M.tm)) (eval (finCls M k ((hcfg M).stk k)[0]?)
        (eval (.clr .cg) u))) + (1 +
      (cost (.rep .c1 (cseq [finCls M k none, .addC .cg (cK M.tm)])) (bf_u5s M k u) + 1))))) := by
    rfl
  have hsum : (∑ j ∈ Finset.range (u.regs .h - 1),
      cost (cseq [finCls M k none, .addC .cg (cK M.tm)])
        ((eval (cseq [finCls M k none, .addC .cg (cK M.tm)]))^[j] (bf_u5s M k u))) ≤
      (u.regs .h - 1) * (NV M.tm * (4 * G + 4 * (cK M.tm + G * cK M.tm) + 8) + 3) := by
    apply bf_sum_le
    intro j hj
    rw [bf_iterF', bf_costFbody]
    dsimp only
    rw [Function.update_of_ne (show GR.base ≠ GR.cg by decide), Function.update_self, e1,
      e3 .base (by decide) (by decide)]
    have hl := bf_vf_len M k none
    have hb := hG .base
    have hh := hG .h
    have h1 : j * cK M.tm ≤ G * cK M.tm := Nat.mul_le_mul (by omega) le_rfl
    have h2 : 4 * u.regs .base + 4 * (cK M.tm + j * cK M.tm) + 8 ≤
        4 * G + 4 * (cK M.tm + G * cK M.tm) + 8 := by omega
    have h3 := Nat.mul_le_mul hl h2
    omega
  rw [hsplit, cost_rep _ _ (bf_nt_fbody M k), e2, bf_finCls_cost, bf_cost_copyR _ _ (by decide)]
  have p1 : (eval (Cmd.clr GR.cg) u).regs .base = u.regs .base := by simp [eval]
  have p2 : (eval (Cmd.clr GR.cg) u).regs .cg = 0 := by simp [eval]
  have p3 : (eval (.addC .cg (cK M.tm)) (eval (finCls M k ((hcfg M).stk k)[0]?)
      (eval (.clr .cg) u))).regs .c1 = u.regs .c1 := by
    rw [bf_finCls]; simp [eval]
  have p4 : (eval (.addC .cg (cK M.tm)) (eval (finCls M k ((hcfg M).stk k)[0]?)
      (eval (.clr .cg) u))).regs .h = u.regs .h := by
    rw [bf_finCls]; simp [eval]
  have c0 : cost (Cmd.clr GR.cg) u = 2 * u.regs .cg + 1 := rfl
  rw [p1, p2, p3, p4, c0]
  have hl0 := bf_vf_len M k ((hcfg M).stk k)[0]?
  have f1 : (bf_vf M k ((hcfg M).stk k)[0]?).length * (4 * u.regs .base + 4 * 0 + 8) ≤
      NV M.tm * (4 * G + 8) :=
    Nat.mul_le_mul hl0 (by have := hG .base; omega)
  have f2 : (u.regs .h - 1) * (NV M.tm * (4 * G + 4 * (cK M.tm + G * cK M.tm) + 8) + 3) ≤
      G * (NV M.tm * (4 * G + 4 * (cK M.tm + G * cK M.tm) + 8) + 3) :=
    Nat.mul_le_mul (by have := hG .h; omega) le_rfl
  grind

theorem bf_boundFKs (B G : ℕ) (hBG : cK M.tm + B * cK M.tm ≤ G) :
    ∀ (ks : List M.tm.K) (u : St GR), (∀ r, u.regs r ≤ G) → u.regs .h ≤ B →
    (∀ r, (eval (cseq (ks.map (finalK M))) u).regs r ≤ G) ∧
      cost (cseq (ks.map (finalK M))) u ≤ ks.length * (9 * G + 9 + NV M.tm * (4 * G + 8) +
        G * (NV M.tm * (4 * G + 4 * (cK M.tm + G * cK M.tm) + 8) + 3)) + 1
  | [], u, hu, _ => by aesop
  | k :: ks, u, hu, hh => by
      obtain ⟨-, -, a3, a4, a5⟩ := bf_evalFK M k u
      have hv : ∀ r, (eval (finalK M k) u).regs r ≤ G := by
        intro r
        by_cases h1 : r = .cg
        · subst h1; rw [a4]
          have : (u.regs .h - 1) * cK M.tm ≤ B * cK M.tm := Nat.mul_le_mul (by omega) le_rfl
          omega
        · by_cases h2 : r = .c1
          all_goals simp_all
      have hvh : (eval (finalK M k) u).regs .h ≤ B := by simp_all
      obtain ⟨i1, i2⟩ := bf_boundFKs B G hBG ks (eval (finalK M k) u) hv hvh
      refine ⟨?_, ?_⟩
      · simp only [List.map_cons, bf_eval_cons]; exact i1
      · rw [List.map_cons, bf_cost_cons, List.length_cons, add_mul, one_mul]
        have := bf_costFK M k u G hu
        omega

theorem bf_arF (B NC L NV c G : ℕ) (hG : G = B + c + B * c) :
    NC * (4 * B + 6) + 1 + (L * (9 * G + 9 + NV * (4 * G + 8) +
      G * (NV * (4 * G + 4 * (c + G * c) + 8) + 3)) + 1 + 1) ≤
      ((6 * NC + 3) + L * (21 + 24 * NV + 8 * NV * c) * (1 + c) ^ 2 + (1 + c)) * (B + 1) ^ 4 := by
  have hX : 1 ≤ B + 1 := by omega
  have hCF : 9 * G + 9 + NV * (4 * G + 8) + G * (NV * (4 * G + 4 * (c + G * c) + 8) + 3) ≤
      (21 + 24 * NV + 8 * NV * c) * (G + 1) ^ 2 := by grind
  have e1 : G + 1 = (1 + c) * (B + 1) := by rw [hG]; ring
  have h2 : (21 + 24 * NV + 8 * NV * c) * (G + 1) ^ 2 =
      (21 + 24 * NV + 8 * NV * c) * (1 + c) ^ 2 * (B + 1) ^ 2 := by rw [e1]; ring
  have h3 : NC * (4 * B + 6) + 3 ≤ (6 * NC + 3) * (B + 1) := by grind
  have h4 : (B + 1) ^ 1 ≤ (B + 1) ^ 4 := Nat.pow_le_pow_right hX (by norm_num)
  rw [pow_one] at h4
  have h5 : (B + 1) ^ 2 ≤ (B + 1) ^ 4 := Nat.pow_le_pow_right hX (by norm_num)
  have h6 : (6 * NC + 3) * (B + 1) ≤ (6 * NC + 3) * (B + 1) ^ 4 := Nat.mul_le_mul le_rfl h4
  have h7 : L * (9 * G + 9 + NV * (4 * G + 8) + G * (NV * (4 * G + 4 * (c + G * c) + 8) + 3)) ≤
      L * ((21 + 24 * NV + 8 * NV * c) * (1 + c) ^ 2 * (B + 1) ^ 2) :=
    Nat.mul_le_mul le_rfl (le_trans hCF h2.le)
  grind

theorem bf_arF2 (B c x C : ℕ) (hx : x ≤ B + c + B * c) : x ≤ (C + (1 + c)) * (B + 1) ^ 4 := by grind

theorem bf_cost_ctrl (p : Option M.tm.Λ × M.tm.σ → Bool) (s : St GR) :
    cost (cseq ((((Finset.univ : Finset (Option M.tm.Λ × M.tm.σ)).toList).filter p).map
      fun lv => clause [([.base], idxC M.tm lv, false)])) s ≤
      NC M.tm * (4 * s.regs .base + 6) + 1 := by
  rw [bf_cls1_cost]
  have h1 : (((Finset.univ : Finset (Option M.tm.Λ × M.tm.σ)).toList).filter p).length ≤
      NC M.tm := by
    have := List.length_filter_le p (Finset.univ : Finset (Option M.tm.Λ × M.tm.σ)).toList
    rw [Finset.length_toList, Finset.card_univ] at this
    exact this
  simp_all

theorem bf_ctrl_regs (p : Option M.tm.Λ × M.tm.σ → Bool) (s : St GR) :
    (eval (cseq ((((Finset.univ : Finset (Option M.tm.Λ × M.tm.σ)).toList).filter p).map
      fun lv => clause [([.base], idxC M.tm lv, false)])) s).regs = s.regs := by
  rw [bf_cls1]

theorem bf_pbF_core (c₀ : Cmd GR) (hc₀ : ∀ s, (eval c₀ s).regs = s.regs)
    (hcost : ∀ s, cost c₀ s ≤ NC M.tm * (4 * s.regs .base + 6) + 1) :
    PhaseBound (cseq [c₀, cseq ((kList M.tm).map (finalK M))]) := by
  refine ⟨(6 * NC M.tm + 3) + (kList M.tm).length * (21 + 24 * NV M.tm + 8 * NV M.tm * cK M.tm) *
    (1 + cK M.tm) ^ 2 + (1 + cK M.tm), fun s B hB => ?_⟩
  have hG : ∀ r, (eval c₀ s).regs r ≤ B + cK M.tm + B * cK M.tm := fun r => by
    rw [hc₀]; have := hB r; omega
  have hh : (eval c₀ s).regs .h ≤ B := by rw [hc₀]; exact hB .h
  obtain ⟨b1, b2⟩ := bf_boundFKs M B (B + cK M.tm + B * cK M.tm) (by omega) (kList M.tm)
    (eval c₀ s) hG hh
  refine ⟨?_, ?_⟩
  · rw [bf_cost_cons, bf_cost_cons, bf_cost_nil]
    have h1 := hcost s
    have h2 : NC M.tm * (4 * s.regs .base + 6) ≤ NC M.tm * (4 * B + 6) :=
      Nat.mul_le_mul le_rfl (by have := hB .base; omega)
    have h3 := bf_arF B (NC M.tm) (kList M.tm).length (NV M.tm) (cK M.tm)
      (B + cK M.tm + B * cK M.tm) rfl
    omega
  · intro r
    rw [bf_eval_cons, bf_eval_cons, bf_eval_nil]
    exact bf_arF2 B (cK M.tm) _ _ (b1 r)

theorem pb_finalP : PhaseBound (finalP M) :=
  bf_pbF_core M _ (fun s => bf_ctrl_regs M _ s) (fun s => bf_cost_ctrl M _ s)

end BoundaryFinal

end B0001.CL
