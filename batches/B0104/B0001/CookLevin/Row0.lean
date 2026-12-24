module

public import B0001.CookLevin.Out

@[expose] public section

noncomputable section

namespace B0001.CL

open Turing Computability B0001.Statements.PNP B0001.Statements.Logic Classical B0001.TM2Block
open B0001.TM2Block.Cmd

attribute [local instance] Turing.FinTM2.kFin Turing.FinTM2.ΛFin Turing.FinTM2.σFin
  Turing.FinTM2.Γk₀Fin

section CLRow0

variable {V : List Bool × List Bool → Bool}
  (M : TM2ComputableInPolyTime (encodingProd (encodingList Bool) (encodingList Bool)).encode
    encodingBoolBool.encode V) (q : Polynomial ℕ)

theorem r0_cost_cons (c : Cmd GR) (cs : List (Cmd GR)) (s : St GR) :
    cost (cseq (c :: cs)) s = cost c s + cost (cseq cs) (eval c s) := rfl

theorem r0_cost_nil (s : St GR) : cost (cseq ([] : List (Cmd GR))) s = 1 := rfl

theorem r0_eval_cons (c : Cmd GR) (cs : List (Cmd GR)) (s : St GR) :
    eval (cseq (c :: cs)) s = eval (cseq cs) (eval c s) := rfl

theorem r0_eval_nil (s : St GR) : eval (cseq ([] : List (Cmd GR))) s = s := eval_emit_nil s

theorem r0_eval_clr (x : GR) (t : St GR) :
    eval (Cmd.clr x) t = ⟨Function.update t.regs x 0, t.inp, t.outr⟩ := rfl

theorem r0_cost_copyR {d src : GR} (h : d ≠ src) (t : St GR) :
    cost (copyR d src) t = 2 * t.regs d + 1 + (4 * t.regs src + 2) := by
  show 2 * t.regs d + 1 + (4 * Function.update t.regs d 0 src + 2) = _
  rw [Function.update_of_ne (Ne.symm h)]

theorem r0_copyR_inv {d src : GR} (h : d ≠ src) (B : ℕ) (t : St GR) (ht : ∀ r, t.regs r ≤ B) :
    cost (copyR d src) t ≤ 6 * B + 3 ∧ ∀ r, (eval (copyR d src) t).regs r ≤ B := by
  refine ⟨?_, fun r => ?_⟩
  · rw [r0_cost_copyR h]
    grind
  · rw [eval_copyR h]
    grind

theorem r0_clr_inv (x : GR) (N : ℕ) (t : St GR) (ht : ∀ r, t.regs r ≤ N) :
    ∀ r, (eval (Cmd.clr x) t).regs r ≤ N := by
  intro r
  rw [r0_eval_clr]
  grind

theorem r0_iter_subC (r : GR) : ∀ (j : ℕ) (s : St GR),
    (eval (Cmd.subC r 1))^[j] s = ⟨Function.update s.regs r (s.regs r - j), s.inp, s.outr⟩
  | 0, s => by simp
  | j + 1, s => by
      rw [Function.iterate_succ_apply, r0_iter_subC r j]
      obtain ⟨rg, i, o⟩ := s
      show (⟨Function.update (Function.update rg r (rg r - 1)) r
          (Function.update rg r (rg r - 1) r - j), i, o⟩ : St GR) =
        ⟨Function.update rg r (rg r - (j + 1)), i, o⟩
      rw [Function.update_self, Function.update_idem, Nat.sub_sub, Nat.add_comm 1 j]

theorem r0_eval_rep_subC (s : St GR) :
    eval (Cmd.rep GR.c2 (Cmd.subC GR.c1 1)) s =
      ⟨Function.update (Function.update s.regs .c1 (s.regs .c1 - s.regs .c2)) .c2 0, s.inp,
        s.outr⟩ := by
  have hb : ¬ touches GR.c2 (Cmd.subC GR.c1 1) := by simp [touches]
  simp only [eval_rep _ _ hb, r0_iter_subC]

theorem r0_cost_rep_subC (t : St GR) :
    cost (Cmd.rep GR.c2 (Cmd.subC GR.c1 1)) t = 2 * t.regs .c2 + 1 := by
  have hb : ¬ touches GR.c2 (Cmd.subC GR.c1 1) := by simp [touches]
  rw [cost_rep _ _ hb]
  simp only [cost, Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_one]
  omega

theorem r0_subC_inv (B : ℕ) (t : St GR) (ht : ∀ r, t.regs r ≤ B) :
    cost (Cmd.rep GR.c2 (Cmd.subC GR.c1 1)) t ≤ 6 * B + 3 ∧
      ∀ r, (eval (Cmd.rep GR.c2 (Cmd.subC GR.c1 1)) t).regs r ≤ B := by
  refine ⟨?_, fun r => ?_⟩
  · rw [r0_cost_rep_subC]
    grind
  · rw [r0_eval_rep_subC]
    grind

theorem r0_cost_list (P : St GR → Prop) (a : ℕ) :
    ∀ (cs : List (Cmd GR)) (s : St GR), P s →
      (∀ c ∈ cs, ∀ t, P t → cost c t ≤ a ∧ P (eval c t)) →
      cost (cseq cs) s ≤ cs.length * a + 1 ∧ P (eval (cseq cs) s)
  | [], s, hs, _ => by aesop
  | c :: cs, s, hs, h => by
      obtain ⟨h1, h2⟩ := h c List.mem_cons_self s hs
      obtain ⟨h3, h4⟩ := r0_cost_list P a cs (eval c s) h2
        (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))
      refine ⟨?_, ?_⟩
      · rw [r0_cost_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
      aesop

theorem r0_iter (b : Cmd GR) (F : ℕ → List Bool)
    (hev : ∀ (rg : GR → ℕ) (i : List Bool) (c : ℕ) (o : List Bool),
      eval b ⟨Function.update rg .cg c, i, o⟩ =
        ⟨Function.update rg .cg (c + cK M.tm), i, (F c).reverse ++ o⟩)
    (j : ℕ) (rg : GR → ℕ) (i o : List Bool) :
    (eval b)^[j] ⟨rg, i, o⟩ = ⟨Function.update rg .cg (rg .cg + j * cK M.tm), i,
      ((List.range j).flatMap fun t => F (rg .cg + t * cK M.tm)).reverse ++ o⟩ := by
  have h := iter_adv b .cg (cK M.tm) F rg i (hev rg i) j (rg .cg) o
  simp_all

theorem r0_eval_loop (r : GR) (b : Cmd GR) (hb : ¬ touches r b) (F : ℕ → List Bool)
    (hev : ∀ (rg : GR → ℕ) (i : List Bool) (c : ℕ) (o : List Bool),
      eval b ⟨Function.update rg .cg c, i, o⟩ =
        ⟨Function.update rg .cg (c + cK M.tm), i, (F c).reverse ++ o⟩)
    (t : St GR) :
    eval (Cmd.rep r b) t = ⟨Function.update (Function.update t.regs .cg
        (t.regs .cg + t.regs r * cK M.tm)) r 0, t.inp,
      ((List.range (t.regs r)).flatMap fun j => F (t.regs .cg + j * cK M.tm)).reverse ++
        t.outr⟩ := by
  obtain ⟨rg, i, o⟩ := t
  simp only [eval_rep r b hb, r0_iter M b F hev]

theorem r0_cost_loop (r : GR) (b : Cmd GR) (hb : ¬ touches r b) (F : ℕ → List Bool)
    (hev : ∀ (rg : GR → ℕ) (i : List Bool) (c : ℕ) (o : List Bool),
      eval b ⟨Function.update rg .cg c, i, o⟩ =
        ⟨Function.update rg .cg (c + cK M.tm), i, (F c).reverse ++ o⟩)
    (α β : ℕ) (hc : ∀ st : St GR, cost b st = α * st.regs .cg + β) (t : St GR) :
    cost (Cmd.rep r b) t ≤
      t.regs r * (α * (t.regs .cg + t.regs r * cK M.tm) + β) + t.regs r + 1 := by
  rw [cost_rep r b hb]
  have hj : ∀ j ∈ Finset.range (t.regs r),
      cost b ((eval b)^[j] t) ≤ α * (t.regs .cg + t.regs r * cK M.tm) + β := by
    intro j hj
    have hj' : j ≤ t.regs r := le_of_lt (Finset.mem_range.1 hj)
    have e : (eval b)^[j] t = (eval b)^[j] ⟨t.regs, t.inp, t.outr⟩ := rfl
    rw [e, r0_iter M b F hev j t.regs t.inp t.outr, hc]
    simp only [Function.update_self]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj') _)) _
  have hs := Finset.sum_le_card_nsmul (Finset.range (t.regs r))
    (fun j => cost b ((eval b)^[j] t)) (α * (t.regs .cg + t.regs r * cK M.tm) + β) hj
  simp_all

theorem r0_loop_bound (r : GR) (b : Cmd GR) (hb : ¬ touches r b) (F : ℕ → List Bool)
    (hev : ∀ (rg : GR → ℕ) (i : List Bool) (c : ℕ) (o : List Bool),
      eval b ⟨Function.update rg .cg c, i, o⟩ =
        ⟨Function.update rg .cg (c + cK M.tm), i, (F c).reverse ++ o⟩)
    (α β : ℕ) (hc : ∀ st : St GR, cost b st = α * st.regs .cg + β) (B : ℕ) (t : St GR)
    (ht : ∀ r, t.regs r ≤ B) :
    cost (Cmd.rep r b) t ≤ B * (α * (B + B * cK M.tm) + β) + B + 1 := by
  have h := r0_cost_loop M r b hb F hev α β hc t
  have u1 := ht r
  have u2 := ht .cg
  have u3 : t.regs r * (α * (t.regs .cg + t.regs r * cK M.tm) + β) ≤
      B * (α * (B + B * cK M.tm) + β) :=
    Nat.mul_le_mul u1 (Nat.add_le_add_right (Nat.mul_le_mul_left _
      (Nat.add_le_add u2 (Nat.mul_le_mul_right _ u1))) _)
  omega

theorem r0_polyA (B C : ℕ) :
    B * (20 * (B + B * C) + 26) + 7 * B + 5 ≤ 64 * (C + 1) * (B + 1) ^ 4 := by grind

theorem r0_polyB (B C : ℕ) : B + B * C ≤ 64 * (C + 1) * (B + 1) ^ 4 := by grind

theorem r0_polyC (B C : ℕ) :
    B * (4 * (B + B * C) + 8) + 31 * B + 17 ≤ 64 * (C + 1) * (B + 1) ^ 4 := by grind

theorem r0_polyD (B C : ℕ) :
    8 * (B + B * C) + 6 + B * (4 * (0 + B * C) + 8) + B ≤ 64 * (C + 1) * (B + 1) ^ 4 := by grind

theorem r0_one_le (B C : ℕ) : 1 ≤ 64 * (C + 1) * (B + 1) ^ 4 := by grind

def r0_wbody : Cmd GR := cseq [
  clause [([.cg], cOff M.tm M.tm.k₀ none, true),
    ([.cg], cOff M.tm M.tm.k₀ (some (inA M (.inr false))), true),
    ([.cg], cOff M.tm M.tm.k₀ (some (inA M (.inr true))), true)],
  clause [([.cg], cOff M.tm M.tm.k₀ none, false), ([.cg], cK M.tm + cOff M.tm M.tm.k₀ none, true)],
  .addC .cg (cK M.tm)]

def r0_nbody (k : M.tm.K) : Cmd GR :=
  cseq [clause [([.cg], cOff M.tm k none, true)], .addC .cg (cK M.tm)]

def r0_oblk (k : M.tm.K) : Cmd GR := cseq [.clr .cg, copyR .c1 .h, .rep .c1 (r0_nbody M k)]

def r0_wBits (c : ℕ) : List Bool :=
  clauseBits [(c + cOff M.tm M.tm.k₀ none, true),
      (c + cOff M.tm M.tm.k₀ (some (inA M (.inr false))), true),
      (c + cOff M.tm M.tm.k₀ (some (inA M (.inr true))), true)] ++
    clauseBits [(c + cOff M.tm M.tm.k₀ none, false), (c + (cK M.tm + cOff M.tm M.tm.k₀ none), true)]

def r0_nBits (k : M.tm.K) (c : ℕ) : List Bool := clauseBits [(c + cOff M.tm k none, true)]

theorem r0_initW_eq : initW M = cseq [copyR .c1 .q, .rep .c1 (r0_wbody M)] := rfl

theorem r0_initR_eq : initR M = cseq [copyR .c1 .h, copyR .c2 .n, .rep .c2 (.subC .c1 1),
    copyR .c2 .q, .rep .c2 (.subC .c1 1), .rep .c1 (r0_nbody M M.tm.k₀)] := rfl

theorem r0_initO_eq :
    initO M = cseq (((kList M.tm).filter (· ≠ M.tm.k₀)).map (r0_oblk M)) := rfl

theorem r0_eval_wbody (rg : GR → ℕ) (i : List Bool) (c : ℕ) (o : List Bool) :
    eval (r0_wbody M) ⟨Function.update rg .cg c, i, o⟩ =
      ⟨Function.update rg .cg (c + cK M.tm), i, (r0_wBits M c).reverse ++ o⟩ := by
  simp only [r0_wbody, eval_cseq, List.foldl_cons, List.foldl_nil, eval_clause]
  simp [eval, r0_wBits, List.reverse_append, List.append_assoc]

theorem r0_eval_nbody (k : M.tm.K) (rg : GR → ℕ) (i : List Bool) (c : ℕ) (o : List Bool) :
    eval (r0_nbody M k) ⟨Function.update rg .cg c, i, o⟩ =
      ⟨Function.update rg .cg (c + cK M.tm), i, (r0_nBits M k c).reverse ++ o⟩ := by
  simp only [r0_nbody, eval_cseq, List.foldl_cons, List.foldl_nil, eval_clause]
  simp [eval, r0_nBits]

theorem r0_cost_wbody (st : St GR) : cost (r0_wbody M) st = 20 * st.regs .cg + 26 := by
  simp only [r0_wbody, r0_cost_cons, r0_cost_nil, cost_clause, eval_clause, cost, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil]
  ring

theorem r0_cost_nbody (k : M.tm.K) (st : St GR) :
    cost (r0_nbody M k) st = 4 * st.regs .cg + 8 := by rfl

theorem r0_nt_wbody : ¬ touches GR.c1 (r0_wbody M) := by
  unfold r0_wbody
  refine not_touch_cseq ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro c (rfl | rfl | rfl)
  · exact not_touch_clause (by simp)
  · exact not_touch_clause (by simp)
  · simp [touches]

theorem r0_nt_nbody (k : M.tm.K) : ¬ touches GR.c1 (r0_nbody M k) := by
  unfold r0_nbody
  refine not_touch_cseq ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro c (rfl | rfl)
  · exact not_touch_clause (by simp)
  · simp [touches]

theorem r0_xBits : ∀ (w : List Bool) (c : ℕ), xBits M c w =
    (List.range w.length).flatMap fun i =>
      clauseBits [(c + i * cK M.tm + cOff M.tm M.tm.k₀ (some (inA M (.inl (w.getD i false)))),
        true)]
  | [], c => by simp [xBits]
  | b :: bs, c => by
      simp only [xBits]
      rw [r0_xBits bs (c + cK M.tm), List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
        List.flatMap_map]
      grind

theorem r0_xenc (x : List Bool) (H Q : ℕ) :
    xBits M 0 x = encG M.tm H ((List.range x.length).flatMap (initCell M.tm (inA M) x Q)) := by
  rw [r0_xBits, encG_flatMap]
  refine List.flatMap_congr fun i hi => ?_
  have hi' : i < x.length := List.mem_range.1 hi
  simp only [initCell, if_pos hi', encG_cons, encG_nil, List.map_cons, List.map_nil, ν,
    List.append_nil, Nat.zero_mul, Nat.zero_add]

theorem out_initX : OutInitX M := by
  intro x o H Q s'
  have hs : s' = _ := eval_initX M ⟨fun _ => 0, x, o⟩
  rw [hs]
  refine ⟨?_, rfl, ?_, ?_, ?_⟩
  · show (xBits M 0 x).reverse ++ o = _
    rw [r0_xenc M x H Q]
  all_goals simp_all

theorem r0_eval_initW (s : St GR) :
    eval (initW M) s = ⟨Function.update (Function.update (Function.update s.regs .c1 (s.regs .q))
        .cg (s.regs .cg + s.regs .q * cK M.tm)) .c1 0, s.inp,
      ((List.range (s.regs .q)).flatMap fun t => r0_wBits M (s.regs .cg + t * cK M.tm)).reverse ++
        s.outr⟩ := by
  rw [r0_initW_eq, r0_eval_cons, r0_eval_cons, r0_eval_nil, eval_copyR (by decide : GR.c1 ≠ GR.q),
    r0_eval_loop M .c1 (r0_wbody M) (r0_nt_wbody M) (r0_wBits M) (r0_eval_wbody M)]
  simp only [Function.update_self, Function.update_of_ne (show GR.cg ≠ GR.c1 by decide)]

theorem r0_wcell (x : List Bool) (H Q t : ℕ) (ht : t < Q) :
    encG M.tm H (initCell M.tm (inA M) x Q (x.length + t)) =
      r0_wBits M (x.length * cK M.tm + t * cK M.tm) := by
  have h1 : ¬ (x.length + t < x.length) := by omega
  have h2 : x.length + t < x.length + Q := by omega
  simp only [initCell, if_neg h1, if_pos h2, encG_cons, encG_nil, List.map_cons, List.map_nil, ν,
    r0_wBits, List.append_nil, Nat.zero_mul, Nat.zero_add, Nat.add_mul, Nat.one_mul, Nat.add_assoc]

theorem r0_wenc (x : List Bool) (H Q : ℕ) :
    (List.range Q).flatMap (fun t => r0_wBits M (x.length * cK M.tm + t * cK M.tm)) =
      encG M.tm H ((List.range' x.length Q).flatMap (initCell M.tm (inA M) x Q)) := by
  rw [encG_flatMap, List.range'_eq_map_range, List.flatMap_map]
  exact List.flatMap_congr fun t ht => (r0_wcell M x H Q t (List.mem_range.1 ht)).symm

theorem out_initW : OutInitW M := by
  intro x H Q s hcg hq s'
  have hs : s' = _ := r0_eval_initW M s
  rw [hs]
  refine ⟨?_, rfl, ?_, ?_⟩
  · show ((List.range (s.regs .q)).flatMap fun t =>
        r0_wBits M (s.regs .cg + t * cK M.tm)).reverse ++ s.outr = _
    rw [hq, hcg, r0_wenc M x H Q]
  all_goals grind

theorem pb_initW : PhaseBound (initW M) := by
  refine ⟨64 * (cK M.tm + 1), fun s B hB => ⟨?_, fun r => ?_⟩⟩
  · rw [r0_initW_eq, r0_cost_cons, r0_cost_cons, r0_cost_nil]
    obtain ⟨a1, b1⟩ := r0_copyR_inv (show GR.c1 ≠ GR.q by decide) B s hB
    have a2 := r0_loop_bound M .c1 (r0_wbody M) (r0_nt_wbody M) (r0_wBits M) (r0_eval_wbody M)
      20 26 (r0_cost_wbody M) B _ b1
    have h8 := r0_polyA B (cK M.tm)
    omega
  · rw [r0_eval_initW]
    have u1 := hB r
    have u2 := hB .cg
    have u3 := hB .q
    have u4 := Nat.mul_le_mul_right (cK M.tm) (hB .q)
    grind

theorem r0_eval_rpre (s : St GR) :
    eval (Cmd.rep GR.c2 (Cmd.subC GR.c1 1)) (eval (copyR .c2 .q)
      (eval (Cmd.rep GR.c2 (Cmd.subC GR.c1 1)) (eval (copyR .c2 .n) (eval (copyR .c1 .h) s)))) =
      ⟨Function.update (Function.update s.regs .c1 (s.regs .h - s.regs .n - s.regs .q)) .c2 0,
        s.inp, s.outr⟩ := by
  simp only [eval_copyR (show GR.c1 ≠ GR.h by decide), eval_copyR (show GR.c2 ≠ GR.n by decide),
    eval_copyR (show GR.c2 ≠ GR.q by decide), r0_eval_rep_subC]
  refine St.ext' ?_ rfl rfl
  grind

theorem r0_eval_initR (s : St GR) :
    eval (initR M) s = ⟨Function.update (Function.update (Function.update (Function.update s.regs
        .c1 (s.regs .h - s.regs .n - s.regs .q)) .c2 0) .cg
        (s.regs .cg + (s.regs .h - s.regs .n - s.regs .q) * cK M.tm)) .c1 0, s.inp,
      ((List.range (s.regs .h - s.regs .n - s.regs .q)).flatMap fun t =>
        r0_nBits M M.tm.k₀ (s.regs .cg + t * cK M.tm)).reverse ++ s.outr⟩ := by
  rw [r0_initR_eq, r0_eval_cons, r0_eval_cons, r0_eval_cons, r0_eval_cons, r0_eval_cons,
    r0_eval_cons, r0_eval_nil, r0_eval_rpre,
    r0_eval_loop M .c1 (r0_nbody M M.tm.k₀) (r0_nt_nbody M _) (r0_nBits M M.tm.k₀)
      (r0_eval_nbody M _)]
  rfl

theorem r0_ncell (x : List Bool) (H Q i : ℕ) (hi : x.length + Q ≤ i) :
    encG M.tm H (initCell M.tm (inA M) x Q i) = r0_nBits M M.tm.k₀ (i * cK M.tm) := by
  have h1 : ¬ (i < x.length) := by omega
  have h2 : ¬ (i < x.length + Q) := by omega
  simp only [initCell, if_neg h1, if_neg h2, encG_cons, encG_nil, List.map_cons, List.map_nil, ν,
    r0_nBits, List.append_nil, Nat.zero_mul, Nat.zero_add]

theorem r0_nenc (x : List Bool) (H Q n : ℕ) :
    (List.range n).flatMap
        (fun t => r0_nBits M M.tm.k₀ ((x.length + Q) * cK M.tm + t * cK M.tm)) =
      encG M.tm H ((List.range' (x.length + Q) n).flatMap (initCell M.tm (inA M) x Q)) := by
  rw [encG_flatMap, List.range'_eq_map_range, List.flatMap_map]
  refine List.flatMap_congr fun t _ => ?_
  show r0_nBits M M.tm.k₀ ((x.length + Q) * cK M.tm + t * cK M.tm) =
    encG M.tm H (initCell M.tm (inA M) x Q (x.length + Q + t))
  rw [r0_ncell M x H Q (x.length + Q + t) (by omega), Nat.add_mul (x.length + Q) t]

theorem out_initR : OutInitR M := by
  intro x H Q s hcg hn hq hh s'
  have hs : s' = _ := r0_eval_initR M s
  rw [hs]
  refine ⟨?_, rfl, ?_⟩
  · show ((List.range (s.regs .h - s.regs .n - s.regs .q)).flatMap fun t =>
        r0_nBits M M.tm.k₀ (s.regs .cg + t * cK M.tm)).reverse ++ s.outr = _
    rw [hcg, hn, hq, hh, r0_nenc M x H Q]
  simp_all

theorem pb_initR : PhaseBound (initR M) := by
  refine ⟨64 * (cK M.tm + 1), fun s B hB => ⟨?_, fun r => ?_⟩⟩
  · rw [r0_initR_eq, r0_cost_cons, r0_cost_cons, r0_cost_cons, r0_cost_cons, r0_cost_cons,
      r0_cost_cons, r0_cost_nil]
    obtain ⟨a1, b1⟩ := r0_copyR_inv (show GR.c1 ≠ GR.h by decide) B s hB
    obtain ⟨a2, b2⟩ := r0_copyR_inv (show GR.c2 ≠ GR.n by decide) B _ b1
    obtain ⟨a3, b3⟩ := r0_subC_inv B _ b2
    obtain ⟨a4, b4⟩ := r0_copyR_inv (show GR.c2 ≠ GR.q by decide) B _ b3
    obtain ⟨a5, b5⟩ := r0_subC_inv B _ b4
    have a6 := r0_loop_bound M .c1 (r0_nbody M M.tm.k₀) (r0_nt_nbody M _) (r0_nBits M M.tm.k₀)
      (r0_eval_nbody M _) 4 8 (r0_cost_nbody M _) B _ b5
    have h8 := r0_polyC B (cK M.tm)
    omega
  · rw [r0_eval_initR]
    have u1 := hB r
    have u2 := hB .cg
    have hX : s.regs .h - s.regs .n - s.regs .q ≤ B := by grind
    have u3 := Nat.mul_le_mul_right (cK M.tm) hX
    grind

theorem r0_eval_oblk (k : M.tm.K) (s : St GR) :
    eval (r0_oblk M k) s = ⟨Function.update (Function.update (Function.update (Function.update
        s.regs .cg 0) .c1 (s.regs .h)) .cg (s.regs .h * cK M.tm)) .c1 0, s.inp,
      ((List.range (s.regs .h)).flatMap fun t => r0_nBits M k (t * cK M.tm)).reverse ++
        s.outr⟩ := by
  rw [r0_oblk, r0_eval_cons, r0_eval_cons, r0_eval_cons, r0_eval_nil, r0_eval_clr,
    eval_copyR (show GR.c1 ≠ GR.h by decide),
    r0_eval_loop M .c1 (r0_nbody M k) (r0_nt_nbody M k) (r0_nBits M k) (r0_eval_nbody M k)]
  simp

theorem r0_oblk_outr (k : M.tm.K) (s : St GR) :
    (eval (r0_oblk M k) s).outr =
      ((List.range (s.regs .h)).flatMap fun t => r0_nBits M k (t * cK M.tm)).reverse ++
        s.outr := by
  simp only [r0_eval_oblk]

theorem r0_oblk_inp (k : M.tm.K) (s : St GR) : (eval (r0_oblk M k) s).inp = s.inp := by
  simp only [r0_eval_oblk]

theorem r0_oblk_regs (k : M.tm.K) (s : St GR) (r : GR) (h1 : r ≠ .cg) (h2 : r ≠ .c1) :
    (eval (r0_oblk M k) s).regs r = s.regs r := by
  simp only [r0_eval_oblk, Function.update_of_ne h1, Function.update_of_ne h2]

theorem r0_oenc (k : M.tm.K) (H : ℕ) :
    (List.range H).flatMap (fun t => r0_nBits M k (t * cK M.tm)) =
      encG M.tm H ((List.range H).map fun i => [(D.cell 0 k i none, true)]) := by
  rw [List.map_eq_flatMap, encG_flatMap]
  refine List.flatMap_congr fun t _ => ?_
  simp only [encG_cons, encG_nil, List.map_cons, List.map_nil, ν, r0_nBits, List.append_nil,
    Nat.zero_mul, Nat.zero_add]

theorem r0_eval_olist (H : ℕ) : ∀ (l : List M.tm.K) (s : St GR), s.regs .h = H →
    (eval (cseq ((l.filter (· ≠ M.tm.k₀)).map (r0_oblk M))) s).outr =
        (encG M.tm H (l.flatMap fun k => if k = M.tm.k₀ then [] else
          (List.range H).map fun i => [(D.cell 0 k i none, true)])).reverse ++ s.outr ∧
      (eval (cseq ((l.filter (· ≠ M.tm.k₀)).map (r0_oblk M))) s).inp = s.inp ∧
      ∀ r, r ≠ .cg → r ≠ .c1 →
        (eval (cseq ((l.filter (· ≠ M.tm.k₀)).map (r0_oblk M))) s).regs r = s.regs r
  | [], s, _ => by aesop
  | k :: l, s, hs => by
      have hs1 : (eval (r0_oblk M k) s).regs .h = H := by
        rw [r0_oblk_regs M k s .h (by decide) (by decide), hs]
      by_cases hk : k = M.tm.k₀
      · rw [List.filter_cons_of_neg (by simp [hk]), List.flatMap_cons, if_pos hk, List.nil_append]
        exact r0_eval_olist H l s hs
      · obtain ⟨h1, h2, h3⟩ := r0_eval_olist H l (eval (r0_oblk M k) s) hs1
        rw [List.filter_cons_of_pos (by simp [hk]), List.map_cons, r0_eval_cons,
          List.flatMap_cons, if_neg hk, encG_append, List.reverse_append, List.append_assoc]
        refine ⟨?_, ?_, ?_⟩
        · rw [h1, r0_oblk_outr M k s, hs, r0_oenc M k H]
        · rw [h2, r0_oblk_inp M k s]
        · intro r hr1 hr2
          rw [h3 r hr1 hr2, r0_oblk_regs M k s r hr1 hr2]

theorem out_initO : OutInitO M := by
  intro H s hs s'
  have e : s' = eval (cseq (((kList M.tm).filter (· ≠ M.tm.k₀)).map (r0_oblk M))) s := by rfl
  rw [e]
  exact r0_eval_olist M H (kList M.tm) s hs

theorem r0_oblk_bound (k : M.tm.K) (B N : ℕ) (t : St GR) (ht : ∀ r, t.regs r ≤ N)
    (hh : t.regs .h ≤ B) (hBN : B * cK M.tm ≤ N) :
    cost (r0_oblk M k) t ≤ 8 * N + 6 + B * (4 * (0 + B * cK M.tm) + 8) + B ∧
      ((∀ r, (eval (r0_oblk M k) t).regs r ≤ N) ∧ (eval (r0_oblk M k) t).regs .h ≤ B) := by
  refine ⟨?_, fun r => ?_, ?_⟩
  · have hc : cost (r0_oblk M k) t = cost (Cmd.clr GR.cg) t +
        (cost (copyR .c1 .h) (eval (Cmd.clr GR.cg) t) +
          (cost (Cmd.rep GR.c1 (r0_nbody M k)) (eval (copyR .c1 .h) (eval (Cmd.clr GR.cg) t)) +
            1)) := rfl
    have h1 : cost (Cmd.clr GR.cg) t = 2 * t.regs .cg + 1 := rfl
    obtain ⟨h2, -⟩ := r0_copyR_inv (show GR.c1 ≠ GR.h by decide) N (eval (Cmd.clr GR.cg) t)
      (r0_clr_inv .cg N t ht)
    have h3 := r0_cost_loop M .c1 (r0_nbody M k) (r0_nt_nbody M k) (r0_nBits M k)
      (r0_eval_nbody M k) 4 8 (r0_cost_nbody M k) (eval (copyR .c1 .h) (eval (Cmd.clr GR.cg) t))
    have e1 : (eval (copyR .c1 .h) (eval (Cmd.clr GR.cg) t)).regs .c1 = t.regs .h := by
      simp only [r0_eval_clr, eval_copyR (show GR.c1 ≠ GR.h by decide), Function.update_self,
        Function.update_of_ne (show GR.h ≠ GR.cg by decide)]
    have e2 : (eval (copyR .c1 .h) (eval (Cmd.clr GR.cg) t)).regs .cg = 0 := by rfl
    rw [e1, e2] at h3
    have h4 : t.regs .h * (4 * (0 + t.regs .h * cK M.tm) + 8) ≤
        B * (4 * (0 + B * cK M.tm) + 8) :=
      Nat.mul_le_mul hh (by have := Nat.mul_le_mul_right (cK M.tm) hh; omega)
    grind
  · rw [r0_eval_oblk]
    have u1 := ht r
    have u2 := ht .h
    have u3 := Nat.mul_le_mul_right (cK M.tm) hh
    grind
  · rw [r0_oblk_regs M k t .h (by decide) (by decide)]
    exact hh

theorem pb_initO : PhaseBound (initO M) := by
  refine ⟨((kList M.tm).length + 1) * (64 * (cK M.tm + 1)), fun s B hB => ?_⟩
  have hk := r0_cost_list (fun t : St GR => (∀ r, t.regs r ≤ B + B * cK M.tm) ∧ t.regs .h ≤ B)
    (8 * (B + B * cK M.tm) + 6 + B * (4 * (0 + B * cK M.tm) + 8) + B)
    (((kList M.tm).filter (· ≠ M.tm.k₀)).map (r0_oblk M)) s
    ⟨fun r => le_trans (hB r) (Nat.le_add_right _ _), hB .h⟩
    (fun c hc t ht => by
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hc
      exact r0_oblk_bound M k B (B + B * cK M.tm) t ht.1 ht.2 (Nat.le_add_left _ _))
  obtain ⟨hc, hr, -⟩ := hk
  have hlen : (((kList M.tm).filter (· ≠ M.tm.k₀)).map (r0_oblk M)).length ≤
      (kList M.tm).length := by grind
  have hA := r0_polyD B (cK M.tm)
  have hm := Nat.mul_le_mul hlen hA
  have hZ := r0_one_le B (cK M.tm)
  have hNB := r0_polyB B (cK M.tm)
  have e : ((kList M.tm).length + 1) * (64 * (cK M.tm + 1)) * (B + 1) ^ 4 =
      (kList M.tm).length * (64 * (cK M.tm + 1) * (B + 1) ^ 4) +
        64 * (cK M.tm + 1) * (B + 1) ^ 4 := by ring
  rw [r0_initO_eq]
  grind

end CLRow0

end B0001.CL
