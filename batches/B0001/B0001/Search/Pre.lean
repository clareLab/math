import B0001.Search.Spec
import B0001.CookLevin.Chain
import B0001.CookLevin.Row0
import B0001.CookLevin.BoundaryFinal
import B0001.CookLevin.Trans
import B0001.CookLevin.Cost

noncomputable section

namespace B0001.Search

open Turing Computability B0001.Statements.PNP B0001.Statements.Logic Classical B0001.TM2Block
open B0001.TM2Block.Cmd B0001.CL

attribute [local instance] Turing.FinTM2.kFin Turing.FinTM2.ΛFin Turing.FinTM2.σFin
  Turing.FinTM2.Γk₀Fin

section SearchPre

variable {V : List Bool × List Bool → Bool}
  (M : TM2ComputableInPolyTime (encodingProd (encodingList Bool) (encodingList Bool)).encode
    encodingBoolBool.encode V)

theorem spre_nt_finalP {r : GR} (h1 : r ≠ .base) (h2 : r ≠ .cg) (h3 : r ≠ .c1) (h4 : r ≠ .h) :
    ¬ touches r (finalP M) := by
  have g2 : GR.cg ≠ r := Ne.symm h2
  have g3 : GR.c1 ≠ r := Ne.symm h3
  have g4 : GR.h ≠ r := Ne.symm h4
  have hfc : ∀ k e, ¬ touches r (finCls M k e) := by
    intro k e
    refine not_touch_cseq ?_
    simp only [List.mem_map]
    rintro c ⟨a, -, rfl⟩
    exact not_touch_clause (by simp [h1, h2])
  refine not_touch_cseq ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro c (rfl | rfl)
  · refine not_touch_cseq ?_
    simp only [List.mem_map]
    rintro c ⟨lv, -, rfl⟩
    exact not_touch_clause (by simp [h1])
  · refine not_touch_cseq ?_
    simp only [List.mem_map]
    rintro c ⟨k, -, rfl⟩
    refine not_touch_cseq ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro c (rfl | rfl | rfl | rfl | rfl | rfl)
    · simp [touches, g2]
    · exact hfc k _
    · simp [touches, g2]
    · simp [copyR, touches, g3, g4]
    · simp [touches, g3]
    · simp only [touches, not_or]
      refine ⟨g3, not_touch_cseq ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro c (rfl | rfl)
      all_goals aesop

theorem spre_regs (q : Polynomial ℕ) (x : List Bool) (Q T H : ℕ)
    (hQ : q.eval x.length = Q) (hTT : M.time.eval (x.length + Q) = T)
    (hH : x.length + Q + TMComp.maxPush M.tm * T + (slack M.tm + 1) = H) :
    (eval (genP M q) ⟨fun _ => 0, x, []⟩).regs .n = x.length ∧
      (eval (genP M q) ⟨fun _ => 0, x, []⟩).regs .q = Q := by
  obtain ⟨hsl, -, -⟩ := ch_le x.length Q (TMComp.maxPush M.tm * T) (slack M.tm) H hH
  rw [genP, eval_cseq]
  simp only [List.foldl_cons, List.foldl_nil]
  rw [ch_first]
  generalize (clauseBits [(idxC M.tm (some M.tm.main, M.tm.initialState), true)]).reverse = o
  obtain ⟨-, -, x3, x4, x5⟩ := out_initX M x o H Q
  generalize eval (initX M) ⟨fun _ => 0, x, o⟩ = s2 at x3 x4 x5 ⊢
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, -, -, -⟩ :=
    eval_compPrm M q s2 (x5 .q (by decide) (by decide)) (x5 .t (by decide) (by decide))
  generalize eval (compPrm M q) s2 = s3 at c1 c2 c3 c4 c5 c6 c7 ⊢
  have hn3 : s3.regs .n = x.length := by rw [c6, x4]
  have hq3 : s3.regs .q = Q := by rw [c1, x4, hQ]
  have ht3 : s3.regs .t = T := by rw [c2, x4, hQ, hTT]
  have hh3 : s3.regs .h = H := by rw [c3, x4, hQ, hTT]; exact hH
  have hw3 : s3.regs .w = Wd M.tm H := by rw [c4, hh3, Wd, Nat.mul_comm (cK M.tm) H]
  have hd3 : s3.regs .bd = (H - slack M.tm) * cK M.tm := by grind
  obtain ⟨-, -, w3, w4⟩ := out_initW M x H Q s3 (by rw [c7, x3]) hq3
  generalize eval (initW M) s3 = s4 at w3 w4 ⊢
  obtain ⟨-, -, r3⟩ := out_initR M x H Q s4 w3 (by rw [w4 .n (by decide) (by decide), hn3])
    (by rw [w4 .q (by decide) (by decide), hq3]) (by rw [w4 .h (by decide) (by decide), hh3])
  generalize eval (initR M) s4 = s5 at r3 ⊢
  have e5 : ∀ r : GR, r ≠ .cg → r ≠ .c1 → r ≠ .c2 → s5.regs r = s3.regs r := by simp_all
  obtain ⟨-, -, p3⟩ := out_initO M H s5 (by rw [e5 .h (by decide) (by decide) (by decide), hh3])
  generalize eval (initO M) s5 = s6 at p3 ⊢
  obtain ⟨-, -, d3⟩ := out_boundaryP M T H s6
    (by rw [p3 .t (by decide) (by decide), e5 .t (by decide) (by decide) (by decide), ht3])
    (by rw [p3 .w (by decide) (by decide), e5 .w (by decide) (by decide) (by decide), hw3])
    (by rw [p3 .bd (by decide) (by decide), e5 .bd (by decide) (by decide) (by decide), hd3]) hsl
  generalize eval (boundaryP M) s6 = s7 at d3 ⊢
  have e7 : ∀ r : GR, r ≠ .cg → r ≠ .c1 → r ≠ .c2 → r ≠ .base → s7.regs r = s3.regs r := by simp_all
  obtain ⟨-, -, -, t4⟩ := out_transP M T H s7
    (by rw [e7 .t (by decide) (by decide) (by decide) (by decide), ht3])
    (by rw [e7 .w (by decide) (by decide) (by decide) (by decide), hw3])
    (by rw [e7 .h (by decide) (by decide) (by decide) (by decide), hh3]) hsl
  generalize eval (transP M) s7 = s8 at t4 ⊢
  rw [eval_regs GR.n (finalP M) (spre_nt_finalP M (by decide) (by decide) (by decide) (by decide)),
    eval_regs GR.q (finalP M) (spre_nt_finalP M (by decide) (by decide) (by decide) (by decide)),
    t4 .n (by decide) (by decide) (by decide) (by decide) (by decide),
    t4 .q (by decide) (by decide) (by decide) (by decide) (by decide),
    e7 .n (by decide) (by decide) (by decide) (by decide),
    e7 .q (by decide) (by decide) (by decide) (by decide)]
  exact ⟨hn3, hq3⟩

theorem genP_regs (q : Polynomial ℕ) (x : List Bool) :
    (eval (genP M q) ⟨fun _ => 0, x, []⟩).regs .n = x.length ∧
      (eval (genP M q) ⟨fun _ => 0, x, []⟩).regs .q = q.eval x.length :=
  spre_regs M q x (q.eval x.length) (M.time.eval (x.length + q.eval x.length)) _ rfl rfl rfl

def spre_tl : Cmd GR :=
  cseq [.emit [false], .rep .n (.emit [true]), .emit [false], .rep .q (.emit [true])]

def preP (p : Polynomial ℕ) : Cmd GR :=
  cseq [genP M p, .emit [false], .rep .n (.emit [true]), .emit [false], .rep .q (.emit [true])]

theorem spre_preP_eval (p : Polynomial ℕ) (s : St GR) :
    eval (preP M p) s = eval spre_tl (eval (genP M p) s) := rfl

theorem spre_preP_cost (p : Polynomial ℕ) (s : St GR) :
    cost (preP M p) s = cost (genP M p) s + cost spre_tl (eval (genP M p) s) := rfl

theorem spre_eval_emit (bs : List Bool) (s : St GR) :
    eval (.emit bs) s = ⟨s.regs, s.inp, bs.reverse ++ s.outr⟩ := rfl

theorem spre_cost_emit (bs : List Bool) (s : St GR) : cost (.emit bs) s = 1 := rfl

theorem spre_iter_one : ∀ (j : ℕ) (s : St GR),
    (eval (Cmd.emit [true] : Cmd GR))^[j] s = ⟨s.regs, s.inp, List.replicate j true ++ s.outr⟩
  | 0, s => by cases s; rfl
  | j + 1, s => by
      rw [Function.iterate_succ_apply', spre_iter_one j s, spre_eval_emit]
      simp [List.replicate_succ]

theorem spre_eval_repOne (r : GR) (s : St GR) :
    eval (.rep r (.emit [true])) s =
      ⟨Function.update s.regs r 0, s.inp, List.replicate (s.regs r) true ++ s.outr⟩ := by
  rw [eval_rep r (Cmd.emit [true] : Cmd GR) (by simp [touches]) s, spre_iter_one]

theorem spre_cost_repOne (r : GR) (s : St GR) :
    cost (.rep r (.emit [true])) s = 2 * s.regs r + 1 := by
  rw [cost_rep r (Cmd.emit [true] : Cmd GR) (by simp [touches]) s]
  simp only [spre_cost_emit, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  omega

theorem spre_eval_tl (s : St GR) :
    eval spre_tl s = ⟨Function.update (Function.update s.regs .n 0) .q 0, s.inp,
      List.replicate (s.regs .q) true ++ false ::
        (List.replicate (s.regs .n) true ++ false :: s.outr)⟩ := by
  simp only [spre_tl, bf_eval_cons, bf_eval_nil, spre_eval_emit, spre_eval_repOne,
    Function.update_of_ne (show GR.q ≠ GR.n by decide), List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append]

theorem spre_cost_tl (s : St GR) : cost spre_tl s = 2 * s.regs .n + 2 * s.regs .q + 5 := by
  simp only [spre_tl, bf_cost_cons, bf_cost_nil, spre_cost_emit, spre_cost_repOne, spre_eval_emit,
    spre_eval_repOne, Function.update_of_ne (show GR.q ≠ GR.n by decide)]
  omega

theorem spre_WF (p : Polynomial ℕ) : WF (preP M p) := by
  refine WF_cseq _ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro c (rfl | rfl | rfl | rfl | rfl)
  · exact WF_genP M p
  · trivial
  · exact ⟨trivial, by simp [touches]⟩
  · trivial
  · exact ⟨trivial, by simp [touches]⟩

theorem spre_out (p : Polynomial ℕ) (x : List Bool) :
    (eval (preP M p) ⟨fun _ => 0, x, []⟩).outr.reverse = preF M p x := by
  have hout := genP_out M p (out_initX M) (out_initW M) (out_initR M) (out_initO M)
    (out_boundaryP M) (out_transP M) (out_finalP M) x
  obtain ⟨hn, hq⟩ := genP_regs M p x
  rw [spre_preP_eval, spre_eval_tl]
  dsimp only
  rw [hn, hq, preF, ← hout]
  simp [List.reverse_append, List.reverse_replicate, List.append_assoc]

theorem spre_tail (p : Polynomial ℕ) (x : List Bool) :
    tail (preP M p) x ≤ tail (genP M p) x +
      2 * ((eval (genP M p) ⟨fun _ => 0, x, []⟩).regs .n +
        (eval (genP M p) ⟨fun _ => 0, x, []⟩).regs .q + 2) := by
  simp only [tail]
  rw [spre_preP_eval, spre_eval_tl]
  dsimp only
  generalize eval (genP M p) ⟨fun _ => 0, x, []⟩ = s1
  have hsum : ((Finset.univ : Finset GR).toList.map
      fun r => 2 * Function.update (Function.update s1.regs .n 0) .q 0 r + 1).sum ≤
      ((Finset.univ : Finset GR).toList.map fun r => 2 * s1.regs r + 1).sum := by
    apply List.sum_le_sum
    grind
  grind

theorem prePolyTime (p : Polynomial ℕ) : PolyTimeFun (preF M p) := by
  obtain ⟨P, hP⟩ := genP_cost M p (pb_initW M) (pb_initR M) (pb_initO M) (pb_boundaryP M)
    (pb_transP M) (pb_finalP M)
  refine ⟨progPoly (preP M p) (spre_WF M p) (preF M p) (spre_out M p)
    (P + Polynomial.C 4 * Polynomial.X + Polynomial.C 4 * p + Polynomial.C 9) (fun x => ?_)⟩
  have h1 := hP x
  have h2 := spre_tail M p x
  obtain ⟨hn, hq⟩ := genP_regs M p x
  rw [hn, hq] at h2
  rw [spre_preP_cost, spre_cost_tl, hn, hq]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

end SearchPre

end B0001.Search
