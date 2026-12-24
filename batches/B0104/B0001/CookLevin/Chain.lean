module

public import B0001.CookLevin.Out

@[expose] public section

noncomputable section

namespace B0001.CL

open Turing Computability B0001.Statements.PNP B0001.Statements.Logic Classical B0001.TM2Block
open B0001.TM2Block.Cmd

attribute [local instance] Turing.FinTM2.kFin Turing.FinTM2.ΛFin Turing.FinTM2.σFin
  Turing.FinTM2.Γk₀Fin

theorem ch_le (n Q m s H : ℕ) (h : n + Q + m + (s + 1) = H) : s ≤ H ∧ 1 ≤ H ∧ n + Q ≤ H := by omega

theorem ch_range_split (n Q H : ℕ) (h : n + Q ≤ H) :
    List.range H = List.range n ++ (List.range' n Q ++ List.range' (n + Q) (H - n - Q)) := by
  have e : H = n + (Q + (H - n - Q)) := by omega
  conv_lhs => rw [e]
  rw [List.range_add, List.range'_append_1, List.range'_eq_map_range]

theorem ch_ctrl0 (tm : FinTM2) (H : ℕ) :
    encG tm H [[(D.ctrl 0 (some tm.main, tm.initialState), true)]] =
      clauseBits [(idxC tm (some tm.main, tm.initialState), true)] := by
  simp [encG, ν]

section CLChain

variable {V : List Bool × List Bool → Bool}
  (M : TM2ComputableInPolyTime (encodingProd (encodingList Bool) (encodingList Bool)).encode
    encodingBoolBool.encode V) (q : Polynomial ℕ)

theorem ch_first (x : List Bool) :
    eval (clause [(([] : List GR), idxC M.tm (some M.tm.main, M.tm.initialState), true)])
        (⟨fun _ => 0, x, []⟩ : St GR) =
      ⟨fun _ => 0, x,
        (clauseBits [(idxC M.tm (some M.tm.main, M.tm.initialState), true)]).reverse⟩ := by
  rw [eval_clause]
  simp

theorem ch_main (hX : OutInitX M) (hW : OutInitW M) (hR : OutInitR M) (hO : OutInitO M)
    (hD : OutBoundaryP M) (hT : OutTransP M) (hF : OutFinalP M) (x : List Bool) (Q T H : ℕ)
    (hQ : q.eval x.length = Q) (hTT : M.time.eval (x.length + Q) = T)
    (hH : x.length + Q + TMComp.maxPush M.tm * T + (slack M.tm + 1) = H) :
    (eval (genP M q) ⟨fun _ => 0, x, []⟩).outr.reverse =
      encG M.tm H (tab M.tm (inA M) x Q T H (hcfg M)) := by
  obtain ⟨hsl, h1H, hnQ⟩ := ch_le x.length Q (TMComp.maxPush M.tm * T) (slack M.tm) H hH
  rw [genP, eval_cseq]
  simp only [List.foldl_cons, List.foldl_nil]
  rw [ch_first]
  generalize ho : (clauseBits [(idxC M.tm (some M.tm.main, M.tm.initialState), true)]).reverse = o
  obtain ⟨x1, x2, x3, x4, x5⟩ := hX x o H Q
  generalize eval (initX M) ⟨fun _ => 0, x, o⟩ = s2 at x1 x2 x3 x4 x5 ⊢
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ :=
    eval_compPrm M q s2 (x5 .q (by decide) (by decide)) (x5 .t (by decide) (by decide))
  generalize eval (compPrm M q) s2 = s3 at c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 ⊢
  have hq3 : s3.regs .q = Q := by rw [c1, x4, hQ]
  have ht3 : s3.regs .t = T := by rw [c2, x4, hQ, hTT]
  have hh3 : s3.regs .h = H := by rw [c3, x4, hQ, hTT]; exact hH
  have hw3 : s3.regs .w = Wd M.tm H := by rw [c4, hh3, Wd, Nat.mul_comm (cK M.tm) H]
  have hd3 : s3.regs .bd = (H - slack M.tm) * cK M.tm := by grind
  obtain ⟨w1, w2, w3, w4⟩ := hW x H Q s3 (by rw [c7, x3]) hq3
  generalize eval (initW M) s3 = s4 at w1 w2 w3 w4 ⊢
  obtain ⟨r1, r2, r3⟩ := hR x H Q s4 w3 (by rw [w4 .n (by decide) (by decide), c6, x4])
    (by rw [w4 .q (by decide) (by decide), hq3]) (by rw [w4 .h (by decide) (by decide), hh3])
  generalize eval (initR M) s4 = s5 at r1 r2 r3 ⊢
  have e5 : ∀ r : GR, r ≠ .cg → r ≠ .c1 → r ≠ .c2 → s5.regs r = s3.regs r := by simp_all
  obtain ⟨p1, p2, p3⟩ := hO H s5 (by rw [e5 .h (by decide) (by decide) (by decide), hh3])
  generalize eval (initO M) s5 = s6 at p1 p2 p3 ⊢
  obtain ⟨d1, d2, d3⟩ := hD T H s6
    (by rw [p3 .t (by decide) (by decide), e5 .t (by decide) (by decide) (by decide), ht3])
    (by rw [p3 .w (by decide) (by decide), e5 .w (by decide) (by decide) (by decide), hw3])
    (by rw [p3 .bd (by decide) (by decide), e5 .bd (by decide) (by decide) (by decide), hd3]) hsl
  generalize eval (boundaryP M) s6 = s7 at d1 d2 d3 ⊢
  have e7 : ∀ r : GR, r ≠ .cg → r ≠ .c1 → r ≠ .c2 → r ≠ .base → s7.regs r = s3.regs r := by simp_all
  obtain ⟨t1, t2, t3, t4⟩ := hT T H s7
    (by rw [e7 .t (by decide) (by decide) (by decide) (by decide), ht3])
    (by rw [e7 .w (by decide) (by decide) (by decide) (by decide), hw3])
    (by rw [e7 .h (by decide) (by decide) (by decide) (by decide), hh3]) hsl
  generalize eval (transP M) s7 = s8 at t1 t2 t3 t4 ⊢
  obtain ⟨f1, f2⟩ := hF T H s8 t3
    (by simp_all) h1H
  generalize eval (finalP M) s8 = s9 at f1 f2 ⊢
  rw [f1, t1, d1, p1, r1, w1, c10, x1, ← ho]
  rw [tab, initCl_eq, ch_range_split x.length Q H hnQ]
  simp only [List.flatMap_append, encG_append, ch_ctrl0, List.reverse_append,
    List.reverse_reverse, List.append_assoc]

theorem genP_out (hX : OutInitX M) (hW : OutInitW M) (hR : OutInitR M) (hO : OutInitO M)
    (hD : OutBoundaryP M) (hT : OutTransP M) (hF : OutFinalP M) (x : List Bool) :
    (eval (genP M q) ⟨fun _ => 0, x, []⟩).outr.reverse =
      encCNF (rename (ν M.tm (HH M q x)) (theTab M q x)) := by
  rw [encCNF_rename_ν]
  exact ch_main M q hX hW hR hO hD hT hF x (QQ q x) (TT M q x) (HH M q x) rfl rfl
    (by unfold HH; ring)

end CLChain

theorem satNPHard_of
    (hout : ∀ {V : List Bool × List Bool → Bool}
      (M : TM2ComputableInPolyTime (encodingProd (encodingList Bool) (encodingList Bool)).encode
        encodingBoolBool.encode V) (q : Polynomial ℕ) (x : List Bool),
      (eval (genP M q) ⟨fun _ => 0, x, []⟩).outr.reverse =
        encCNF (rename (ν M.tm (HH M q x)) (theTab M q x)))
    (hcost : ∀ {V : List Bool × List Bool → Bool}
      (M : TM2ComputableInPolyTime (encodingProd (encodingList Bool) (encodingList Bool)).encode
        encodingBoolBool.encode V) (q : Polynomial ℕ),
      ∃ P : Polynomial ℕ, ∀ x : List Bool,
        cost (genP M q) ⟨fun _ => 0, x, []⟩ + tail (genP M q) x ≤ P.eval x.length) :
    SatNPHard := by
  intro L hL
  obtain ⟨V, p, ⟨M⟩, hLV⟩ := hL
  obtain ⟨P, hP⟩ := hcost M p
  exact ⟨fun x => encCNF (rename (ν M.tm (HH M p x)) (theTab M p x)),
    ⟨progPoly (genP M p) (WF_genP M p) _ (hout M p) P hP⟩,
    fun x => (hLV x).trans (reduction_iff M p x)⟩

end B0001.CL
