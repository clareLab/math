module

public import B0001.CookLevin.Gen

@[expose] public section

noncomputable section

namespace B0001.CL

open Turing Computability B0001.Statements.PNP B0001.Statements.Logic Classical B0001.TM2Block
open B0001.TM2Block.Cmd (cseq lit clause)

attribute [local instance] Turing.FinTM2.kFin Turing.FinTM2.ΛFin Turing.FinTM2.σFin
  Turing.FinTM2.Γk₀Fin

inductive GR
  | n | cg | sg | base | w | q | t | h | bd | m | c1 | c2 | pw | nw | pc
  deriving DecidableEq

instance : Fintype GR :=
  ⟨{.n, .cg, .sg, .base, .w, .q, .t, .h, .bd, .m, .c1, .c2, .pw, .nw, .pc},
    fun x => by cases x <;> simp⟩

def copyR (dst src : GR) : Cmd GR := .seq (.clr dst) (.add dst src)

def mulC (dst src : GR) (k : ℕ) : Cmd GR := cseq (List.replicate k (.add dst src))

def mulStep (src : GR) : Cmd GR :=
  cseq [.clr .nw, copyR .pc .pw, .rep .pc (.add .nw src), copyR .pw .nw]

def polyP (P : Polynomial ℕ) (src dst : GR) : Cmd GR :=
  cseq ([.clr .pw, .addC .pw 1] ++
    (List.range (P.natDegree + 1)).map (fun i => cseq [mulC dst .pw (P.coeff i), mulStep src]))

section Program

variable {V : List Bool × List Bool → Bool}
  (M : TM2ComputableInPolyTime (encodingProd (encodingList Bool) (encodingList Bool)).encode
    encodingBoolBool.encode V) (q : Polynomial ℕ)

def initXbit (b : Bool) : Cmd GR :=
  cseq [clause [([.cg], cOff M.tm M.tm.k₀ (some (inA M (.inl b))), true)], .addC .cg (cK M.tm),
    .addC .n 1]

def initX : Cmd GR := .eachBit (initXbit M false) (initXbit M true)

def compPrm : Cmd GR := cseq [
  polyP q .n .q,
  copyR .m .n, .add .m .q,
  polyP M.time .m .t,
  copyR .h .n, .add .h .q, mulC .h .t (TMComp.maxPush M.tm), .addC .h (slack M.tm + 1),
  .clr .w, .addC .w (NC M.tm), mulC .w .h (cK M.tm),
  copyR .c1 .h, .subC .c1 (slack M.tm), .clr .bd, mulC .bd .c1 (cK M.tm)]

def initW : Cmd GR := cseq [copyR .c1 .q, .rep .c1 (cseq [
  clause [([.cg], cOff M.tm M.tm.k₀ none, true),
    ([.cg], cOff M.tm M.tm.k₀ (some (inA M (.inr false))), true),
    ([.cg], cOff M.tm M.tm.k₀ (some (inA M (.inr true))), true)],
  clause [([.cg], cOff M.tm M.tm.k₀ none, false), ([.cg], cK M.tm + cOff M.tm M.tm.k₀ none, true)],
  .addC .cg (cK M.tm)])]

def initR : Cmd GR := cseq [copyR .c1 .h, copyR .c2 .n, .rep .c2 (.subC .c1 1), copyR .c2 .q,
  .rep .c2 (.subC .c1 1),
  .rep .c1 (cseq [clause [([.cg], cOff M.tm M.tm.k₀ none, true)], .addC .cg (cK M.tm)])]

def initO : Cmd GR := cseq (((kList M.tm).filter (· ≠ M.tm.k₀)).map fun k =>
  cseq [.clr .cg, copyR .c1 .h,
    .rep .c1 (cseq [clause [([.cg], cOff M.tm k none, true)], .addC .cg (cK M.tm)])])

def boundaryK (k : M.tm.K) : Cmd GR :=
  cseq [copyR .cg .bd, cseq ((List.range (slack M.tm)).map fun _ =>
  cseq [clause [([.base, .cg], cOff M.tm k none, true)], .addC .cg (cK M.tm)])]

def boundaryP : Cmd GR := cseq [.clr .base, copyR .c1 .t, .addC .c1 1,
  .rep .c1 (cseq [cseq ((kList M.tm).map (boundaryK M)), .add .base .w])]

def hypL (θ : Win M.tm) : List (List GR × ℕ × Bool) :=
  ([.base], idxC M.tm θ.1, false) :: (kList M.tm).flatMap fun k =>
    (List.finRange (dep M.tm)).map fun i =>
      ([.base], i.val * cK M.tm + cOff M.tm k (θ.2 k i).val, false)

def shiftK (θ : Win M.tm) (k : M.tm.K) : Cmd GR := cseq [
  .clr .cg, .addC .cg (((eff M.tm θ).stk k).length * cK M.tm),
  .clr .sg, .addC .sg (dep M.tm * cK M.tm),
  copyR .c2 .h, .subC .c2 (slack M.tm + ((eff M.tm θ).stk k).length),
  .rep .c2 (cseq [cseq ((vlist M.tm k).map fun a =>
      clause (hypL M θ ++
        [([.base, .sg], cOff M.tm k a, false), ([.base, .w, .cg], cOff M.tm k a, true)])),
    .addC .cg (cK M.tm), .addC .sg (cK M.tm)])]

def transθ (θ : Win M.tm) : Cmd GR := cseq [
  clause (hypL M θ ++ [([.base, .w], idxC M.tm ((eff M.tm θ).l, (eff M.tm θ).var), true)]),
  cseq ((kList M.tm).flatMap fun k => (List.range ((eff M.tm θ).stk k).length).map fun i =>
    clause (hypL M θ ++ [([.base, .w], i * cK M.tm + cOff M.tm k ((eff M.tm θ).stk k)[i]?, true)])),
  cseq ((kList M.tm).map (shiftK M θ))]

def transP : Cmd GR := cseq [.clr .base, copyR .c1 .t,
  .rep .c1 (cseq [cseq ((wins M.tm).map (transθ M)), .add .base .w])]

def finCls (k : M.tm.K) (e : Option (M.tm.Γ k)) : Cmd GR :=
  cseq (((vlist M.tm k).filter (· ≠ e)).map fun a => clause [([.base, .cg], cOff M.tm k a, false)])

def finalK (k : M.tm.K) : Cmd GR := cseq [.clr .cg, finCls M k (((hcfg M).stk k)[0]?),
  .addC .cg (cK M.tm), copyR .c1 .h, .subC .c1 1,
  .rep .c1 (cseq [finCls M k none, .addC .cg (cK M.tm)])]

def finalP : Cmd GR := cseq [
  cseq (((Finset.univ : Finset (Option M.tm.Λ × M.tm.σ)).toList.filter
      (· ≠ ((hcfg M).l, (hcfg M).var))).map fun lv => clause [([.base], idxC M.tm lv, false)]),
  cseq ((kList M.tm).map (finalK M))]

def genP : Cmd GR := cseq [
  clause [([], idxC M.tm (some M.tm.main, M.tm.initialState), true)],
  initX M, compPrm M q, initW M, initR M, initO M, boundaryP M, transP M, finalP M]

end Program

section WF

open B0001.TM2Block.Cmd

variable {V : List Bool × List Bool → Bool}
  (M : TM2ComputableInPolyTime (encodingProd (encodingList Bool) (encodingList Bool)).encode
    encodingBoolBool.encode V) (q : Polynomial ℕ)

theorem not_touch_clause {x : GR} {ls : List (List GR × ℕ × Bool)} (h : ∀ l ∈ ls, x ∉ l.1) :
    ¬ touches x (clause ls) := fun ht => by
  obtain ⟨l, hl, hx⟩ := touches_clause ht
  exact h l hl hx

theorem not_touch_cseq {x : GR} {cs : List (Cmd GR)} (h : ∀ c ∈ cs, ¬ touches x c) :
    ¬ touches x (cseq cs) := fun ht => by
  obtain ⟨c, hc, h'⟩ := touches_cseq' ht
  exact h c hc h'

theorem WF_copyR {d s : GR} (h : d ≠ s) : WF (copyR d s) := ⟨trivial, h⟩

theorem WF_mulC {d s : GR} (h : d ≠ s) (k : ℕ) : WF (mulC d s k) :=
  WF_cseq _ (by intro c hc; simp only [List.mem_replicate] at hc; rw [hc.2]; exact h)

theorem WF_mulStep {s : GR} (h1 : s ≠ .nw) (h2 : s ≠ .pc) : WF (mulStep s) := by
  refine WF_cseq _ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro c (rfl | rfl | rfl | rfl)
  · trivial
  · exact WF_copyR (by decide)
  · refine ⟨show GR.nw ≠ s from Ne.symm h1, ?_⟩
    simp only [touches, not_or]
    exact ⟨by decide, h2⟩
  · exact WF_copyR (by decide)

theorem WF_polyP (P : Polynomial ℕ) {s d : GR} (hs1 : s ≠ .nw) (hs2 : s ≠ .pc)
    (hd : d ≠ .pw) : WF (polyP P s d) := by
  refine WF_cseq _ ?_
  intro c hc
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_range] at hc
  rcases hc with (rfl | rfl) | ⟨i, -, rfl⟩
  · trivial
  · trivial
  · refine WF_cseq _ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro c (rfl | rfl)
    · exact WF_mulC hd _
    · exact WF_mulStep hs1 hs2

theorem WF_genP : WF (genP M q) := by
  have hcl := fun ls => WF_clause (R := GR) ls
  refine WF_cseq _ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro c (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact hcl _
  · refine ⟨?_, ?_, ?_, ?_⟩
    all_goals first
      | exact WF_cseq _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]
                            rintro c (rfl | rfl | rfl) <;> first | exact hcl _ | trivial)
      | exact rdInp_cseq _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]
                               rintro c (rfl | rfl | rfl) <;>
                                 first | exact rdInp_clause _ | exact id)
  · refine WF_cseq _ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro c (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl)
    all_goals first
      | exact WF_polyP _ (by decide) (by decide) (by decide)
      | exact WF_copyR (by decide)
      | exact WF_mulC (by decide) _
      | (show (_ : GR) ≠ _; decide)
      | trivial
  · refine WF_cseq _ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro c (rfl | rfl)
    · exact WF_copyR (by decide)
    · refine ⟨WF_cseq _ ?_, not_touch_cseq ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro c (rfl | rfl | rfl) <;> first | exact hcl _ | trivial
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro c (rfl | rfl | rfl)
        · exact not_touch_clause (by simp)
        · exact not_touch_clause (by simp)
        · simp [touches]
  · refine WF_cseq _ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro c (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact WF_copyR (by decide)
    · exact WF_copyR (by decide)
    · exact ⟨trivial, by simp [touches]⟩
    · exact WF_copyR (by decide)
    · exact ⟨trivial, by simp [touches]⟩
    · refine ⟨WF_cseq _ ?_, not_touch_cseq ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro c (rfl | rfl) <;> first | exact hcl _ | trivial
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro c (rfl | rfl)
        · exact not_touch_clause (by simp)
        · simp [touches]
  · refine WF_cseq _ ?_
    simp only [List.mem_map, List.mem_filter]
    rintro c ⟨k, -, rfl⟩
    refine WF_cseq _ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro c (rfl | rfl | rfl)
    · trivial
    · exact WF_copyR (by decide)
    · refine ⟨WF_cseq _ ?_, not_touch_cseq ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro c (rfl | rfl) <;> first | exact hcl _ | trivial
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro c (rfl | rfl)
        · exact not_touch_clause (by simp)
        · simp [touches]
  · refine WF_cseq _ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro c (rfl | rfl | rfl | rfl)
    · trivial
    · exact WF_copyR (by decide)
    · trivial
    · have hk : ∀ k, WF (boundaryK M k) ∧ ¬ touches GR.c1 (boundaryK M k) := by
        intro k
        refine ⟨WF_cseq _ ?_, not_touch_cseq ?_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro c (rfl | rfl)
          · exact WF_copyR (by decide)
          · refine WF_cseq _ ?_
            simp only [List.mem_map, List.mem_range]
            rintro c ⟨j, -, rfl⟩
            refine WF_cseq _ ?_
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro c (rfl | rfl) <;> first | exact hcl _ | trivial
        · simp only [List.mem_cons, List.not_mem_nil, or_false]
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
      refine ⟨WF_cseq _ ?_, not_touch_cseq ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro c (rfl | rfl)
        · exact WF_cseq _ (by simp only [List.mem_map]; rintro c ⟨k, -, rfl⟩; exact (hk k).1)
        · show (GR.base : GR) ≠ GR.w; decide
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro c (rfl | rfl)
        · exact not_touch_cseq (by simp only [List.mem_map]; rintro c ⟨k, -, rfl⟩; exact (hk k).2)
        · simp [touches]
  · have hθ : ∀ θ, WF (transθ M θ) ∧ ¬ touches GR.c1 (transθ M θ) := by
      intro θ
      have hhypX : ∀ x : GR, x ≠ .base → ∀ l ∈ hypL M θ, x ∉ l.1 := by
        intro x hx l hl
        simp only [hypL, List.mem_cons, List.mem_flatMap, List.mem_map] at hl
        rcases hl with rfl | ⟨k, -, i, -, rfl⟩ <;> simpa using hx
      have hbody : ∀ (k : M.tm.K) (x : GR), x ≠ .base → x ≠ .sg → x ≠ .w → x ≠ .cg →
          ∀ a, ¬ touches x (clause (hypL M θ ++ [([.base, .sg], cOff M.tm k a, false),
            ([.base, .w, .cg], cOff M.tm k a, true)])) := by
        intro k x h1 h2 h3 h4 a
        refine not_touch_clause ?_
        intro l hl
        grind
      have hloop : ∀ (k : M.tm.K) (x : GR), x ≠ .base → x ≠ .sg → x ≠ .w → x ≠ .cg →
          ¬ touches x (cseq [cseq ((vlist M.tm k).map fun a =>
            clause (hypL M θ ++ [([.base, .sg], cOff M.tm k a, false),
              ([.base, .w, .cg], cOff M.tm k a, true)])),
            .addC .cg (cK M.tm), .addC .sg (cK M.tm)]) := by
        intro k x h1 h2 h3 h4
        refine not_touch_cseq ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro c (rfl | rfl | rfl)
        · refine not_touch_cseq ?_
          simp only [List.mem_map]
          rintro c ⟨a, -, rfl⟩
          exact hbody k x h1 h2 h3 h4 a
        · simp only [touches]; exact Ne.symm h4
        · simp only [touches]; exact Ne.symm h2
      have hsh : ∀ k, WF (shiftK M θ k) ∧ ¬ touches GR.c1 (shiftK M θ k) := by
        intro k
        refine ⟨WF_cseq _ ?_, not_touch_cseq ?_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro c (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
          · trivial
          · trivial
          · trivial
          · trivial
          · exact WF_copyR (by decide)
          · trivial
          · refine ⟨WF_cseq _ ?_, hloop k .c2 (by decide) (by decide) (by decide) (by decide)⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro c (rfl | rfl | rfl)
            · exact WF_cseq _ (by simp only [List.mem_map]; rintro c ⟨a, -, rfl⟩; exact hcl _)
            · trivial
            · trivial
        · simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro c (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
          · simp [touches]
          · simp [touches]
          · simp [touches]
          · simp [touches]
          · simp [touches, copyR]
          · simp [touches]
          · simp only [touches, not_or]
            exact ⟨by decide, hloop k .c1 (by decide) (by decide) (by decide) (by decide)⟩
      refine ⟨WF_cseq _ ?_, not_touch_cseq ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro c (rfl | rfl | rfl)
        · exact hcl _
        · exact WF_cseq _ (by grind)
        · exact WF_cseq _ (by simp only [List.mem_map]; rintro c ⟨k, -, rfl⟩; exact (hsh k).1)
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro c (rfl | rfl | rfl)
        · refine not_touch_clause ?_
          intro l hl
          grind
        · refine not_touch_cseq ?_
          simp only [List.mem_flatMap, List.mem_map]
          rintro c ⟨k, -, i, -, rfl⟩
          refine not_touch_clause ?_
          intro l hl
          grind
        · exact not_touch_cseq (by simp only [List.mem_map]; rintro c ⟨k, -, rfl⟩; exact (hsh k).2)
    refine WF_cseq _ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro c (rfl | rfl | rfl)
    · trivial
    · exact WF_copyR (by decide)
    · refine ⟨WF_cseq _ ?_, not_touch_cseq ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro c (rfl | rfl)
        · exact WF_cseq _ (by simp only [List.mem_map]; rintro c ⟨θ, -, rfl⟩; exact (hθ θ).1)
        · show (GR.base : GR) ≠ GR.w; decide
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro c (rfl | rfl)
        · exact not_touch_cseq (by simp only [List.mem_map]; rintro c ⟨θ, -, rfl⟩; exact (hθ θ).2)
        · simp [touches]
  · have hfc : ∀ k e, WF (finCls M k e) ∧ ¬ touches GR.c1 (finCls M k e) := by
      intro k e
      refine ⟨WF_cseq _ ?_, not_touch_cseq ?_⟩
      · simp only [List.mem_map]; rintro c ⟨a, -, rfl⟩; exact hcl _
      · simp only [List.mem_map]
        rintro c ⟨a, -, rfl⟩
        exact not_touch_clause (by simp)
    refine WF_cseq _ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro c (rfl | rfl)
    · exact WF_cseq _ (by simp only [List.mem_map]; rintro c ⟨lv, -, rfl⟩; exact hcl _)
    · refine WF_cseq _ ?_
      simp only [List.mem_map]
      rintro c ⟨k, -, rfl⟩
      refine WF_cseq _ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro c (rfl | rfl | rfl | rfl | rfl | rfl)
      · trivial
      · exact (hfc k _).1
      · trivial
      · exact WF_copyR (by decide)
      · trivial
      · refine ⟨WF_cseq _ ?_, not_touch_cseq ?_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro c (rfl | rfl)
          · exact (hfc k _).1
          · trivial
        · simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro c (rfl | rfl)
          · exact (hfc k _).2
          · simp [touches]

end WF

section Meaning

open B0001.TM2Block.Cmd

theorem encLit_bits (l : Lit) : encLit l = litBits l.1 l.2 := by
  obtain ⟨v, b⟩ := l
  simp only [encLit, litBits, tm2]
  congr 1
  induction v with
  | zero => rfl
  | succ v ih => simp [List.replicate_succ, ih, Nat.mul_succ]

theorem encClause_bits (c : Clause) : encClause c = clauseBits c := by
  simp only [encClause, clauseBits]
  congr 1
  congr 1
  funext l
  exact encLit_bits l

theorem encCNF_rename {D : Type} (ν : D → ℕ) (φ : GCNF D) :
    encCNF (rename ν φ) = φ.flatMap fun c => clauseBits (c.map fun l => (ν l.1, l.2)) := by
  simp [encCNF, rename, encClause_bits, List.flatMap_map]

theorem eval_copyR {d s : GR} (h : d ≠ s) (st : St GR) :
    eval (copyR d s) st = ⟨Function.update st.regs d (st.regs s), st.inp, st.outr⟩ := by
  simp [copyR, eval, Function.update_of_ne (Ne.symm h), Function.update_idem]

theorem eval_mulC {d s : GR} (h : d ≠ s) : ∀ (k : ℕ) (st : St GR),
    eval (mulC d s k) st = ⟨Function.update st.regs d (st.regs d + k * st.regs s), st.inp, st.outr⟩
  | 0, st => by simp [mulC, cseq, eval]
  | k + 1, st => by
      simp only [mulC, List.replicate_succ, cseq] at *
      simp only [eval]
      rw [show cseq (List.replicate k (Cmd.add d s)) = mulC d s k from rfl, eval_mulC h k]
      simp only [Function.update_self, Function.update_of_ne (Ne.symm h), Function.update_idem,
        St.mk.injEq, and_true]
      congr 1; ring

theorem eval_mulStep {s : GR} (h1 : s ≠ .nw) (h2 : s ≠ .pc) (st : St GR) :
    (eval (mulStep s) st).regs .pw = st.regs .pw * st.regs s ∧
      (eval (mulStep s) st).inp = st.inp ∧ (eval (mulStep s) st).outr = st.outr ∧
      ∀ r, r ≠ .pw → r ≠ .nw → r ≠ .pc → (eval (mulStep s) st).regs r = st.regs r := by
  have hb : ¬ touches GR.pc (Cmd.add GR.nw s) := by
    simp only [touches, not_or]; exact ⟨by decide, h2⟩
  have key : ∀ (j : ℕ) (st' : St GR), (eval (Cmd.add GR.nw s))^[j] st' =
      ⟨Function.update st'.regs .nw (st'.regs .nw + j * st'.regs s), st'.inp, st'.outr⟩ := by
    intro j
    induction j with
    | zero => intro st'; simp
    | succ j ih =>
        intro st'
        rw [Function.iterate_succ_apply', ih]
        simp only [eval, Function.update_self, Function.update_idem, Function.update_of_ne h1,
          St.mk.injEq, and_true]
        congr 1; ring
  simp only [mulStep, eval_cseq, List.foldl_cons, List.foldl_nil]
  rw [show eval (Cmd.clr GR.nw) st = ⟨Function.update st.regs .nw 0, st.inp, st.outr⟩ from rfl,
    eval_copyR (by decide), eval_rep _ _ hb, key, eval_copyR (by decide)]
  simp_all

theorem eval_polyP (P : Polynomial ℕ) {s d : GR} (hs1 : s ≠ .nw) (hs2 : s ≠ .pc) (hs3 : s ≠ .pw)
    (hd1 : d ≠ .pw) (hd2 : d ≠ .nw) (hd3 : d ≠ .pc) (hsd : s ≠ d) (st : St GR) :
    (eval (polyP P s d) st).regs d = st.regs d + P.eval (st.regs s) ∧
      (eval (polyP P s d) st).inp = st.inp ∧ (eval (polyP P s d) st).outr = st.outr ∧
      ∀ r, r ≠ d → r ≠ .pw → r ≠ .nw → r ≠ .pc → (eval (polyP P s d) st).regs r = st.regs r := by
  have step : ∀ (i : ℕ) (st' : St GR), st'.regs s = st.regs s →
      (eval (cseq [mulC d .pw (P.coeff i), mulStep s]) st').regs d =
          st'.regs d + P.coeff i * st'.regs .pw ∧
        (eval (cseq [mulC d .pw (P.coeff i), mulStep s]) st').regs .pw = st'.regs .pw * st.regs s ∧
        (eval (cseq [mulC d .pw (P.coeff i), mulStep s]) st').inp = st'.inp ∧
        (eval (cseq [mulC d .pw (P.coeff i), mulStep s]) st').outr = st'.outr ∧
        ∀ r, r ≠ d → r ≠ .pw → r ≠ .nw → r ≠ .pc →
          (eval (cseq [mulC d .pw (P.coeff i), mulStep s]) st').regs r = st'.regs r := by
    intro i st' hs
    simp only [eval_cseq, List.foldl_cons, List.foldl_nil]
    rw [eval_mulC hd1]
    obtain ⟨m1, m2, m3, m4⟩ := eval_mulStep hs1 hs2
      ⟨Function.update st'.regs d (st'.regs d + P.coeff i * st'.regs .pw), st'.inp, st'.outr⟩
    grind
  set st₁ : St GR := ⟨Function.update (Function.update st.regs .pw 0) .pw
    ((Function.update st.regs .pw 0) .pw + 1), st.inp, st.outr⟩ with hst₁
  have h₁d : st₁.regs d = st.regs d := by simp [hst₁, Function.update_of_ne hd1]
  have h₁s : st₁.regs s = st.regs s := by simp [hst₁, Function.update_of_ne hs3]
  have h₁p : st₁.regs .pw = 1 := by simp [hst₁]
  have h₁r : ∀ r, r ≠ .pw → st₁.regs r = st.regs r := by simp_all
  have inv : ∀ k : ℕ,
      let t := ((List.range k).map (fun i => cseq [mulC d .pw (P.coeff i), mulStep s])).foldl
        (fun t c => eval c t) st₁
      t.regs d = st.regs d + ∑ i ∈ Finset.range k, P.coeff i * st.regs s ^ i ∧
        t.regs .pw = st.regs s ^ k ∧ t.regs s = st.regs s ∧ t.inp = st.inp ∧ t.outr = st.outr ∧
        ∀ r, r ≠ d → r ≠ .pw → r ≠ .nw → r ≠ .pc → t.regs r = st.regs r := by
    intro k
    induction k with
    | zero =>
        simp_all
    | succ k ih =>
        simp only at ih
        obtain ⟨i1, i2, i3, i4, i5, i6⟩ := ih
        simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil]
        obtain ⟨s1, s2, s3, s4, s5⟩ := step k _ i3
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [s1, i1, i2, Finset.sum_range_succ]; ring
        · rw [s2, i2, pow_succ]
        · rw [s5 s hsd hs3 hs1 hs2, i3]
        · rw [s3, i4]
        · rw [s4, i5]
        · intro r hr1 hr2 hr3 hr4; rw [s5 r hr1 hr2 hr3 hr4, i6 r hr1 hr2 hr3 hr4]
  obtain ⟨f1, -, -, f4, f5, f6⟩ := inv (P.natDegree + 1)
  have hfold : eval (polyP P s d) st =
      ((List.range (P.natDegree + 1)).map (fun i => cseq [mulC d .pw (P.coeff i), mulStep s])).foldl
        (fun t c => eval c t) st₁ := by
    simp only [polyP, eval_cseq, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rfl
  rw [hfold]
  refine ⟨?_, f4, f5, f6⟩
  rw [f1, Polynomial.eval_eq_sum_range]

end Meaning

theorem St.ext' {s t : St GR} (h1 : s.regs = t.regs) (h2 : s.inp = t.inp) (h3 : s.outr = t.outr) :
    s = t := by
  obtain ⟨_, _, _⟩ := s; obtain ⟨_, _, _⟩ := t; simp only at h1 h2 h3; subst h1 h2 h3; rfl

section Phases

open B0001.TM2Block.Cmd

variable {V : List Bool × List Bool → Bool}
  (M : TM2ComputableInPolyTime (encodingProd (encodingList Bool) (encodingList Bool)).encode
    encodingBoolBool.encode V) (q : Polynomial ℕ)

theorem iter_adv (b : Cmd GR) (g : GR) (δ : ℕ) (F : ℕ → List Bool) (rg : GR → ℕ) (i : List Bool)
    (hb : ∀ c o, eval b ⟨Function.update rg g c, i, o⟩ =
      ⟨Function.update rg g (c + δ), i, (F c).reverse ++ o⟩) :
    ∀ (j c : ℕ) (o : List Bool), (eval b)^[j] ⟨Function.update rg g c, i, o⟩ =
      ⟨Function.update rg g (c + j * δ), i,
        ((List.range j).flatMap fun t => F (c + t * δ)).reverse ++ o⟩
  | 0, c, o => by simp
  | j + 1, c, o => by
      rw [Function.iterate_succ_apply, hb, iter_adv b g δ F rg i hb j]
      simp only [St.mk.injEq, true_and]
      refine ⟨by congr 1; ring, ?_⟩
      rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, List.reverse_append,
        List.append_assoc]
      grind

def xBits (c : ℕ) : List Bool → List Bool
  | [] => []
  | b :: bs =>
    clauseBits [(c + cOff M.tm M.tm.k₀ (some (inA M (.inl b))), true)] ++ xBits (c + cK M.tm) bs

theorem eval_initXbit (b : Bool) (s : St GR) :
    eval (initXbit M b) s =
      ⟨Function.update (Function.update s.regs .cg (s.regs .cg + cK M.tm)) .n (s.regs .n + 1),
        s.inp,
        (clauseBits [(s.regs .cg + cOff M.tm M.tm.k₀ (some (inA M (.inl b))), true)]).reverse ++
          s.outr⟩ := by
  simp only [initXbit, eval_cseq, List.foldl_cons, List.foldl_nil, eval_clause]
  simp [eval]

theorem eval_initX (s : St GR) :
    eval (initX M) s =
      ⟨Function.update (Function.update s.regs .cg (s.regs .cg + s.inp.length * cK M.tm)) .n
          (s.regs .n + s.inp.length), [], (xBits M (s.regs .cg) s.inp).reverse ++ s.outr⟩ := by
  simp only [initX, eval]
  generalize hl : s.inp = l
  induction l generalizing s with
  | nil =>
      obtain ⟨rg, i, o⟩ := s
      aesop
  | cons b bs ih =>
      simp only [bitSem]
      have e : (if b then eval (initXbit M true) else eval (initXbit M false)) =
          eval (initXbit M b) := by cases b <;> rfl
      rw [e, eval_initXbit, ih _ rfl]
      refine St.ext' ?_ rfl ?_
      · grind
      · simp [xBits, List.reverse_append, List.append_assoc]

end Phases

section CompPrm

open B0001.TM2Block.Cmd

variable {V : List Bool × List Bool → Bool}
  (M : TM2ComputableInPolyTime (encodingProd (encodingList Bool) (encodingList Bool)).encode
    encodingBoolBool.encode V) (q : Polynomial ℕ)

def cpL2 : List (Cmd GR) := [copyR .m .n, .add .m .q]

def cpL4 : List (Cmd GR) :=
  [copyR .h .n, .add .h .q, mulC .h .t (TMComp.maxPush M.tm), .addC .h (slack M.tm + 1),
    .clr .w, .addC .w (NC M.tm), mulC .w .h (cK M.tm),
    copyR .c1 .h, .subC .c1 (slack M.tm), .clr .bd, mulC .bd .c1 (cK M.tm)]

theorem compPrm_split (s : St GR) :
    eval (compPrm M q) s = (cpL4 M).foldl (fun t c => eval c t)
      (eval (polyP M.time .m .t) (cpL2.foldl (fun t c => eval c t) (eval (polyP q .n .q) s))) := by
  rfl

theorem fold_cpL2 (u : St GR) :
    cpL2.foldl (fun t c => eval c t) u =
      ⟨Function.update u.regs .m (u.regs .n + u.regs .q), u.inp, u.outr⟩ := by
  simp only [cpL2, List.foldl_cons, List.foldl_nil]
  rw [eval_copyR (by decide)]
  simp [eval, Function.update_idem]

theorem fold_cpL4 (u : St GR) :
    let v := (cpL4 M).foldl (fun t c => eval c t) u
    v.regs .h = u.regs .n + u.regs .q + TMComp.maxPush M.tm * u.regs .t + (slack M.tm + 1) ∧
      v.regs .w = NC M.tm + cK M.tm * v.regs .h ∧
      v.regs .bd = cK M.tm * (v.regs .h - slack M.tm) ∧
      v.inp = u.inp ∧ v.outr = u.outr ∧
      ∀ r, r ≠ .h → r ≠ .w → r ≠ .c1 → r ≠ .bd → v.regs r = u.regs r := by
  simp only [cpL4, List.foldl_cons, List.foldl_nil]
  rw [eval_copyR (by decide)]
  simp only [eval]
  rw [eval_mulC (by decide)]
  simp only
  rw [eval_mulC (by decide), eval_copyR (by decide)]
  simp only
  rw [eval_mulC (by decide)]
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_⟩
  · simp
  · simp
  · simp
  · intro r h1 h2 h3 h4
    simp [h1, h2, h3, h4]

theorem eval_compPrm (s : St GR) (hq : s.regs .q = 0) (ht : s.regs .t = 0) :
    let s' := eval (compPrm M q) s
    s'.regs .q = q.eval (s.regs .n) ∧
      s'.regs .t = M.time.eval (s.regs .n + q.eval (s.regs .n)) ∧
      s'.regs .h = s.regs .n + q.eval (s.regs .n) +
        TMComp.maxPush M.tm * M.time.eval (s.regs .n + q.eval (s.regs .n)) + (slack M.tm + 1) ∧
      s'.regs .w = NC M.tm + cK M.tm * s'.regs .h ∧
      s'.regs .bd = cK M.tm * (s'.regs .h - slack M.tm) ∧
      s'.regs .n = s.regs .n ∧ s'.regs .cg = s.regs .cg ∧ s'.regs .base = s.regs .base ∧
      s'.inp = s.inp ∧ s'.outr = s.outr := by
  intro s'
  have hs' : s' = _ := compPrm_split M q s
  obtain ⟨a1, a2, a3, a4⟩ := eval_polyP q (s := .n) (d := .q) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) s
  set s1 := eval (polyP q .n .q) s with hs1
  set s2 := cpL2.foldl (fun t c => eval c t) s1 with hs2
  rw [fold_cpL2] at hs2
  obtain ⟨b1, b2, b3, b4⟩ := eval_polyP M.time (s := .m) (d := .t) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) s2
  set s3 := eval (polyP M.time .m .t) s2 with hs3
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := fold_cpL4 M s3
  rw [← hs'] at c1 c2 c3 c4 c5 c6
  have hn1 : s1.regs .n = s.regs .n := a4 .n (by decide) (by decide) (by decide) (by decide)
  have hq1 : s1.regs .q = q.eval (s.regs .n) := by rw [a1, hq, Nat.zero_add]
  have ht1 : s1.regs .t = 0 := by rw [a4 .t (by decide) (by decide) (by decide) (by decide), ht]
  have hm2 : s2.regs .m = s.regs .n + q.eval (s.regs .n) := by rw [hs2]; simp [hn1, hq1]
  have hn2 : s2.regs .n = s.regs .n := by rw [hs2]; simp [hn1]
  have hq2 : s2.regs .q = q.eval (s.regs .n) := by rw [hs2]; simp [hq1]
  have ht2 : s2.regs .t = 0 := by rw [hs2]; simp [ht1]
  have ht3 : s3.regs .t = M.time.eval (s.regs .n + q.eval (s.regs .n)) := by
    rw [b1, ht2, hm2, Nat.zero_add]
  have hn3 : s3.regs .n = s.regs .n := by
    rw [b4 .n (by decide) (by decide) (by decide) (by decide), hn2]
  have hq3 : s3.regs .q = q.eval (s.regs .n) := by
    rw [b4 .q (by decide) (by decide) (by decide) (by decide), hq2]
  have frame : ∀ r : GR, r ≠ .q → r ≠ .t → r ≠ .m → r ≠ .pw → r ≠ .nw → r ≠ .pc →
      s3.regs r = s.regs r := by
    intro r r1 r2 r3 r4 r5 r6
    rw [b4 r r2 r4 r5 r6, hs2]
    simp only [Function.update_apply, if_neg r3]
    exact a4 r r1 r4 r5 r6
  refine ⟨?_, ?_, ?_, c2, c3, ?_, ?_, ?_, ?_, ?_⟩
  · rw [c6 .q (by decide) (by decide) (by decide) (by decide), hq3]
  · rw [c6 .t (by decide) (by decide) (by decide) (by decide), ht3]
  · rw [c1, hn3, hq3, ht3]
  · rw [c6 .n (by decide) (by decide) (by decide) (by decide), hn3]
  · rw [c6 .cg (by decide) (by decide) (by decide) (by decide)]
    exact frame .cg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [c6 .base (by decide) (by decide) (by decide) (by decide)]
    exact frame .base (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [c4, b2, hs2, a2]
  · rw [c5, b3, hs2, a3]

end CompPrm

end B0001.CL
