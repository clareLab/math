module

public import Mathlib
public import B0001.Statements.PNP
public import B0001.CookLevin.Step
public import B0001.TM2.Comp

@[expose] public section

noncomputable section

namespace B0001.CL

open Turing Computability B0001.Statements.PNP B0001.Statements.Logic Classical

abbrev GCNF (D : Type) : Type := List (List (D × Bool))

def GHolds {D : Type} (α : D → Bool) (φ : GCNF D) : Prop :=
  ∀ c ∈ φ, ∃ l ∈ c, α l.1 = l.2

def rename {D : Type} (ν : D → ℕ) (φ : GCNF D) : CNF :=
  φ.map (List.map fun l => (ν l.1, l.2))

theorem sat_rename {D : Type} (ν : D → ℕ) (φ : GCNF D)
    (hν : ∀ c ∈ φ, ∀ l ∈ c, ∀ c' ∈ φ, ∀ l' ∈ c', ν l.1 = ν l'.1 → l.1 = l'.1) :
    Sat (rename ν φ) ↔ ∃ α : D → Bool, GHolds α φ := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun d => a (ν d), fun c hc => ?_⟩
    obtain ⟨l, hl, hlh⟩ := ha _ (List.mem_map.2 ⟨c, hc, rfl⟩)
    obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl
    exact ⟨l0, hl0, hlh⟩
  · rintro ⟨α, hα⟩
    let S : D → Prop := fun d => ∃ c ∈ φ, ∃ l ∈ c, l.1 = d
    let a : ℕ → Bool := fun v => if h : ∃ d, S d ∧ ν d = v then α h.choose else false
    refine ⟨a, fun c hc => ?_⟩
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc
    obtain ⟨l, hl, hlh⟩ := hα c0 hc0
    refine ⟨(ν l.1, l.2), List.mem_map.2 ⟨l, hl, rfl⟩, ?_⟩
    have hex : ∃ d, S d ∧ ν d = ν l.1 := ⟨l.1, ⟨c0, hc0, l, hl, rfl⟩, rfl⟩
    show a (ν l.1) = l.2
    grind

attribute [local instance] Turing.FinTM2.kFin Turing.FinTM2.ΛFin Turing.FinTM2.σFin
  Turing.FinTM2.Γk₀Fin

section Machine

variable (tm : FinTM2)

def dep : ℕ := Finset.univ.sup fun l => Finset.univ.sup fun k => popsOn k (tm.m l)

theorem popsOn_le_dep (l : tm.Λ) (k : tm.K) : popsOn k (tm.m l) ≤ dep tm :=
  le_trans (Finset.le_sup (f := fun k => popsOn k (tm.m l)) (Finset.mem_univ k))
    (Finset.le_sup (f := fun l => Finset.univ.sup fun k => popsOn k (tm.m l)) (Finset.mem_univ l))

def next (c : TM2.Cfg tm.Γ tm.Λ tm.σ) : TM2.Cfg tm.Γ tm.Λ tm.σ :=
  (TM2.step tm.m c).getD c

def pushImg (k : tm.K) : TM2.Stmt tm.Γ tm.Λ tm.σ → Finset (tm.Γ k)
  | .push k' f _ =>
      if h : k' = k then Finset.univ.image (fun v => cast (congrArg tm.Γ h) (f v)) else ∅
  | _ => ∅

def vals (k : tm.K) : Finset (tm.Γ k) :=
  (Finset.univ.biUnion fun l => (TM2.stmts₁ (tm.m l)).biUnion (pushImg tm k)) ∪
    (if h : k = tm.k₀ then (by subst h; exact Finset.univ) else ∅)

def vset (k : tm.K) : Finset (Option (tm.Γ k)) :=
  insert none ((vals tm k).map ⟨some, Option.some_injective _⟩)

def Good (c : TM2.Cfg tm.Γ tm.Λ tm.σ) : Prop :=
  ∀ k, ∀ a ∈ c.stk k, a ∈ vals tm k

theorem mem_vals_input (a : tm.Γ tm.k₀) : a ∈ vals tm tm.k₀ := by
  simp [vals]

theorem mem_vals_push {l : tm.Λ} {k : tm.K} {f : tm.σ → tm.Γ k} {q : TM2.Stmt tm.Γ tm.Λ tm.σ}
    (h : TM2.Stmt.push k f q ∈ TM2.stmts₁ (tm.m l)) (v : tm.σ) : f v ∈ vals tm k := by
  simp only [vals, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
  left
  exact ⟨l, _, h, by simp [pushImg]⟩

end Machine

section Machine2

variable (tm : FinTM2)

theorem stmts₁_sub_push {k : tm.K} {f : tm.σ → tm.Γ k} {q : TM2.Stmt tm.Γ tm.Λ tm.σ} :
    q ∈ TM2.stmts₁ (TM2.Stmt.push k f q) := by
  rw [TM2.stmts₁]; exact Finset.mem_insert_of_mem TM2.stmts₁_self

theorem stepAux_good (l : tm.Λ) : ∀ (q : TM2.Stmt tm.Γ tm.Λ tm.σ), q ∈ TM2.stmts₁ (tm.m l) →
    ∀ (v : tm.σ) (S : ∀ k, List (tm.Γ k)), (∀ k, ∀ a ∈ S k, a ∈ vals tm k) →
    ∀ k, ∀ a ∈ (TM2.stepAux q v S).stk k, a ∈ vals tm k
  | .push k' f q, hq, v, S, hS => by
      have hq' : q ∈ TM2.stmts₁ (tm.m l) := TM2.stmts₁_trans hq (stmts₁_sub_push tm)
      refine stepAux_good l q hq' v _ ?_
      intro k a ha
      by_cases h : k = k'
      · subst h
        simp only [Function.update_self, List.mem_cons] at ha
        rcases ha with rfl | ha
        · exact mem_vals_push tm hq v
        · exact hS k a ha
      · rw [Function.update_of_ne h] at ha; exact hS k a ha
  | .peek k' f q, hq, v, S, hS => by
      have hq' : q ∈ TM2.stmts₁ (tm.m l) :=
        TM2.stmts₁_trans hq (by rw [TM2.stmts₁]; exact Finset.mem_insert_of_mem TM2.stmts₁_self)
      exact stepAux_good l q hq' _ S hS
  | .pop k' f q, hq, v, S, hS => by
      have hq' : q ∈ TM2.stmts₁ (tm.m l) :=
        TM2.stmts₁_trans hq (by rw [TM2.stmts₁]; exact Finset.mem_insert_of_mem TM2.stmts₁_self)
      refine stepAux_good l q hq' _ _ ?_
      intro k a ha
      by_cases h : k = k'
      · subst h
        simp only [Function.update_self] at ha
        exact hS k a (List.mem_of_mem_tail ha)
      · rw [Function.update_of_ne h] at ha; exact hS k a ha
  | .load f q, hq, v, S, hS => by
      have hq' : q ∈ TM2.stmts₁ (tm.m l) :=
        TM2.stmts₁_trans hq (by rw [TM2.stmts₁]; exact Finset.mem_insert_of_mem TM2.stmts₁_self)
      exact stepAux_good l q hq' _ S hS
  | .branch f q₁ q₂, hq, v, S, hS => by
      have h₁ : q₁ ∈ TM2.stmts₁ (tm.m l) := TM2.stmts₁_trans hq (by
        rw [TM2.stmts₁]
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _ TM2.stmts₁_self))
      have h₂ : q₂ ∈ TM2.stmts₁ (tm.m l) := TM2.stmts₁_trans hq (by
        rw [TM2.stmts₁]
        exact Finset.mem_insert_of_mem (Finset.mem_union_right _ TM2.stmts₁_self))
      simp only [TM2.stepAux]
      cases f v
      · exact stepAux_good l q₂ h₂ v S hS
      · exact stepAux_good l q₁ h₁ v S hS
  | .goto f, _, v, S, hS => by simpa [TM2.stepAux] using hS
  | .halt, _, v, S, hS => by simpa [TM2.stepAux] using hS

theorem next_good {c : TM2.Cfg tm.Γ tm.Λ tm.σ} (hc : Good tm c) : Good tm (next tm c) := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => exact hc
  | some l =>
      exact stepAux_good tm l (tm.m l) TM2.stmts₁_self v S hc

theorem next_len (c : TM2.Cfg tm.Γ tm.Λ tm.σ) (k : tm.K) :
    ((next tm c).stk k).length ≤ (c.stk k).length + TMComp.maxPush tm := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => simp [next, TM2.step]
  | some l =>
      exact TMComp.step_len tm _ (TM2.stepAux (tm.m l) v S) rfl k

theorem iter_next_len (c : TM2.Cfg tm.Γ tm.Λ tm.σ) (k : tm.K) : ∀ r : ℕ,
    (((next tm)^[r] c).stk k).length ≤ (c.stk k).length + TMComp.maxPush tm * r
  | 0 => by simp
  | r + 1 => by
      rw [Function.iterate_succ_apply']
      have h1 := iter_next_len c k r
      have h2 := next_len tm ((next tm)^[r] c) k
      rw [Nat.mul_succ]; omega

theorem iter_next_good {c : TM2.Cfg tm.Γ tm.Λ tm.σ} (hc : Good tm c) : ∀ r : ℕ,
    Good tm ((next tm)^[r] c)
  | 0 => hc
  | r + 1 => by
      rw [Function.iterate_succ_apply']
      exact next_good tm (iter_next_good hc r)

theorem next_halt : ∀ (s : ℕ) (c h : TM2.Cfg tm.Γ tm.Λ tm.σ),
    (flip bind (TM2.step tm.m))^[s] (some c) = some h → h.l = none →
    ∀ t, s ≤ t → (next tm)^[t] c = h := by
  intro s
  induction s with
  | zero =>
      intro c h hs hl t _
      simp only [Function.iterate_zero, id_eq, Option.some.injEq] at hs
      subst hs
      induction t with
      | zero => rfl
      | succ t ih =>
          rw [Function.iterate_succ_apply', ih (Nat.zero_le _)]
          obtain ⟨l, v, S⟩ := c
          aesop
  | succ s ih =>
      intro c h hs hl t ht
      rw [Function.iterate_succ_apply] at hs
      cases hc : TM2.step tm.m c with
      | none =>
          have : (flip bind (TM2.step tm.m)) (some c) = none := by aesop
          rw [this] at hs
          have hnone : ∀ n : ℕ, (flip bind (TM2.step tm.m))^[n] none = none := by
            intro n; induction n with
            | zero => rfl
            | succ n ihn => rw [Function.iterate_succ_apply]; exact ihn
          rw [hnone] at hs; exact absurd hs (by simp)
      | some c' =>
          have h1 : (flip bind (TM2.step tm.m)) (some c) = some c' := by aesop
          rw [h1] at hs
          obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
          rw [Function.iterate_succ_apply]
          have hn : next tm c = c' := by simp [next, hc]
          simp_all

abbrev Win : Type := (Option tm.Λ × tm.σ) × ((k : tm.K) → Fin (dep tm) → ↥(vset tm k))

def wtop (θ : Win tm) (k : tm.K) : List (tm.Γ k) :=
  (List.ofFn fun i => (θ.2 k i).val).reduceOption

def eff (θ : Win tm) : TM2.Cfg tm.Γ tm.Λ tm.σ :=
  match θ.1.1 with
  | some l => TM2.stepAux (tm.m l) θ.1.2 (wtop tm θ)
  | none => ⟨none, θ.1.2, wtop tm θ⟩

theorem cell_mem_vset {c : TM2.Cfg tm.Γ tm.Λ tm.σ} (hc : Good tm c) (k : tm.K) (i : ℕ) :
    (c.stk k)[i]? ∈ vset tm k := by
  cases h : (c.stk k)[i]? with
  | none => simp [vset]
  | some a =>
      have ha : a ∈ c.stk k := List.mem_of_getElem? h
      simp [vset, hc k a ha]

def winOf (c : TM2.Cfg tm.Γ tm.Λ tm.σ) (hc : Good tm c) : Win tm :=
  ((c.l, c.var), fun k i => ⟨(c.stk k)[i.val]?, cell_mem_vset tm hc k i⟩)

theorem ofFn_reduce {α : Type} : ∀ (d : ℕ) (l : List α),
    (List.ofFn fun i : Fin d => l[i.val]?).reduceOption = l.take d
  | 0, l => by simp
  | d + 1, [] => by simp
  | d + 1, a :: l => by
      rw [List.ofFn_succ]
      simp only [Fin.val_zero, List.getElem?_cons_zero, Fin.val_succ, List.getElem?_cons_succ,
        List.take_succ_cons]
      rw [List.reduceOption_cons_of_some, ofFn_reduce d l]

theorem wtop_winOf (c : TM2.Cfg tm.Γ tm.Λ tm.σ) (hc : Good tm c) (k : tm.K) :
    wtop tm (winOf tm c hc) k = (c.stk k).take (dep tm) :=
  ofFn_reduce (dep tm) (c.stk k)

theorem cfgExt {c c' : TM2.Cfg tm.Γ tm.Λ tm.σ} (hl : c.l = c'.l) (hv : c.var = c'.var)
    (hs : ∀ k, c.stk k = c'.stk k) : c = c' := by
  obtain ⟨l, v, S⟩ := c
  obtain ⟨l', v', S'⟩ := c'
  aesop

theorem next_eq_eff (c : TM2.Cfg tm.Γ tm.Λ tm.σ) (hc : Good tm c) :
    next tm c = ⟨(eff tm (winOf tm c hc)).l, (eff tm (winOf tm c hc)).var,
      fun k => (eff tm (winOf tm c hc)).stk k ++ (c.stk k).drop (dep tm)⟩ := by
  obtain ⟨l, v, S⟩ := c
  have hw : ∀ k, wtop tm (winOf tm ⟨l, v, S⟩ hc) k = (S k).take (dep tm) :=
    fun k => wtop_winOf tm _ hc k
  cases l with
  | none =>
      have he : eff tm (winOf tm ⟨none, v, S⟩ hc) =
          ⟨none, v, wtop tm (winOf tm ⟨none, v, S⟩ hc)⟩ := rfl
      aesop
  | some l =>
      have he : eff tm (winOf tm ⟨some l, v, S⟩ hc) =
          TM2.stepAux (tm.m l) v (wtop tm (winOf tm ⟨some l, v, S⟩ hc)) := rfl
      have hw' : wtop tm (winOf tm ⟨some l, v, S⟩ hc) = win (fun _ => dep tm) S := funext hw
      rw [he, hw']
      show TM2.stepAux (tm.m l) v S = _
      exact stepAux_window (tm.m l) (fun _ => dep tm) (fun k => popsOn_le_dep tm l k) v S

end Machine2

section Clauses

variable (tm : FinTM2)

inductive D
  | ctrl (r : ℕ) (lv : Option tm.Λ × tm.σ)
  | cell (r : ℕ) (k : tm.K) (i : ℕ) (a : Option (tm.Γ k))

def kList : List tm.K := Finset.univ.toList

theorem mem_kList (k : tm.K) : k ∈ kList tm := by simp [kList]

def wins : List (Win tm) := Finset.univ.toList

def hyps (r : ℕ) (θ : Win tm) : List (D tm × Bool) :=
  (D.ctrl r θ.1, false) :: (kList tm).flatMap fun k =>
    (List.finRange (dep tm)).map fun i : Fin (dep tm) => (D.cell r k i.val (θ.2 k i).val, false)

def slack : ℕ := dep tm + TMComp.maxPush tm

def transCl (H r : ℕ) (θ : Win tm) : GCNF (D tm) :=
  [hyps tm r θ ++ [(D.ctrl (r + 1) ((eff tm θ).l, (eff tm θ).var), true)]] ++
  (kList tm).flatMap (fun k => (List.range ((eff tm θ).stk k).length).map fun i =>
    hyps tm r θ ++ [(D.cell (r + 1) k i ((eff tm θ).stk k)[i]?, true)]) ++
  (kList tm).flatMap (fun k =>
    ((List.range (H - slack tm)).filter (((eff tm θ).stk k).length ≤ ·)).flatMap fun i =>
      (vset tm k).toList.map fun a =>
        hyps tm r θ ++ [(D.cell r k (i + dep tm - ((eff tm θ).stk k).length) a, false),
          (D.cell (r + 1) k i a, true)])

def initCl (inA : Bool ⊕ Bool → tm.Γ tm.k₀) (x : List Bool) (Q H : ℕ) : GCNF (D tm) :=
  [[(D.ctrl 0 (some tm.main, tm.initialState), true)]] ++
  (List.range H).flatMap (fun i =>
    if i < x.length then [[(D.cell 0 tm.k₀ i (some (inA (.inl (x.getD i false)))), true)]]
    else if i < x.length + Q then
      [[(D.cell 0 tm.k₀ i none, true), (D.cell 0 tm.k₀ i (some (inA (.inr false))), true),
          (D.cell 0 tm.k₀ i (some (inA (.inr true))), true)],
        [(D.cell 0 tm.k₀ i none, false), (D.cell 0 tm.k₀ (i + 1) none, true)]]
    else [[(D.cell 0 tm.k₀ i none, true)]]) ++
  (kList tm).flatMap (fun k =>
    if k = tm.k₀ then [] else (List.range H).map fun i => [(D.cell 0 k i none, true)])

def boundaryCl (T H : ℕ) : GCNF (D tm) :=
  (List.range (T + 1)).flatMap fun r => (kList tm).flatMap fun k =>
    ((List.range H).filter (H - slack tm ≤ ·)).map fun i => [(D.cell r k i none, true)]

def finalCl (T H : ℕ) (hc : TM2.Cfg tm.Γ tm.Λ tm.σ) : GCNF (D tm) :=
  ((Finset.univ : Finset (Option tm.Λ × tm.σ)).toList.filter (· ≠ (hc.l, hc.var))).map
      (fun lv => [(D.ctrl T lv, false)]) ++
  (kList tm).flatMap fun k => (List.range H).flatMap fun i =>
    ((vset tm k).toList.filter (· ≠ (hc.stk k)[i]?)).map fun a => [(D.cell T k i a, false)]

def tab (inA : Bool ⊕ Bool → tm.Γ tm.k₀) (x : List Bool) (Q T H : ℕ)
    (hc : TM2.Cfg tm.Γ tm.Λ tm.σ) : GCNF (D tm) :=
  initCl tm inA x Q H ++ boundaryCl tm T H ++
    (List.range T).flatMap (fun r => (wins tm).flatMap (transCl tm H r)) ++ finalCl tm T H hc

def asgOf (cs : ℕ → TM2.Cfg tm.Γ tm.Λ tm.σ) : D tm → Bool
  | .ctrl r lv => decide (((cs r).l, (cs r).var) = lv)
  | .cell r k i a => decide (((cs r).stk k)[i]? = a)

end Clauses

section Runs

variable (tm : FinTM2)

theorem initCfg_k0 (L : List (tm.Γ tm.k₀)) : (TMComp.initCfg tm L).stk tm.k₀ = L := by
  simp [TMComp.initCfg, initList]

theorem initCfg_ne {k : tm.K} (h : k ≠ tm.k₀) (L : List (tm.Γ tm.k₀)) :
    (TMComp.initCfg tm L).stk k = [] := by
  simp [TMComp.initCfg, initList, h]

theorem good_init (L : List (tm.Γ tm.k₀)) : Good tm (TMComp.initCfg tm L) := by
  intro k a ha
  by_cases h : k = tm.k₀
  · subst h; exact mem_vals_input tm a
  · rw [initCfg_ne tm h] at ha; simp at ha

theorem trans_mem {H r : ℕ} {θ : Win tm} {c : List (D tm × Bool)} (hc : c ∈ transCl tm H r θ) :
    ∃ tl, c = hyps tm r θ ++ tl ∧
      (tl = [(D.ctrl (r + 1) ((eff tm θ).l, (eff tm θ).var), true)] ∨
        (∃ k i, i < ((eff tm θ).stk k).length ∧
          tl = [(D.cell (r + 1) k i ((eff tm θ).stk k)[i]?, true)]) ∨
        (∃ k i a, ((eff tm θ).stk k).length ≤ i ∧ i < H - slack tm ∧ a ∈ vset tm k ∧
          tl = [(D.cell r k (i + dep tm - ((eff tm θ).stk k).length) a, false),
            (D.cell (r + 1) k i a, true)])) := by
  simp only [transCl, List.mem_append, List.mem_singleton, List.mem_flatMap, List.mem_map,
    List.mem_range, List.mem_filter, Finset.mem_toList, decide_eq_true_eq] at hc
  grind

theorem hyps_false {r : ℕ} {θ : Win tm} : ∀ l ∈ hyps tm r θ, l.2 = false := by
  intro l hl
  simp only [hyps, List.mem_cons, List.mem_flatMap, List.mem_map] at hl
  rcases hl with rfl | ⟨k, -, i, -, rfl⟩ <;> rfl

theorem win_of_hyps {θ : Win tm} {c : TM2.Cfg tm.Γ tm.Λ tm.σ} (hc : Good tm c)
    (hctrl : (c.l, c.var) = θ.1)
    (hcell : ∀ k (i : Fin (dep tm)), (c.stk k)[i.val]? = (θ.2 k i).val) :
    θ = winOf tm c hc := by
  obtain ⟨θ1, θ2⟩ := θ
  simp only [winOf, Prod.mk.injEq]
  simp_all

end Runs

section Verifier

variable {V : List Bool × List Bool → Bool}
  (M : TM2ComputableInPolyTime (encodingProd (encodingList Bool) (encodingList Bool)).encode
    encodingBoolBool.encode V) (q : Polynomial ℕ)

def inA : Bool ⊕ Bool → M.tm.Γ M.tm.k₀ := M.inputAlphabet.symm

def outA : Bool → M.tm.Γ M.tm.k₁ := M.outputAlphabet.symm

def encIn (x w : List Bool) : List (M.tm.Γ M.tm.k₀) :=
  (x.map Sum.inl ++ w.map Sum.inr).map (inA M)

def run (x w : List Bool) (r : ℕ) : TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ :=
  (next M.tm)^[r] (TMComp.initCfg M.tm (encIn M x w))

def QQ (x : List Bool) : ℕ := q.eval x.length

def TT (x : List Bool) : ℕ := M.time.eval (x.length + QQ q x)

def HH (x : List Bool) : ℕ :=
  x.length + QQ q x + TMComp.maxPush M.tm * TT M q x + slack M.tm + 1

def hcfg : TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ := TMComp.haltCfg M.tm [outA M true]

def theTab (x : List Bool) : GCNF (D M.tm) :=
  tab M.tm (inA M) x (QQ q x) (TT M q x) (HH M q x) (hcfg M)

theorem run_good (x w : List Bool) (r : ℕ) : Good M.tm (run M x w r) :=
  iter_next_good M.tm (good_init M.tm _) r

theorem run_len (x w : List Bool) (r : ℕ) (k : M.tm.K) :
    ((run M x w r).stk k).length ≤ x.length + w.length + TMComp.maxPush M.tm * r := by
  have h1 := iter_next_len M.tm (TMComp.initCfg M.tm (encIn M x w)) k r
  have h2 := TMComp.init_len M.tm (encIn M x w) k
  have h3 : (encIn M x w).length = x.length + w.length := by simp [encIn]
  simp only [run]; omega

theorem run_T (x w : List Bool) (hw : w.length ≤ QQ q x) :
    run M x w (TT M q x) = TMComp.haltCfg M.tm [outA M (V (x, w))] := by
  obtain ⟨⟨s, e⟩, hle⟩ := M.outputsFun (x, w)
  have hin : List.map M.inputAlphabet.invFun
      ((encodingProd (encodingList Bool) (encodingList Bool)).encode (x, w)) = encIn M x w := by rfl
  have hout : List.map M.outputAlphabet.invFun (encodingBoolBool.encode (V (x, w))) =
      [outA M (V (x, w))] := by rfl
  rw [hin, hout] at e
  have he : (flip bind (TM2.step M.tm.m))^[s] (some (TMComp.initCfg M.tm (encIn M x w))) =
      some (TMComp.haltCfg M.tm [outA M (V (x, w))]) := e
  have h2 : ((encodingProd (encodingList Bool) (encodingList Bool)).encode (x, w)).length =
      x.length + w.length := by simp [encodingProd, encodingList]
  rw [h2] at hle
  have hle' : s ≤ TT M q x :=
    le_trans hle (TMComp.eval_mono_nat _ (by simp only [QQ] at hw ⊢; omega))
  exact next_halt M.tm s _ _ he rfl _ hle'

end Verifier

section Complete

variable {V : List Bool × List Bool → Bool}
  (M : TM2ComputableInPolyTime (encodingProd (encodingList Bool) (encodingList Bool)).encode
    encodingBoolBool.encode V) (q : Polynomial ℕ)

theorem encIn_lt (x w : List Bool) {i : ℕ} (hi : i < x.length) :
    (encIn M x w)[i]? = some (inA M (.inl (x.getD i false))) := by
  simp only [encIn, List.map_append]
  grind

theorem encIn_mid (x w : List Bool) {i : ℕ} (h1 : x.length ≤ i) (h2 : i < x.length + w.length) :
    (encIn M x w)[i]? = some (inA M (.inr (w.getD (i - x.length) false))) := by
  simp only [encIn, List.map_append]
  grind

theorem encIn_ge (x w : List Bool) {i : ℕ} (h : x.length + w.length ≤ i) :
    (encIn M x w)[i]? = none := by
  apply List.getElem?_eq_none
  simp [encIn]; omega

theorem run_zero (x w : List Bool) : run M x w 0 = TMComp.initCfg M.tm (encIn M x w) := rfl

theorem asg_cell {cs : ℕ → TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ} {r : ℕ} {k : M.tm.K} {i : ℕ}
    {a : Option (M.tm.Γ k)} :
    asgOf M.tm cs (D.cell r k i a) = true ↔ ((cs r).stk k)[i]? = a := by
  simp [asgOf]

theorem asg_ctrl {cs : ℕ → TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ} {r : ℕ} {lv : Option M.tm.Λ × M.tm.σ} :
    asgOf M.tm cs (D.ctrl r lv) = true ↔ ((cs r).l, (cs r).var) = lv := by
  simp [asgOf]

theorem init_ok (x w : List Bool) (hw : w.length ≤ QQ q x) :
    ∀ c ∈ initCl M.tm (inA M) x (QQ q x) (HH M q x),
      ∃ l ∈ c, asgOf M.tm (run M x w) l.1 = l.2 := by
  intro c hc
  simp only [initCl, List.mem_append, List.mem_singleton, List.mem_flatMap, List.mem_range] at hc
  rcases hc with (rfl | ⟨i, hi, hc⟩) | ⟨k, -, hc⟩
  · exact ⟨_, List.mem_singleton_self _, asg_ctrl M |>.2 rfl⟩
  · have hk0 : (run M x w 0).stk M.tm.k₀ = encIn M x w := initCfg_k0 M.tm _
    by_cases h1 : i < x.length
    · rw [if_pos h1, List.mem_singleton] at hc
      subst hc
      exact ⟨_, List.mem_singleton_self _, asg_cell M |>.2 (by rw [hk0, encIn_lt M x w h1])⟩
    · rw [if_neg h1] at hc
      by_cases h2 : i < x.length + QQ q x
      · rw [if_pos h2] at hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · by_cases h3 : i < x.length + w.length
          · have hv := encIn_mid M x w (by omega) h3
            cases hb : w.getD (i - x.length) false
            · exact ⟨(D.cell 0 M.tm.k₀ i (some (inA M (.inr false))), true), by simp,
                asg_cell M |>.2 (by rw [hk0, hv, hb])⟩
            · exact ⟨(D.cell 0 M.tm.k₀ i (some (inA M (.inr true))), true), by simp,
                asg_cell M |>.2 (by rw [hk0, hv, hb])⟩
          · exact ⟨(D.cell 0 M.tm.k₀ i none, true), by simp,
              asg_cell M |>.2 (by rw [hk0, encIn_ge M x w (by omega)])⟩
        · by_cases h3 : i < x.length + w.length
          · refine ⟨(D.cell 0 M.tm.k₀ i none, false), List.mem_cons_self, ?_⟩
            show asgOf M.tm (run M x w) (D.cell 0 M.tm.k₀ i none) = false
            simp only [asgOf, hk0, encIn_mid M x w (by omega) h3]; simp
          · exact ⟨(D.cell 0 M.tm.k₀ (i + 1) none, true), by simp,
              asg_cell M |>.2 (by rw [hk0, encIn_ge M x w (by omega)])⟩
      · rw [if_neg h2, List.mem_singleton] at hc
        subst hc
        exact ⟨_, List.mem_singleton_self _,
          asg_cell M |>.2 (by rw [hk0, encIn_ge M x w (by simp only [QQ] at hw h2; omega)])⟩
  · by_cases hk : k = M.tm.k₀
    · rw [if_pos hk] at hc; simp at hc
    · rw [if_neg hk, List.mem_map] at hc
      obtain ⟨i, -, rfl⟩ := hc
      exact ⟨_, List.mem_singleton_self _,
        asg_cell M |>.2 (by rw [run_zero, initCfg_ne M.tm hk]; simp)⟩

theorem boundary_ok (x w : List Bool) (hw : w.length ≤ QQ q x) :
    ∀ c ∈ boundaryCl M.tm (TT M q x) (HH M q x), ∃ l ∈ c, asgOf M.tm (run M x w) l.1 = l.2 := by
  intro c hc
  simp only [boundaryCl, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq] at hc
  obtain ⟨r, hr, k, -, i, ⟨hiH, hi⟩, rfl⟩ := hc
  refine ⟨_, List.mem_singleton_self _, asg_cell M |>.2 (List.getElem?_eq_none ?_)⟩
  have h1 := run_len M x w r k
  have h2 : TMComp.maxPush M.tm * r ≤ TMComp.maxPush M.tm * TT M q x :=
    Nat.mul_le_mul (le_refl _) (by omega)
  simp only [HH] at hi
  omega

theorem trans_ok (x w : List Bool) (_hw : w.length ≤ QQ q x) :
    ∀ c ∈ (List.range (TT M q x)).flatMap
        (fun r => (wins M.tm).flatMap (transCl M.tm (HH M q x) r)),
      ∃ l ∈ c, asgOf M.tm (run M x w) l.1 = l.2 := by
  intro c hc
  simp only [List.mem_flatMap, List.mem_range] at hc
  obtain ⟨r, hr, θ, -, hc⟩ := hc
  obtain ⟨tl, rfl, htl⟩ := trans_mem M.tm hc
  by_cases hall : ∀ l ∈ hyps M.tm r θ, asgOf M.tm (run M x w) l.1 = true
  · have hg := run_good M x w r
    have hθ : θ = winOf M.tm (run M x w r) hg := by
      refine win_of_hyps M.tm hg ?_ ?_
      · exact (asg_ctrl M).1 (hall _ List.mem_cons_self)
      · intro k i
        exact (asg_cell M).1 (hall _ (List.mem_cons_of_mem _ (List.mem_flatMap.2
          ⟨k, mem_kList M.tm k, List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩⟩)))
    subst hθ
    have hn : run M x w (r + 1) = next M.tm (run M x w r) := by
      simp only [run]; rw [Function.iterate_succ_apply']
    rw [next_eq_eff M.tm _ hg] at hn
    rcases htl with rfl | ⟨k, i, hi, rfl⟩ | ⟨k, i, a, hle, -, -, rfl⟩
    · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _),
        (asg_ctrl M).2 (by rw [hn])⟩
    · refine ⟨_, List.mem_append_right _ (List.mem_singleton_self _), (asg_cell M).2 ?_⟩
      rw [hn]
      exact List.getElem?_append_left hi
    · by_cases ha : ((run M x w r).stk k)[i + dep M.tm -
          ((eff M.tm (winOf M.tm (run M x w r) hg)).stk k).length]? = a
      · refine ⟨(D.cell (r + 1) k i a, true), List.mem_append_right _ (by simp),
          (asg_cell M).2 ?_⟩
        rw [hn]
        grind
      · refine ⟨(D.cell r k (i + dep M.tm -
            ((eff M.tm (winOf M.tm (run M x w r) hg)).stk k).length) a, false),
          List.mem_append_right _ (by simp), ?_⟩
        show asgOf M.tm (run M x w) (D.cell r k _ a) = false
        simpa [asgOf] using ha
  · push Not at hall
    obtain ⟨l, hl, hlf⟩ := hall
    refine ⟨l, List.mem_append_left _ hl, ?_⟩
    rw [hyps_false M.tm l hl]
    simpa using hlf

theorem final_ok (x w : List Bool) (hw : w.length ≤ QQ q x) (hV : V (x, w) = true) :
    ∀ c ∈ finalCl M.tm (TT M q x) (HH M q x) (hcfg M),
      ∃ l ∈ c, asgOf M.tm (run M x w) l.1 = l.2 := by
  have hT : run M x w (TT M q x) = hcfg M := by rw [run_T M q x w hw, hV]; rfl
  intro c hc
  simp only [finalCl, List.mem_append, List.mem_map, List.mem_filter, Finset.mem_toList,
    Finset.mem_univ, true_and, decide_eq_true_eq, List.mem_flatMap, List.mem_range] at hc
  rcases hc with ⟨lv, hlv, rfl⟩ | ⟨k, -, i, -, a, ⟨-, ha⟩, rfl⟩
  · refine ⟨_, List.mem_singleton_self _, ?_⟩
    show asgOf M.tm (run M x w) (D.ctrl _ lv) = false
    simp only [asgOf, hT]; simpa using fun h => hlv h.symm
  · refine ⟨_, List.mem_singleton_self _, ?_⟩
    show asgOf M.tm (run M x w) (D.cell _ k i a) = false
    simp only [asgOf, hT]; simpa using fun h => ha h.symm

theorem tab_complete (x w : List Bool) (hw : w.length ≤ QQ q x) (hV : V (x, w) = true) :
    GHolds (asgOf M.tm (run M x w)) (theTab M q x) := by
  intro c hc
  simp only [theTab, tab, List.mem_append] at hc
  rcases hc with ((hI | hD) | hT) | hF
  · exact init_ok M q x w hw c hI
  · exact boundary_ok M q x w hw c hD
  · exact trans_ok M q x w hw c hT
  · exact final_ok M q x w hw hV c hF

end Complete

section Sound

variable {V : List Bool × List Bool → Bool}
  (M : TM2ComputableInPolyTime (encodingProd (encodingList Bool) (encodingList Bool)).encode
    encodingBoolBool.encode V) (q : Polynomial ℕ)

def Enc (α : D M.tm → Bool) (r H : ℕ) (c : TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ) : Prop :=
  α (D.ctrl r (c.l, c.var)) = true ∧ ∀ k, ∀ i < H, α (D.cell r k i ((c.stk k)[i]?)) = true

theorem unit_true {α : D M.tm → Bool} {φ : GCNF (D M.tm)} (hα : GHolds α φ) {d : D M.tm}
    (h : [(d, true)] ∈ φ) : α d = true := by
  obtain ⟨l, hl, hlh⟩ := hα _ h
  rw [List.mem_singleton] at hl; subst hl; exact hlh

theorem unit_false {α : D M.tm → Bool} {φ : GCNF (D M.tm)} (hα : GHolds α φ) {d : D M.tm}
    (h : [(d, false)] ∈ φ) : α d = false := by
  obtain ⟨l, hl, hlh⟩ := hα _ h
  rw [List.mem_singleton] at hl; subst hl; exact hlh

theorem mem_tab_init {x : List Bool} {c : List (D M.tm × Bool)}
    (h : c ∈ initCl M.tm (inA M) x (QQ q x) (HH M q x)) : c ∈ theTab M q x := by
  simp only [theTab, tab, List.mem_append]; exact Or.inl (Or.inl (Or.inl h))

theorem mem_tab_boundary {x : List Bool} {c : List (D M.tm × Bool)}
    (h : c ∈ boundaryCl M.tm (TT M q x) (HH M q x)) : c ∈ theTab M q x := by
  simp only [theTab, tab, List.mem_append]; exact Or.inl (Or.inl (Or.inr h))

theorem mem_tab_trans {x : List Bool} {c : List (D M.tm × Bool)} {r : ℕ} (hr : r < TT M q x)
    {θ : Win M.tm} (h : c ∈ transCl M.tm (HH M q x) r θ) : c ∈ theTab M q x := by
  simp only [theTab, tab, List.mem_append]
  refine Or.inl (Or.inr (List.mem_flatMap.2 ⟨r, List.mem_range.2 hr,
    List.mem_flatMap.2 ⟨θ, Finset.mem_toList.2 (Finset.mem_univ θ), h⟩⟩))

theorem mem_tab_final {x : List Bool} {c : List (D M.tm × Bool)}
    (h : c ∈ finalCl M.tm (TT M q x) (HH M q x) (hcfg M)) : c ∈ theTab M q x := by
  simp only [theTab, tab, List.mem_append]; exact Or.inr h

theorem slack_le (x : List Bool) : slack M.tm < HH M q x := by
  simp only [HH]; omega

theorem dep_le (x : List Bool) : dep M.tm < HH M q x := by
  have := slack_le M q x; simp only [slack] at this; omega

theorem enc_step (x w : List Bool) (hw : w.length ≤ QQ q x) (α : D M.tm → Bool)
    (hα : GHolds α (theTab M q x)) (r : ℕ) (hr : r < TT M q x)
    (he : Enc M α r (HH M q x) (run M x w r)) : Enc M α (r + 1) (HH M q x) (run M x w (r + 1)) := by
  have hg := run_good M x w r
  set θ := winOf M.tm (run M x w r) hg with hθ
  have hn : run M x w (r + 1) = next M.tm (run M x w r) := by
    simp only [run]; rw [Function.iterate_succ_apply']
  rw [next_eq_eff M.tm _ hg] at hn
  rw [← hθ] at hn
  have fire : ∀ tl, hyps M.tm r θ ++ tl ∈ transCl M.tm (HH M q x) r θ → ∃ l ∈ tl, α l.1 = l.2 := by
    intro tl htl
    obtain ⟨l, hl, hlh⟩ := hα _ (mem_tab_trans M q hr htl)
    rcases List.mem_append.1 hl with hl' | hl'
    · exfalso
      simp only [hyps, List.mem_cons, List.mem_flatMap, List.mem_map, List.mem_finRange,
        true_and] at hl'
      rcases hl' with rfl | ⟨k, -, i, rfl⟩
      · have h1 : α (D.ctrl r θ.1) = true := he.1
        simp_all
      · have h2 : α (D.cell r k i.val (θ.2 k i).val) = true :=
          he.2 k i (lt_trans i.isLt (dep_le M q x))
        simp_all
    · exact ⟨l, hl', hlh⟩
  refine ⟨?_, fun k i hi => ?_⟩
  · obtain ⟨l, hl, hlh⟩ := fire [(D.ctrl (r + 1) ((eff M.tm θ).l, (eff M.tm θ).var), true)]
      (by simp [transCl])
    simp_all
  · by_cases h1 : i < ((eff M.tm θ).stk k).length
    · obtain ⟨l, hl, hlh⟩ := fire [(D.cell (r + 1) k i ((eff M.tm θ).stk k)[i]?, true)] (by
        simp only [transCl, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
        exact Or.inl (Or.inr ⟨k, mem_kList M.tm k, i, h1, rfl⟩))
      rw [List.mem_singleton] at hl; subst hl
      rw [hn]
      grind
    · by_cases h2 : i < HH M q x - slack M.tm
      · set a := ((run M x w r).stk k)[i + dep M.tm - ((eff M.tm θ).stk k).length]?
        have ha : a ∈ vset M.tm k := cell_mem_vset M.tm hg k _
        obtain ⟨l, hl, hlh⟩ := fire [(D.cell r k (i + dep M.tm - ((eff M.tm θ).stk k).length) a,
            false), (D.cell (r + 1) k i a, true)] (by
          simp only [transCl, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
            List.mem_filter, decide_eq_true_eq, Finset.mem_toList]
          exact Or.inr ⟨k, mem_kList M.tm k, i, ⟨h2, by omega⟩, a, ha, rfl⟩)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · exfalso
          have := he.2 k (i + dep M.tm - ((eff M.tm θ).stk k).length) (by
            have := slack_le M q x; simp only [slack] at *; omega)
          rw [this] at hlh; exact Bool.noConfusion hlh
        · rw [hn]
          grind
      · have hd : α (D.cell (r + 1) k i none) = true := unit_true M hα (mem_tab_boundary M q (by
          simp only [boundaryCl, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
            decide_eq_true_eq]
          exact ⟨r + 1, by omega, k, mem_kList M.tm k, i, ⟨hi, by omega⟩, rfl⟩))
        have hnone : ((run M x w (r + 1)).stk k)[i]? = none := by
          apply List.getElem?_eq_none
          have h1 := run_len M x w (r + 1) k
          have h3 : TMComp.maxPush M.tm * (r + 1) ≤ TMComp.maxPush M.tm * TT M q x :=
            Nat.mul_le_mul (le_refl _) (by omega)
          simp only [HH, QQ] at h2 hw ⊢
          omega
        rw [hnone]; exact hd

end Sound

section Sound2

variable {V : List Bool × List Bool → Bool}
  (M : TM2ComputableInPolyTime (encodingProd (encodingList Bool) (encodingList Bool)).encode
    encodingBoolBool.encode V) (q : Polynomial ℕ)

def wlen (α : D M.tm → Bool) (x : List Bool) : ℕ :=
  if h : ∃ j, j < QQ q x ∧ α (D.cell 0 M.tm.k₀ (x.length + j) none) = true then Nat.find h
  else QQ q x

def wdec (α : D M.tm → Bool) (x : List Bool) : List Bool :=
  (List.range (wlen M q α x)).map fun j =>
    α (D.cell 0 M.tm.k₀ (x.length + j) (some (inA M (.inr true))))

theorem wlen_le (α : D M.tm → Bool) (x : List Bool) : wlen M q α x ≤ QQ q x := by
  unfold wlen
  split_ifs with h
  all_goals grind

theorem wlen_before (α : D M.tm → Bool) (x : List Bool) {j : ℕ} (hj : j < wlen M q α x) :
    α (D.cell 0 M.tm.k₀ (x.length + j) none) = false := by
  have hle := wlen_le M q α x
  unfold wlen at hj
  split_ifs at hj with h
  · have := Nat.find_min h hj
    grind
  simp_all

theorem wlen_at (α : D M.tm → Bool) (x : List Bool) (hlt : wlen M q α x < QQ q x) :
    α (D.cell 0 M.tm.k₀ (x.length + wlen M q α x) none) = true := by
  unfold wlen at hlt ⊢
  split_ifs at hlt ⊢ with h
  all_goals grind

theorem mem_init_k0 {x : List Bool} {i : ℕ} (hi : i < HH M q x) {c : List (D M.tm × Bool)}
    (h : c ∈ (if i < x.length then
        [[(D.cell 0 M.tm.k₀ i (some (inA M (.inl (x.getD i false)))), true)]]
      else if i < x.length + QQ q x then
        [[(D.cell 0 M.tm.k₀ i none, true), (D.cell 0 M.tm.k₀ i (some (inA M (.inr false))), true),
            (D.cell 0 M.tm.k₀ i (some (inA M (.inr true))), true)],
          [(D.cell 0 M.tm.k₀ i none, false), (D.cell 0 M.tm.k₀ (i + 1) none, true)]]
      else [[(D.cell 0 M.tm.k₀ i none, true)]])) :
    c ∈ theTab M q x :=
  mem_tab_init M q (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, h⟩)))

theorem enc_zero (x : List Bool) (α : D M.tm → Bool) (hα : GHolds α (theTab M q x)) :
    Enc M α 0 (HH M q x) (run M x (wdec M q α x) 0) := by
  set w := wdec M q α x with hwdef
  have hwl : w.length = wlen M q α x := by simp [hwdef, wdec]
  have hwle := wlen_le M q α x
  refine ⟨?_, fun k i hi => ?_⟩
  · have h0 : α (D.ctrl 0 (some M.tm.main, M.tm.initialState)) = true :=
      unit_true M hα (mem_tab_init M q (by simp [initCl]))
    exact h0
  · by_cases hk : k = M.tm.k₀
    · subst hk
      rw [run_zero, initCfg_k0]
      by_cases h1 : i < x.length
      · rw [encIn_lt M x w h1]
        exact unit_true M hα (mem_init_k0 M q hi (by rw [if_pos h1]; simp))
      · by_cases h2 : i < x.length + wlen M q α x
        · have hj : i - x.length < wlen M q α x := by omega
          rw [encIn_mid M x w (by omega) (by omega)]
          have hb : w.getD (i - x.length) false =
              α (D.cell 0 M.tm.k₀ (x.length + (i - x.length)) (some (inA M (.inr true)))) := by
            simp [hwdef, wdec, hj]
          rw [hb, show x.length + (i - x.length) = i by omega]
          have hn : α (D.cell 0 M.tm.k₀ i none) = false := by
            have := wlen_before M q α x hj
            rwa [show x.length + (i - x.length) = i by omega] at this
          obtain ⟨l, hl, hlh⟩ := hα _ (mem_init_k0 M q hi (c := [(D.cell 0 M.tm.k₀ i none, true),
            (D.cell 0 M.tm.k₀ i (some (inA M (.inr false))), true),
            (D.cell 0 M.tm.k₀ i (some (inA M (.inr true))), true)])
            (by rw [if_neg h1, if_pos (by simp only [QQ] at hwle ⊢; omega)]; simp))
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          cases hbit : α (D.cell 0 M.tm.k₀ i (some (inA M (.inr true))))
          all_goals grind
        · rw [encIn_ge M x w (by omega)]
          by_cases h3 : i < x.length + QQ q x
          · have hlt : wlen M q α x < QQ q x := by omega
            have prop : ∀ m, x.length + wlen M q α x + m < x.length + QQ q x →
                α (D.cell 0 M.tm.k₀ (x.length + wlen M q α x + m) none) = true := by
              intro m
              induction m with
              | zero => intro _; simpa using wlen_at M q α x hlt
              | succ m ih =>
                  intro hm
                  have hprev := ih (by omega)
                  set j := x.length + wlen M q α x + m
                  obtain ⟨l, hl, hlh⟩ := hα _ (mem_init_k0 M q (show j < HH M q x by
                      simp only [HH]; omega)
                    (c := [(D.cell 0 M.tm.k₀ j none, false), (D.cell 0 M.tm.k₀ (j + 1) none, true)])
                    (by rw [if_neg (by omega), if_pos (by omega)]; simp))
                  grind
            have := prop (i - (x.length + wlen M q α x)) (by omega)
            simp_all
          · exact unit_true M hα (mem_init_k0 M q hi (by rw [if_neg h1, if_neg h3]; simp))
    · rw [run_zero, initCfg_ne M.tm hk]
      exact unit_true M hα (mem_tab_init M q (List.mem_append_right _ (List.mem_flatMap.2
        ⟨k, mem_kList M.tm k, by simp_all⟩)))

theorem halt_len (y : List (M.tm.Γ M.tm.k₁)) (k : M.tm.K) :
    ((TMComp.haltCfg M.tm y).stk k).length ≤ y.length := by
  by_cases h : k = M.tm.k₁
  · subst h; simp [TMComp.haltCfg, haltList]
  · simp [TMComp.haltCfg, haltList, h]

theorem enc_final (x w : List Bool) (hw : w.length ≤ QQ q x) (α : D M.tm → Bool)
    (hα : GHolds α (theTab M q x))
    (he : Enc M α (TT M q x) (HH M q x) (run M x w (TT M q x))) :
    run M x w (TT M q x) = hcfg M := by
  have hg := run_good M x w (TT M q x)
  refine cfgExt M.tm ?_ ?_ (fun k => List.ext_getElem? fun i => ?_)
  · by_contra hne
    have hc : ((run M x w (TT M q x)).l, (run M x w (TT M q x)).var) ≠ ((hcfg M).l, (hcfg M).var) :=
      fun h => hne (congrArg Prod.fst h)
    have := unit_false M hα (mem_tab_final M q (by
      simp only [finalCl, List.mem_append, List.mem_map, List.mem_filter, Finset.mem_toList,
        Finset.mem_univ, true_and, decide_eq_true_eq]
      exact Or.inl ⟨_, hc, rfl⟩))
    rw [he.1] at this; exact absurd this (by simp)
  · by_contra hne
    have hc : ((run M x w (TT M q x)).l, (run M x w (TT M q x)).var) ≠ ((hcfg M).l, (hcfg M).var) :=
      fun h => hne (congrArg Prod.snd h)
    have := unit_false M hα (mem_tab_final M q (by
      simp only [finalCl, List.mem_append, List.mem_map, List.mem_filter, Finset.mem_toList,
        Finset.mem_univ, true_and, decide_eq_true_eq]
      exact Or.inl ⟨_, hc, rfl⟩))
    rw [he.1] at this; exact absurd this (by simp)
  · by_cases hi : i < HH M q x
    · by_contra hne
      have ha := cell_mem_vset M.tm hg k i
      have := unit_false M hα (mem_tab_final M q (by
        simp only [finalCl, List.mem_append, List.mem_map, List.mem_filter, Finset.mem_toList,
          decide_eq_true_eq, List.mem_flatMap, List.mem_range]
        exact Or.inr ⟨k, mem_kList M.tm k, i, hi, _, ⟨ha, hne⟩, rfl⟩))
      rw [he.2 k i hi] at this; exact absurd this (by simp)
    · have h1 := run_len M x w (TT M q x) k
      have h2 : ((hcfg M).stk k).length ≤ 1 := halt_len M [outA M true] k
      simp only [HH, QQ] at hi hw
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem tab_sound (x : List Bool) (α : D M.tm → Bool) (hα : GHolds α (theTab M q x)) :
    ∃ w : List Bool, w.length ≤ QQ q x ∧ V (x, w) = true := by
  set w := wdec M q α x with hwdef
  have hw : w.length ≤ QQ q x := by simpa [hwdef, wdec] using wlen_le M q α x
  have hall : ∀ r, r ≤ TT M q x → Enc M α r (HH M q x) (run M x w r) := by
    intro r
    induction r with
    | zero => intro _; exact enc_zero M q x α hα
    | succ r ih => intro hr; exact enc_step M q x w hw α hα r (by omega) (ih (by omega))
  have hT := enc_final M q x w hw α hα (hall _ le_rfl)
  rw [run_T M q x w hw] at hT
  refine ⟨w, hw, ?_⟩
  have h1 := congrArg (fun c => c.stk M.tm.k₁) hT
  simp only [hcfg, TMComp.haltCfg, haltList, dite_true] at h1
  have h2 : outA M (V (x, w)) = outA M true := by simpa using h1
  exact M.outputAlphabet.symm.injective h2

theorem tab_iff (x : List Bool) :
    (∃ α, GHolds α (theTab M q x)) ↔ ∃ w : List Bool, w.length ≤ QQ q x ∧ V (x, w) = true :=
  ⟨fun ⟨α, hα⟩ => tab_sound M q x α hα, fun ⟨w, hw, hV⟩ => ⟨_, tab_complete M q x w hw hV⟩⟩

end Sound2

end B0001.CL
