module

public import B0001.CookLevin.Out

@[expose] public section

noncomputable section

namespace B0001.CL

open Turing Computability B0001.Statements.PNP B0001.Statements.Logic Classical B0001.TM2Block
open B0001.TM2Block.Cmd

attribute [local instance] Turing.FinTM2.kFin Turing.FinTM2.ΛFin Turing.FinTM2.σFin
  Turing.FinTM2.Γk₀Fin

section TransPh

theorem tr_cseq_append (L1 L2 : List (Cmd GR)) (s : St GR) :
    eval (cseq (L1 ++ L2)) s = eval (cseq L2) (eval (cseq L1) s) := by
  rw [eval_cseq, eval_cseq, eval_cseq, List.foldl_append]

theorem tr_cost_append (L1 L2 : List (Cmd GR)) : ∀ s : St GR,
    cost (cseq (L1 ++ L2)) s + 1 = cost (cseq L1) s + cost (cseq L2) (eval (cseq L1) s) := by
  induction L1 with
  | nil => intro s; simp only [List.nil_append, cseq, cost, eval_emit_nil]; omega
  | cons c L ih =>
      intro s
      have := ih (eval c s)
      simp only [List.cons_append, cseq, cost, eval]
      omega

theorem tr_fold {α : Type} (P : St GR → Prop) (g : α → Cmd GR) (F : α → List Bool) :
    ∀ (l : List α), (∀ a ∈ l, ∀ s, P s → P (eval (g a) s) ∧
        (eval (g a) s).outr = (F a).reverse ++ s.outr) →
      ∀ s, P s → P (eval (cseq (l.map g)) s) ∧
        (eval (cseq (l.map g)) s).outr = (l.flatMap F).reverse ++ s.outr
  | [], _, s, hs => by simp [cseq, eval_emit_nil, hs]
  | a :: l, h, s, hs => by
      obtain ⟨h1, h2⟩ := h a List.mem_cons_self s hs
      obtain ⟨h3, h4⟩ := tr_fold P g F l (fun b hb => h b (List.mem_cons_of_mem _ hb)) _ h1
      aesop

theorem tr_foldB {α : Type} (P : St GR → Prop) (G : α → List (Cmd GR)) (F : α → List Bool) :
    ∀ (l : List α), (∀ a ∈ l, ∀ s, P s → P (eval (cseq (G a)) s) ∧
        (eval (cseq (G a)) s).outr = (F a).reverse ++ s.outr) →
      ∀ s, P s → P (eval (cseq (l.flatMap G)) s) ∧
        (eval (cseq (l.flatMap G)) s).outr = (l.flatMap F).reverse ++ s.outr
  | [], _, s, hs => by simp [cseq, eval_emit_nil, hs]
  | a :: l, h, s, hs => by
      obtain ⟨h1, h2⟩ := h a List.mem_cons_self s hs
      obtain ⟨h3, h4⟩ := tr_foldB P G F l (fun b hb => h b (List.mem_cons_of_mem _ hb)) _ h1
      rw [List.flatMap_cons, tr_cseq_append]
      simp_all

theorem tr_foldP (P : St GR → Prop) :
    ∀ (cs : List (Cmd GR)), (∀ c ∈ cs, ∀ s, P s → P (eval c s)) →
      ∀ s, P s → P (eval (cseq cs) s)
  | [], _, s, hs => by simpa [cseq, eval_emit_nil] using hs
  | c :: cs, h, s, hs => by
      simp only [cseq, eval]
      exact tr_foldP P cs (fun c' hc' => h c' (List.mem_cons_of_mem _ hc')) _
        (h c List.mem_cons_self s hs)

theorem tr_cost_fold (P : St GR → Prop) (K : ℕ) :
    ∀ (cs : List (Cmd GR)), (∀ c ∈ cs, ∀ s, P s → P (eval c s) ∧ cost c s ≤ K) →
      ∀ s, P s → cost (cseq cs) s ≤ cs.length * K + 1
  | [], _, s, _ => by simp [cseq, cost]
  | c :: cs, h, s, hs => by
      obtain ⟨h1, h2⟩ := h c List.mem_cons_self s hs
      have h3 := tr_cost_fold P K cs (fun c' hc' => h c' (List.mem_cons_of_mem _ hc')) _ h1
      simp only [cseq, cost, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

theorem tr_iter_lt (b : Cmd GR) (Inv : ℕ → St GR → Prop) (n : ℕ)
    (hb : ∀ t s, t < n → Inv t s → Inv (t + 1) (eval b s)) (s : St GR) (h0 : Inv 0 s) :
    ∀ j, j ≤ n → Inv j ((eval b)^[j] s)
  | 0, _ => h0
  | j + 1, hj => by
      rw [Function.iterate_succ_apply']
      exact hb j _ (by omega) (tr_iter_lt b Inv n hb s h0 j (by omega))

theorem tr_sum_le (n K : ℕ) (f : ℕ → ℕ) (h : ∀ j, j < n → f j ≤ K) :
    (∑ j ∈ Finset.range n, f j) ≤ n * K := by
  have := Finset.sum_le_card_nsmul (Finset.range n) f K (fun j hj => h j (Finset.mem_range.1 hj))
  simpa using this

theorem tr_clause_cost (ls : List (List GR × ℕ × Bool)) (s : St GR) (U : ℕ)
    (hl : ∀ l ∈ ls, l.1.length ≤ 3) (hU : ∀ x, s.regs x ≤ U) :
    cost (clause ls) s ≤ ls.length * (12 * U + 8) + 2 := by
  rw [cost_clause]
  have key : ∀ l ∈ ls, (l.1.map fun r => 4 * s.regs r + 2).sum + 2 ≤ 12 * U + 8 := by
    intro l hl'
    have h1 := List.sum_le_card_nsmul (l.1.map fun r => 4 * s.regs r + 2) (4 * U + 2) (by
      simp_all)
    simp only [List.length_map, smul_eq_mul] at h1
    have h4 : l.1.length * (4 * U + 2) ≤ 3 * (4 * U + 2) := Nat.mul_le_mul_right _ (hl l hl')
    omega
  have h3 := List.sum_le_card_nsmul (ls.map fun l => (l.1.map fun r => 4 * s.regs r + 2).sum + 2)
    (12 * U + 8) (by
      grind)
  simp only [List.length_map, smul_eq_mul] at h3
  omega

theorem tr_filter_range (a : ℕ) : ∀ m : ℕ, (List.range m).filter (a ≤ ·) = List.range' a (m - a)
  | 0 => by simp
  | m + 1 => by
      rw [List.range_succ, List.filter_append, tr_filter_range a m]
      by_cases h : a ≤ m
      · rw [show m + 1 - a = (m - a) + 1 by omega, List.range'_concat]
        simp [h, Nat.add_sub_cancel' h]
      grind

def tr_ev (rg : GR → ℕ) (ls : List (List GR × ℕ × Bool)) : List (ℕ × Bool) :=
  ls.map fun l => ((l.1.map rg).sum + l.2.1, l.2.2)

theorem tr_ev_append (rg : GR → ℕ) (l1 l2 : List (List GR × ℕ × Bool)) :
    tr_ev rg (l1 ++ l2) = tr_ev rg l1 ++ tr_ev rg l2 := by
  simp [tr_ev]

theorem tr_eval_clause (ls : List (List GR × ℕ × Bool)) (s : St GR) :
    eval (clause ls) s = ⟨s.regs, s.inp, (clauseBits (tr_ev s.regs ls)).reverse ++ s.outr⟩ := by
  rw [eval_clause]; rfl

variable {V : List Bool × List Bool → Bool}
  (M : TM2ComputableInPolyTime (encodingProd (encodingList Bool) (encodingList Bool)).encode
    encodingBoolBool.encode V) (q : Polynomial ℕ)

theorem tr_hypL_reg (θ : Win M.tm) : ∀ l ∈ hypL M θ, l.1 = [.base] := by
  intro l hl
  simp only [hypL, List.mem_cons, List.mem_flatMap, List.mem_map] at hl
  rcases hl with rfl | ⟨k, -, i, -, rfl⟩ <;> rfl

theorem tr_len_flatMap {α β : Type} (l : List α) (f : α → List β) (c : ℕ)
    (h : ∀ a, (f a).length = c) : (l.flatMap f).length = l.length * c := by simp_all

theorem tr_hypL_len (θ : Win M.tm) : (hypL M θ).length = 1 + (kList M.tm).length * dep M.tm := by
  simp only [hypL, List.length_cons]
  rw [tr_len_flatMap _ _ (dep M.tm) (fun k => by simp)]
  ring

theorem tr_hyps (θ : Win M.tm) (rg : GR → ℕ) (H r : ℕ) (hb : rg .base = r * Wd M.tm H) :
    tr_ev rg (hypL M θ) = (hyps M.tm r θ).map (fun l => (ν M.tm H l.1, l.2)) := by
  simp [tr_ev, hypL, hyps, List.map_flatMap, Function.comp_def, ν, hb, Nat.add_assoc]

theorem tr_hw_ev (θ : Win M.tm) (rg : GR → ℕ) (H r c : ℕ) (hb : rg .base = r * Wd M.tm H)
    (hw : rg .w = Wd M.tm H) :
    tr_ev rg (hypL M θ ++ [([.base, .w], c, true)]) =
      (hyps M.tm r θ).map (fun l => (ν M.tm H l.1, l.2)) ++ [((r + 1) * Wd M.tm H + c, true)] := by
  rw [tr_ev_append, tr_hyps M θ rg H r hb]
  simp [tr_ev, hb, hw]
  ring

def tr_sl (θ : Win M.tm) (k : M.tm.K) (a : Option (M.tm.Γ k)) : List (List GR × ℕ × Bool) :=
  hypL M θ ++ [([.base, .sg], cOff M.tm k a, false), ([.base, .w, .cg], cOff M.tm k a, true)]

def tr_sb (θ : Win M.tm) (k : M.tm.K) : Cmd GR :=
  cseq [cseq ((vlist M.tm k).map fun a => clause (tr_sl M θ k a)), .addC .cg (cK M.tm),
    .addC .sg (cK M.tm)]

def tr_su (θ : Win M.tm) (k : M.tm.K) : List (Cmd GR) :=
  [.clr .cg, .addC .cg (((eff M.tm θ).stk k).length * cK M.tm), .clr .sg,
    .addC .sg (dep M.tm * cK M.tm), copyR .c2 .h,
    .subC .c2 (slack M.tm + ((eff M.tm θ).stk k).length)]

theorem tr_shiftK_eq (θ : Win M.tm) (k : M.tm.K) :
    shiftK M θ k = cseq (tr_su M θ k ++ [.rep .c2 (tr_sb M θ k)]) := rfl

def tr_rj (rg : GR → ℕ) (L n j : ℕ) : GR → ℕ :=
  Function.update (Function.update (Function.update rg .c2 n) .cg ((L + j) * cK M.tm)) .sg
    ((dep M.tm + j) * cK M.tm)

theorem tr_su_eval (θ : Win M.tm) (k : M.tm.K) (s : St GR) :
    eval (cseq (tr_su M θ k)) s = ⟨tr_rj M s.regs ((eff M.tm θ).stk k).length
      (s.regs .h - (slack M.tm + ((eff M.tm θ).stk k).length)) 0, s.inp, s.outr⟩ := by
  simp only [tr_su, cseq, eval, copyR]
  refine St.ext' ?_ rfl rfl
  funext x
  rcases x <;> simp [tr_rj]

theorem tr_sb_nt (θ : Win M.tm) (k : M.tm.K) (x : GR) (h1 : x ≠ .base) (h2 : x ≠ .sg)
    (h3 : x ≠ .w) (h4 : x ≠ .cg) : ¬ touches x (tr_sb M θ k) := by
  refine not_touch_cseq ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro c (rfl | rfl | rfl)
  · refine not_touch_cseq ?_
    simp only [List.mem_map]
    rintro c ⟨a, -, rfl⟩
    refine not_touch_clause ?_
    intro l hl hx
    rcases List.mem_append.1 hl with hl | hl
    · rw [tr_hypL_reg M θ l hl] at hx; simp at hx; exact h1 hx
    grind
  · simp only [touches]; exact Ne.symm h4
  · simp only [touches]; exact Ne.symm h2

theorem tr_sb_eval (θ : Win M.tm) (k : M.tm.K) (v : St GR) :
    eval (tr_sb M θ k) v = ⟨Function.update (Function.update v.regs .cg (v.regs .cg + cK M.tm)) .sg
      (v.regs .sg + cK M.tm), v.inp,
      ((vlist M.tm k).flatMap fun a => clauseBits (tr_ev v.regs (tr_sl M θ k a))).reverse ++
        v.outr⟩ := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := tr_fold (fun u => u.regs = v.regs ∧ u.inp = v.inp)
    (fun a => clause (tr_sl M θ k a)) (fun a => clauseBits (tr_ev v.regs (tr_sl M θ k a)))
    (vlist M.tm k) (fun a _ u hu => by
      rw [tr_eval_clause]
      exact ⟨hu, by rw [hu.1]⟩) v ⟨rfl, rfl⟩
  have e : eval (tr_sb M θ k) v = eval (.addC .sg (cK M.tm)) (eval (.addC .cg (cK M.tm))
      (eval (cseq ((vlist M.tm k).map fun a => clause (tr_sl M θ k a))) v)) := rfl
  rw [e]
  generalize eval (cseq ((vlist M.tm k).map fun a => clause (tr_sl M θ k a))) v = u at h1 h2 h3
  obtain ⟨rg, i, o⟩ := u
  aesop

theorem tr_sb_iter (θ : Win M.tm) (k : M.tm.K) (rg : GR → ℕ) (n : ℕ) (i o : List Bool) (j : ℕ) :
    ((eval (tr_sb M θ k))^[j] ⟨tr_rj M rg ((eff M.tm θ).stk k).length n 0, i, o⟩).regs =
        tr_rj M rg ((eff M.tm θ).stk k).length n j ∧
      ((eval (tr_sb M θ k))^[j] ⟨tr_rj M rg ((eff M.tm θ).stk k).length n 0, i, o⟩).inp = i ∧
      ((eval (tr_sb M θ k))^[j] ⟨tr_rj M rg ((eff M.tm θ).stk k).length n 0, i, o⟩).outr =
        ((List.range j).flatMap fun t => (vlist M.tm k).flatMap fun a =>
          clauseBits (tr_ev (tr_rj M rg ((eff M.tm θ).stk k).length n t)
            (tr_sl M θ k a))).reverse ++ o := by
  have h := iter_idx (tr_sb M θ k)
    (fun t v => v.regs = tr_rj M rg ((eff M.tm θ).stk k).length n t ∧ v.inp = i)
    (fun t => (vlist M.tm k).flatMap fun a =>
      clauseBits (tr_ev (tr_rj M rg ((eff M.tm θ).stk k).length n t) (tr_sl M θ k a)))
    (by
      intro t v hv
      obtain ⟨hv1, hv2⟩ := hv
      rw [tr_sb_eval]
      refine ⟨⟨?_, hv2⟩, by rw [hv1]⟩
      rw [hv1]
      funext x
      rcases x <;> simp [tr_rj] <;> ring)
    j 0 ⟨tr_rj M rg ((eff M.tm θ).stk k).length n 0, i, o⟩ ⟨rfl, rfl⟩
  simp_all

theorem tr_shiftK_eval (θ : Win M.tm) (k : M.tm.K) (s : St GR) :
    eval (shiftK M θ k) s =
      ⟨Function.update (tr_rj M s.regs ((eff M.tm θ).stk k).length
          (s.regs .h - (slack M.tm + ((eff M.tm θ).stk k).length))
          (s.regs .h - (slack M.tm + ((eff M.tm θ).stk k).length))) .c2 0, s.inp,
        ((List.range (s.regs .h - (slack M.tm + ((eff M.tm θ).stk k).length))).flatMap fun j =>
          (vlist M.tm k).flatMap fun a => clauseBits (tr_ev (tr_rj M s.regs
            ((eff M.tm θ).stk k).length (s.regs .h - (slack M.tm + ((eff M.tm θ).stk k).length)) j)
              (tr_sl M θ k a))).reverse ++ s.outr⟩ := by
  rw [tr_shiftK_eq, tr_cseq_append, tr_su_eval]
  have e : ∀ u : St GR, eval (cseq [Cmd.rep GR.c2 (tr_sb M θ k)]) u =
      eval (Cmd.rep GR.c2 (tr_sb M θ k)) u :=
    fun u => eval_emit_nil (eval (Cmd.rep GR.c2 (tr_sb M θ k)) u)
  rw [e, eval_rep .c2 (tr_sb M θ k)
    (tr_sb_nt M θ k .c2 (by decide) (by decide) (by decide) (by decide))]
  have hc2 : tr_rj M s.regs ((eff M.tm θ).stk k).length
      (s.regs .h - (slack M.tm + ((eff M.tm θ).stk k).length)) 0 .c2 =
      s.regs .h - (slack M.tm + ((eff M.tm θ).stk k).length) := by simp [tr_rj]
  simp only [hc2]
  obtain ⟨h1, h2, h3⟩ := tr_sb_iter M θ k s.regs
    (s.regs .h - (slack M.tm + ((eff M.tm θ).stk k).length)) s.inp s.outr
    (s.regs .h - (slack M.tm + ((eff M.tm θ).stk k).length))
  rw [h1, h2, h3]

theorem tr_shiftK_frame (θ : Win M.tm) (k : M.tm.K) (s : St GR) :
    (eval (shiftK M θ k) s).inp = s.inp ∧
    ∀ x, x ≠ .cg → x ≠ .sg → x ≠ .c2 → (eval (shiftK M θ k) s).regs x = s.regs x := by
  rw [tr_shiftK_eval]
  refine ⟨rfl, fun x h1 h2 h3 => ?_⟩
  simp [tr_rj, h1, h2, h3]

theorem tr_sl_ev (θ : Win M.tm) (k : M.tm.K) (a : Option (M.tm.Γ k)) (rg : GR → ℕ) (H r L j : ℕ)
    (hb : rg .base = r * Wd M.tm H) (hw : rg .w = Wd M.tm H) (hc : rg .cg = (L + j) * cK M.tm)
    (hs : rg .sg = (dep M.tm + j) * cK M.tm) :
    tr_ev rg (tr_sl M θ k a) = (hyps M.tm r θ ++ [(D.cell r k (L + j + dep M.tm - L) a, false),
      (D.cell (r + 1) k (L + j) a, true)]).map (fun l => (ν M.tm H l.1, l.2)) := by
  have e : L + j + dep M.tm - L = dep M.tm + j := by omega
  rw [tr_sl, tr_ev_append, tr_hyps M θ rg H r hb, List.map_append, e]
  simp only [tr_ev, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ν, hb, hw, hc, hs,
    List.append_cancel_left_eq, List.cons.injEq, Prod.mk.injEq, and_true]
  constructor <;> ring

theorem tr_shiftK_out (θ : Win M.tm) (k : M.tm.K) (H r : ℕ) (s : St GR)
    (hb : s.regs .base = r * Wd M.tm H) (hw : s.regs .w = Wd M.tm H) (hh : s.regs .h = H) :
    (eval (shiftK M θ k) s).outr = (encG M.tm H (((List.range (H - slack M.tm)).filter
        (((eff M.tm θ).stk k).length ≤ ·)).flatMap fun i => (vset M.tm k).toList.map fun a =>
          hyps M.tm r θ ++ [(D.cell r k (i + dep M.tm - ((eff M.tm θ).stk k).length) a, false),
            (D.cell (r + 1) k i a, true)])).reverse ++ s.outr := by
  rw [tr_shiftK_eval]
  dsimp only
  rw [tr_filter_range, List.range'_eq_map_range, List.flatMap_map, encG_flatMap, Nat.sub_sub, hh]
  congr 2
  congr 1
  funext j
  simp only [encG, List.flatMap_map, vlist]
  congr 1
  funext a
  congr 1
  refine tr_sl_ev M θ k a _ H r _ j ?_ ?_ ?_ ?_
  all_goals aesop

def tr_ctl (θ : Win M.tm) : Cmd GR :=
  clause (hypL M θ ++ [([.base, .w], idxC M.tm ((eff M.tm θ).l, (eff M.tm θ).var), true)])

def tr_cells (θ : Win M.tm) : List (Cmd GR) :=
  (kList M.tm).flatMap fun k => (List.range ((eff M.tm θ).stk k).length).map fun i =>
    clause (hypL M θ ++ [([.base, .w], i * cK M.tm + cOff M.tm k ((eff M.tm θ).stk k)[i]?, true)])

theorem tr_θ_eq (θ : Win M.tm) (s : St GR) :
    eval (transθ M θ) s = eval (cseq ((kList M.tm).map (shiftK M θ)))
      (eval (cseq (tr_cells M θ)) (eval (tr_ctl M θ) s)) := rfl

theorem tr_ctl_out (θ : Win M.tm) (H r : ℕ) (s : St GR) (hb : s.regs .base = r * Wd M.tm H)
    (hw : s.regs .w = Wd M.tm H) :
    (eval (tr_ctl M θ) s).regs = s.regs ∧ (eval (tr_ctl M θ) s).inp = s.inp ∧
    (eval (tr_ctl M θ) s).outr = (clauseBits ((hyps M.tm r θ ++
      [(D.ctrl (r + 1) ((eff M.tm θ).l, (eff M.tm θ).var), true)]).map
        fun l => (ν M.tm H l.1, l.2))).reverse ++ s.outr := by
  unfold tr_ctl
  rw [tr_eval_clause]
  refine ⟨rfl, rfl, ?_⟩
  dsimp only
  rw [tr_hw_ev M θ s.regs H r _ hb hw]
  simp [ν]

theorem tr_cells_out (θ : Win M.tm) (H r : ℕ) (u : St GR) (hb : u.regs .base = r * Wd M.tm H)
    (hw : u.regs .w = Wd M.tm H) :
    (eval (cseq (tr_cells M θ)) u).regs = u.regs ∧ (eval (cseq (tr_cells M θ)) u).inp = u.inp ∧
    (eval (cseq (tr_cells M θ)) u).outr = (encG M.tm H ((kList M.tm).flatMap fun k =>
      (List.range ((eff M.tm θ).stk k).length).map fun i =>
        hyps M.tm r θ ++ [(D.cell (r + 1) k i ((eff M.tm θ).stk k)[i]?, true)])).reverse ++
          u.outr := by
  obtain ⟨⟨c1, c2⟩, c3⟩ := tr_foldB (fun v => v.regs = u.regs ∧ v.inp = u.inp)
    (fun k => (List.range ((eff M.tm θ).stk k).length).map fun i =>
      clause (hypL M θ ++
        [([.base, .w], i * cK M.tm + cOff M.tm k ((eff M.tm θ).stk k)[i]?, true)]))
    (fun k => encG M.tm H ((List.range ((eff M.tm θ).stk k).length).map fun i =>
      hyps M.tm r θ ++ [(D.cell (r + 1) k i ((eff M.tm θ).stk k)[i]?, true)]))
    (kList M.tm) (fun k _ v hv => by
      obtain ⟨h1, h2⟩ := tr_fold (fun v => v.regs = u.regs ∧ v.inp = u.inp)
        (fun i => clause (hypL M θ ++
          [([.base, .w], i * cK M.tm + cOff M.tm k ((eff M.tm θ).stk k)[i]?, true)]))
        (fun i => clauseBits ((hyps M.tm r θ ++
          [(D.cell (r + 1) k i ((eff M.tm θ).stk k)[i]?, true)]).map fun l => (ν M.tm H l.1, l.2)))
        (List.range ((eff M.tm θ).stk k).length)
        (fun i _ v' hv' => by
          rw [tr_eval_clause]
          refine ⟨hv', ?_⟩
          dsimp only
          rw [hv'.1, tr_hw_ev M θ u.regs H r _ hb hw]
          simp [ν, Nat.add_assoc])
        v hv
      refine ⟨h1, ?_⟩
      rw [h2]
      simp only [encG, List.flatMap_map])
    u ⟨rfl, rfl⟩
  refine ⟨c1, c2, c3.trans ?_⟩
  rw [encG_flatMap]

theorem tr_shifts_out (θ : Win M.tm) (H r : ℕ) (u : St GR) (hb : u.regs .base = r * Wd M.tm H)
    (hw : u.regs .w = Wd M.tm H) (hh : u.regs .h = H) :
    (eval (cseq ((kList M.tm).map (shiftK M θ))) u).outr = (encG M.tm H ((kList M.tm).flatMap
      fun k => ((List.range (H - slack M.tm)).filter (((eff M.tm θ).stk k).length ≤ ·)).flatMap
        fun i => (vset M.tm k).toList.map fun a =>
          hyps M.tm r θ ++ [(D.cell r k (i + dep M.tm - ((eff M.tm θ).stk k).length) a, false),
            (D.cell (r + 1) k i a, true)])).reverse ++ u.outr := by
  obtain ⟨-, h2⟩ := tr_fold (fun v => ∀ x, x ≠ .cg → x ≠ .sg → x ≠ .c2 → v.regs x = u.regs x)
    (shiftK M θ) (fun k => encG M.tm H (((List.range (H - slack M.tm)).filter
        (((eff M.tm θ).stk k).length ≤ ·)).flatMap fun i => (vset M.tm k).toList.map fun a =>
          hyps M.tm r θ ++ [(D.cell r k (i + dep M.tm - ((eff M.tm θ).stk k).length) a, false),
            (D.cell (r + 1) k i a, true)]))
    (kList M.tm) (fun k _ v hv => by
      refine ⟨fun x h1 h2 h3 => ?_, tr_shiftK_out M θ k H r v ?_ ?_ ?_⟩
      · rw [(tr_shiftK_frame M θ k v).2 x h1 h2 h3, hv x h1 h2 h3]
      all_goals simp_all)
    u (fun x _ _ _ => rfl)
  rw [h2, encG_flatMap]

theorem tr_θ_out (θ : Win M.tm) (H r : ℕ) (s : St GR) (hb : s.regs .base = r * Wd M.tm H)
    (hw : s.regs .w = Wd M.tm H) (hh : s.regs .h = H) :
    (eval (transθ M θ) s).outr = (encG M.tm H (transCl M.tm H r θ)).reverse ++ s.outr := by
  rw [tr_θ_eq]
  obtain ⟨a1, a2, a3⟩ := tr_ctl_out M θ H r s hb hw
  obtain ⟨b1, b2, b3⟩ := tr_cells_out M θ H r (eval (tr_ctl M θ) s) (by rw [a1]; exact hb)
    (by rw [a1]; exact hw)
  rw [tr_shifts_out M θ H r _ (by rw [b1, a1]; exact hb) (by rw [b1, a1]; exact hw)
    (by rw [b1, a1]; exact hh), b3, a3]
  simp only [transCl, encG_append, encG_cons, encG_nil, List.reverse_append, List.append_assoc,
    List.append_nil]

theorem tr_θ_frame (θ : Win M.tm) (s : St GR) :
    (eval (transθ M θ) s).inp = s.inp ∧
    ∀ x, x ≠ .cg → x ≠ .sg → x ≠ .c2 → (eval (transθ M θ) s).regs x = s.regs x := by
  have h := tr_foldP
    (fun v => v.inp = s.inp ∧ ∀ x, x ≠ .cg → x ≠ .sg → x ≠ .c2 → v.regs x = s.regs x)
    [tr_ctl M θ, cseq (tr_cells M θ), cseq ((kList M.tm).map (shiftK M θ))] ?_ s
    ⟨rfl, fun _ _ _ _ => rfl⟩
  · exact h
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro c (rfl | rfl | rfl) v ⟨hv1, hv2⟩
    · unfold tr_ctl; rw [tr_eval_clause]; exact ⟨hv1, hv2⟩
    · refine tr_foldP
        (fun v => v.inp = s.inp ∧ ∀ x, x ≠ .cg → x ≠ .sg → x ≠ .c2 → v.regs x = s.regs x)
        _ ?_ v ⟨hv1, hv2⟩
      intro c hc v' hv'
      simp only [tr_cells, List.mem_flatMap, List.mem_map] at hc
      obtain ⟨k, -, i, -, rfl⟩ := hc
      rw [tr_eval_clause]; exact hv'
    · refine tr_foldP
        (fun v => v.inp = s.inp ∧ ∀ x, x ≠ .cg → x ≠ .sg → x ≠ .c2 → v.regs x = s.regs x)
        _ ?_ v ⟨hv1, hv2⟩
      intro c hc v' hv'
      obtain ⟨hv'1, hv'2⟩ := hv'
      simp only [List.mem_map] at hc
      obtain ⟨k, -, rfl⟩ := hc
      obtain ⟨f1, f2⟩ := tr_shiftK_frame M θ k v'
      exact ⟨f1.trans hv'1, fun x h1 h2 h3 => (f2 x h1 h2 h3).trans (hv'2 x h1 h2 h3)⟩

def tr_rb : Cmd GR := cseq [cseq ((wins M.tm).map (transθ M)), .add .base .w]

theorem tr_θ_nt (θ : Win M.tm) (x : GR) (h1 : x ≠ .base) (h2 : x ≠ .w) (h3 : x ≠ .cg)
    (h4 : x ≠ .sg) (h5 : x ≠ .c2) (h6 : x ≠ .h) : ¬ touches x (transθ M θ) := by
  have hcl : ∀ (ex : List (List GR × ℕ × Bool)), (∀ l ∈ ex, x ∉ l.1) →
      ¬ touches x (clause (hypL M θ ++ ex)) := by
    intro ex hex
    refine not_touch_clause ?_
    intro l hl
    rcases List.mem_append.1 hl with hl | hl
    · rw [tr_hypL_reg M θ l hl]; simpa using h1
    · exact hex l hl
  refine not_touch_cseq ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro c (rfl | rfl | rfl)
  · exact hcl _ (by simp [h1, h2])
  · refine not_touch_cseq ?_
    grind
  · refine not_touch_cseq ?_
    simp only [List.mem_map]
    rintro c ⟨k, -, rfl⟩
    rw [tr_shiftK_eq]
    refine not_touch_cseq ?_
    simp only [tr_su, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
    rintro c (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · simp only [touches]; exact Ne.symm h3
    · simp only [touches]; exact Ne.symm h3
    · simp only [touches]; exact Ne.symm h4
    · simp only [touches]; exact Ne.symm h4
    · simp only [copyR, touches, not_or]; exact ⟨Ne.symm h5, Ne.symm h5, Ne.symm h6⟩
    · simp only [touches]; exact Ne.symm h5
    · simp only [touches, not_or]
      exact ⟨Ne.symm h5, tr_sb_nt M θ k x h1 h4 h2 h3⟩

theorem tr_rb_c1 : ¬ touches GR.c1 (tr_rb M) := by
  refine not_touch_cseq ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro c (rfl | rfl)
  · refine not_touch_cseq ?_
    simp only [List.mem_map]
    rintro c ⟨θ, -, rfl⟩
    exact tr_θ_nt M θ .c1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simp [touches]

theorem tr_rb_out (H t : ℕ) (v : St GR) (hb : v.regs .base = t * Wd M.tm H)
    (hw : v.regs .w = Wd M.tm H) (hh : v.regs .h = H) :
    (eval (tr_rb M) v).regs .base = (t + 1) * Wd M.tm H ∧
    (∀ x, x ≠ .cg → x ≠ .sg → x ≠ .c2 → x ≠ .base → (eval (tr_rb M) v).regs x = v.regs x) ∧
    (eval (tr_rb M) v).inp = v.inp ∧
    (eval (tr_rb M) v).outr =
      (encG M.tm H ((wins M.tm).flatMap (transCl M.tm H t))).reverse ++ v.outr := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := tr_fold
    (fun u => u.inp = v.inp ∧ ∀ x, x ≠ .cg → x ≠ .sg → x ≠ .c2 → u.regs x = v.regs x)
    (transθ M) (fun θ => encG M.tm H (transCl M.tm H t θ)) (wins M.tm)
    (fun θ _ u hu => by
      obtain ⟨hu1, hu2⟩ := hu
      obtain ⟨f1, f2⟩ := tr_θ_frame M θ u
      refine ⟨⟨f1.trans hu1, fun x a b c => (f2 x a b c).trans (hu2 x a b c)⟩, ?_⟩
      exact tr_θ_out M θ H t u (by rw [hu2 .base (by decide) (by decide) (by decide), hb])
        (by rw [hu2 .w (by decide) (by decide) (by decide), hw])
        (by rw [hu2 .h (by decide) (by decide) (by decide), hh]))
    v ⟨rfl, fun _ _ _ _ => rfl⟩
  have e : eval (tr_rb M) v =
      eval (.add .base .w) (eval (cseq ((wins M.tm).map (transθ M))) v) := rfl
  rw [e]
  generalize eval (cseq ((wins M.tm).map (transθ M))) v = u at h1 h2 h3
  have ub : u.regs .base = t * Wd M.tm H := by simp_all
  have uw : u.regs .w = Wd M.tm H := by rw [h2 .w (by decide) (by decide) (by decide), hw]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [eval, Function.update_self, ub, uw]; ring
  · intro x a b c d
    simp only [eval, Function.update_of_ne d]
    exact h2 x a b c
  · exact h1
  · show u.outr = _
    rw [h3, encG_flatMap]

theorem out_transP : OutTransP M := by
  intro T H s hT hW hH _
  dsimp only
  have e0 : eval (transP M) s =
      eval (.rep .c1 (tr_rb M)) (eval (copyR .c1 .t) (eval (.clr .base) s)) := rfl
  have s1r : (eval (copyR .c1 .t) (eval (.clr .base) s)).regs =
      Function.update (Function.update s.regs .base 0) .c1 T := by
    rw [eval_copyR (by decide)]; simp [eval, hT]
  have s1i : (eval (copyR .c1 .t) (eval (.clr .base) s)).inp = s.inp := by rfl
  have s1o : (eval (copyR .c1 .t) (eval (.clr .base) s)).outr = s.outr := by rfl
  rw [e0]
  generalize eval (copyR .c1 .t) (eval (.clr .base) s) = s1 at s1r s1i s1o
  rw [eval_rep .c1 (tr_rb M) (tr_rb_c1 M)]
  have hc1 : s1.regs .c1 = T := by rw [s1r]; simp
  rw [hc1]
  obtain ⟨⟨i1, i2, i3⟩, i4⟩ := iter_idx (tr_rb M)
    (fun t v => v.regs .base = t * Wd M.tm H ∧
      (∀ x, x ≠ .cg → x ≠ .sg → x ≠ .c2 → x ≠ .base → x ≠ .c1 → v.regs x = s.regs x) ∧
        v.inp = s.inp)
    (fun t => encG M.tm H ((wins M.tm).flatMap (transCl M.tm H t)))
    (fun t v hv => by
      obtain ⟨hv1, hv2, hv3⟩ := hv
      have hw' : v.regs .w = Wd M.tm H := by simp_all
      have hh' : v.regs .h = H := by simp_all
      obtain ⟨r1, r2, r3, r4⟩ := tr_rb_out M H t v hv1 hw' hh'
      exact ⟨⟨r1, fun x a b c d e => (r2 x a b c d).trans (hv2 x a b c d e), r3.trans hv3⟩, r4⟩)
    T 0 s1 ⟨by rw [s1r]; simp, fun x _ _ _ d e => by simp_all, s1i⟩
  simp only [Nat.zero_add] at i1 i4
  refine ⟨?_, ?_, ?_, ?_⟩
  · show ((eval (tr_rb M))^[T] s1).outr = _
    rw [i4, encG_flatMap, s1o]
  all_goals simp_all

def tr_LL : ℕ := (kList M.tm).length * dep M.tm + 3

def tr_c1 : ℕ := 12 * tr_LL M + 2

def tr_c2 : ℕ := 20 + NV M.tm * tr_c1 M

def tr_c3 : ℕ :=
  tr_c1 M + (kList M.tm).length * slack M.tm * tr_c1 M + (kList M.tm).length * tr_c2 M + 3

def tr_c4 : ℕ := (wins M.tm).length * tr_c3 M + 8

theorem tr_cl_bd (θ : Win M.tm) (ex : List (List GR × ℕ × Bool)) (s : St GR) (U : ℕ)
    (he : ex.length ≤ 2) (he3 : ∀ l ∈ ex, l.1.length ≤ 3) (hU : ∀ x, s.regs x ≤ U) :
    cost (clause (hypL M θ ++ ex)) s ≤ tr_c1 M * (U + 1) := by
  have h := tr_clause_cost (hypL M θ ++ ex) s U (by
    intro l hl
    rcases List.mem_append.1 hl with hl | hl
    · rw [tr_hypL_reg M θ l hl]; simp
    · exact he3 l hl) hU
  have hlen : (hypL M θ ++ ex).length ≤ tr_LL M := by
    rw [List.length_append, tr_hypL_len]; unfold tr_LL; omega
  have h2 : (hypL M θ ++ ex).length * (12 * U + 8) ≤ tr_LL M * (12 * U + 8) :=
    Nat.mul_le_mul_right _ hlen
  unfold tr_c1
  nlinarith

theorem tr_vlist_len (k : M.tm.K) : (vlist M.tm k).length ≤ NV M.tm := by
  simp only [vlist, Finset.length_toList, NV]
  exact Finset.le_sup (f := fun k => (vset M.tm k).card) (Finset.mem_univ k)

theorem tr_sh_bd (θ : Win M.tm) (k : M.tm.K) (s : St GR) (U B : ℕ) (hU : ∀ x, s.regs x ≤ U)
    (hh : s.regs .h ≤ B) (hUB : B + (slack M.tm + dep M.tm + B) * cK M.tm ≤ U) :
    cost (shiftK M θ k) s ≤ tr_c2 M * ((U + 1) * (B + 1)) ∧
      ∀ x, (eval (shiftK M θ k) s).regs x ≤ U := by
  have hLs : ((eff M.tm θ).stk k).length ≤ slack M.tm := eff_len M.tm θ k
  have hmono : ∀ a, a ≤ slack M.tm + dep M.tm + B → a * cK M.tm ≤ U := fun a ha =>
    le_trans (Nat.mul_le_mul_right _ ha) (by omega)
  have hrj : ∀ j, j ≤ s.regs .h - (slack M.tm + ((eff M.tm θ).stk k).length) → ∀ x,
      tr_rj M s.regs ((eff M.tm θ).stk k).length
        (s.regs .h - (slack M.tm + ((eff M.tm θ).stk k).length)) j x ≤ U := by
    intro j hj x
    simp only [tr_rj, Function.update_apply]
    split_ifs
    · exact hmono _ (by omega)
    · exact hmono _ (by omega)
    all_goals grind
  refine ⟨?_, ?_⟩
  · have hca := tr_cost_append (tr_su M θ k) [Cmd.rep GR.c2 (tr_sb M θ k)] s
    rw [tr_su_eval] at hca
    have hsu : cost (cseq (tr_su M θ k)) s =
        2 * s.regs .cg + 2 * s.regs .sg + 2 * s.regs .c2 + 4 * s.regs .h + 9 := by
      simp [tr_su, cseq, cost, eval, copyR]
      omega
    have hrep : ∀ u : St GR, cost (cseq [Cmd.rep GR.c2 (tr_sb M θ k)]) u =
        cost (Cmd.rep GR.c2 (tr_sb M θ k)) u + 1 := fun u => rfl
    rw [hsu, hrep, cost_rep .c2 (tr_sb M θ k)
      (tr_sb_nt M θ k .c2 (by decide) (by decide) (by decide) (by decide))] at hca
    have hc2 : (⟨tr_rj M s.regs ((eff M.tm θ).stk k).length
        (s.regs .h - (slack M.tm + ((eff M.tm θ).stk k).length)) 0, s.inp, s.outr⟩ :
          St GR).regs .c2 = s.regs .h - (slack M.tm + ((eff M.tm θ).stk k).length) := by rfl
    rw [hc2] at hca
    have hpass : ∀ j, j < s.regs .h - (slack M.tm + ((eff M.tm θ).stk k).length) →
        cost (tr_sb M θ k) ((eval (tr_sb M θ k))^[j] ⟨tr_rj M s.regs ((eff M.tm θ).stk k).length
          (s.regs .h - (slack M.tm + ((eff M.tm θ).stk k).length)) 0, s.inp, s.outr⟩) ≤
          NV M.tm * (tr_c1 M * (U + 1)) + 4 := by
      intro j hj
      obtain ⟨g1, -, -⟩ := tr_sb_iter M θ k s.regs
        (s.regs .h - (slack M.tm + ((eff M.tm θ).stk k).length)) s.inp s.outr j
      generalize (eval (tr_sb M θ k))^[j] ⟨tr_rj M s.regs ((eff M.tm θ).stk k).length
          (s.regs .h - (slack M.tm + ((eff M.tm θ).stk k).length)) 0, s.inp, s.outr⟩ = v at g1 ⊢
      have hv : ∀ x, v.regs x ≤ U := fun x => by rw [g1]; exact hrj j hj.le x
      have hcost : cost (tr_sb M θ k) v =
          cost (cseq ((vlist M.tm k).map fun a => clause (tr_sl M θ k a))) v + (1 + (1 + 1)) :=
        rfl
      rw [hcost]
      have h1 := tr_cost_fold (fun u => u.regs = v.regs) (tr_c1 M * (U + 1))
        ((vlist M.tm k).map fun a => clause (tr_sl M θ k a)) (by
          intro c hc u hu
          simp only [List.mem_map] at hc
          obtain ⟨a, -, rfl⟩ := hc
          refine ⟨by rw [tr_eval_clause]; exact hu, ?_⟩
          exact tr_cl_bd M θ _ u U (by simp) (by simp) (fun x => by rw [hu]; exact hv x)) v rfl
      rw [List.length_map] at h1
      have h2 := Nat.mul_le_mul_right (tr_c1 M * (U + 1)) (tr_vlist_len M k)
      omega
    have hsum := tr_sum_le _ _ _ hpass
    have hnB : s.regs .h - (slack M.tm + ((eff M.tm θ).stk k).length) ≤ B := by omega
    have hQ1 : U + 1 ≤ (U + 1) * (B + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have hQ2 : B + 1 ≤ (U + 1) * (B + 1) := Nat.le_mul_of_pos_left _ (by omega)
    have hp2 : (s.regs .h - (slack M.tm + ((eff M.tm θ).stk k).length)) *
        (NV M.tm * (tr_c1 M * (U + 1)) + 4) ≤ (NV M.tm * tr_c1 M + 4) * ((U + 1) * (B + 1)) := by
      calc (s.regs .h - (slack M.tm + ((eff M.tm θ).stk k).length)) *
            (NV M.tm * (tr_c1 M * (U + 1)) + 4)
          ≤ (B + 1) * (NV M.tm * (tr_c1 M * (U + 1)) + 4) := Nat.mul_le_mul_right _ (by omega)
        _ = NV M.tm * tr_c1 M * ((U + 1) * (B + 1)) + 4 * (B + 1) := by ring
        _ ≤ NV M.tm * tr_c1 M * ((U + 1) * (B + 1)) + 4 * ((U + 1) * (B + 1)) := by omega
        _ = (NV M.tm * tr_c1 M + 4) * ((U + 1) * (B + 1)) := by ring
    rw [tr_shiftK_eq]
    have hBU : B ≤ U := by omega
    have := hU .cg
    have := hU .sg
    have := hU .c2
    unfold tr_c2
    linarith [hca, hsum, hp2, hQ1, Nat.zero_le (U * B)]
  · intro x
    rw [tr_shiftK_eval]
    grind

theorem tr_cells_len (θ : Win M.tm) :
    (tr_cells M θ).length ≤ (kList M.tm).length * slack M.tm := by
  unfold tr_cells
  rw [List.length_flatMap]
  have := List.sum_le_card_nsmul ((kList M.tm).map fun k =>
    ((List.range ((eff M.tm θ).stk k).length).map fun i => clause (hypL M θ ++
      [([.base, .w], i * cK M.tm + cOff M.tm k ((eff M.tm θ).stk k)[i]?, true)])).length)
    (slack M.tm) (by
      intro x hx
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
      simp only [List.length_map, List.length_range]
      exact eff_len M.tm θ k)
  simpa using this

theorem tr_θ_bd (θ : Win M.tm) (s : St GR) (U B : ℕ) (hU : ∀ x, s.regs x ≤ U)
    (hh : s.regs .h ≤ B) (hUB : B + (slack M.tm + dep M.tm + B) * cK M.tm ≤ U) :
    cost (transθ M θ) s ≤ tr_c3 M * ((U + 1) * (B + 1)) ∧
      ∀ x, (eval (transθ M θ) s).regs x ≤ U := by
  have ec : cost (transθ M θ) s = cost (tr_ctl M θ) s + (cost (cseq (tr_cells M θ))
      (eval (tr_ctl M θ) s) + (cost (cseq ((kList M.tm).map (shiftK M θ)))
        (eval (cseq (tr_cells M θ)) (eval (tr_ctl M θ) s)) + 1)) := rfl
  have r1 : (eval (tr_ctl M θ) s).regs = s.regs := by unfold tr_ctl; rw [tr_eval_clause]
  have hcl : ∀ c ∈ tr_cells M θ, ∀ v : St GR, (eval c v).regs = v.regs ∧
      ((∀ x, v.regs x ≤ U) → cost c v ≤ tr_c1 M * (U + 1)) := by
    intro c hc v
    simp only [tr_cells, List.mem_flatMap, List.mem_map] at hc
    obtain ⟨k, -, i, -, rfl⟩ := hc
    exact ⟨by rw [tr_eval_clause], fun hv => tr_cl_bd M θ _ v U (by simp) (by simp) hv⟩
  have r2 : (eval (cseq (tr_cells M θ)) (eval (tr_ctl M θ) s)).regs = s.regs :=
    tr_foldP (fun v => v.regs = s.regs) (tr_cells M θ)
      (fun c hc v hv => (hcl c hc v).1.trans hv) _ r1
  have k1 : cost (tr_ctl M θ) s ≤ tr_c1 M * (U + 1) := tr_cl_bd M θ _ s U (by simp) (by simp) hU
  have k2 : cost (cseq (tr_cells M θ)) (eval (tr_ctl M θ) s) ≤
      (tr_cells M θ).length * (tr_c1 M * (U + 1)) + 1 :=
    tr_cost_fold (fun v => v.regs = s.regs) _ (tr_cells M θ)
      (fun c hc v hv => ⟨(hcl c hc v).1.trans hv, (hcl c hc v).2 (fun x => by rw [hv]; exact hU x)⟩)
      _ r1
  have hsh : ∀ c ∈ (kList M.tm).map (shiftK M θ), ∀ v : St GR,
      (∀ x, v.regs x ≤ U) ∧ v.regs .h ≤ B →
      ((∀ x, (eval c v).regs x ≤ U) ∧ (eval c v).regs .h ≤ B) ∧
        cost c v ≤ tr_c2 M * ((U + 1) * (B + 1)) := by
    intro c hc v hv
    simp only [List.mem_map] at hc
    obtain ⟨k, -, rfl⟩ := hc
    obtain ⟨b1, b2⟩ := tr_sh_bd M θ k v U B hv.1 hv.2 hUB
    refine ⟨⟨b2, ?_⟩, b1⟩
    rw [(tr_shiftK_frame M θ k v).2 .h (by decide) (by decide) (by decide)]; exact hv.2
  have h0 : (∀ x, (eval (cseq (tr_cells M θ)) (eval (tr_ctl M θ) s)).regs x ≤ U) ∧
      (eval (cseq (tr_cells M θ)) (eval (tr_ctl M θ) s)).regs .h ≤ B :=
    ⟨fun x => by rw [r2]; exact hU x, by rw [r2]; exact hh⟩
  have k3 := tr_cost_fold (fun v => (∀ x, v.regs x ≤ U) ∧ v.regs .h ≤ B) _ _ hsh _ h0
  have hfin := tr_foldP (fun v => (∀ x, v.regs x ≤ U) ∧ v.regs .h ≤ B) _
    (fun c hc v hv => (hsh c hc v hv).1) _ h0
  refine ⟨?_, fun x => by rw [tr_θ_eq]; exact hfin.1 x⟩
  rw [ec]
  rw [List.length_map] at k3
  have hl := tr_cells_len M θ
  have hQ1 : U + 1 ≤ (U + 1) * (B + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hQ0 : 1 ≤ (U + 1) * (B + 1) := le_trans (by omega) hQ1
  have hm0 : tr_c1 M * (U + 1) ≤ tr_c1 M * ((U + 1) * (B + 1)) := Nat.mul_le_mul_left _ hQ1
  have hm1 : (tr_cells M θ).length * (tr_c1 M * (U + 1)) ≤
      (kList M.tm).length * slack M.tm * tr_c1 M * ((U + 1) * (B + 1)) := by
    calc (tr_cells M θ).length * (tr_c1 M * (U + 1))
        ≤ ((kList M.tm).length * slack M.tm) * (tr_c1 M * ((U + 1) * (B + 1))) :=
          Nat.mul_le_mul hl hm0
      _ = (kList M.tm).length * slack M.tm * tr_c1 M * ((U + 1) * (B + 1)) := by ring
  unfold tr_c3
  linarith [k1, k2, k3, hm0, hm1, hQ0]

theorem tr_rb_bd (s : St GR) (U B : ℕ) (hU : ∀ x, s.regs x ≤ U) (hh : s.regs .h ≤ B)
    (hw : s.regs .w ≤ B) (hUB : B + (slack M.tm + dep M.tm + B) * cK M.tm ≤ U) :
    cost (tr_rb M) s ≤ tr_c4 M * ((U + 1) * (B + 1)) ∧
    (∀ x, x ≠ .base → (eval (tr_rb M) s).regs x ≤ U) ∧
    (eval (tr_rb M) s).regs .base = s.regs .base + s.regs .w ∧
    (∀ x, x ≠ .cg → x ≠ .sg → x ≠ .c2 → x ≠ .base → (eval (tr_rb M) s).regs x = s.regs x) := by
  have hstep : ∀ c ∈ (wins M.tm).map (transθ M), ∀ v : St GR,
      ((∀ x, v.regs x ≤ U) ∧ ∀ x, x ≠ .cg → x ≠ .sg → x ≠ .c2 → v.regs x = s.regs x) →
      ((∀ x, (eval c v).regs x ≤ U) ∧
        ∀ x, x ≠ .cg → x ≠ .sg → x ≠ .c2 → (eval c v).regs x = s.regs x) ∧
        cost c v ≤ tr_c3 M * ((U + 1) * (B + 1)) := by
    intro c hc v hv
    simp only [List.mem_map] at hc
    obtain ⟨θ, -, rfl⟩ := hc
    obtain ⟨hv1, hv2⟩ := hv
    have hvh : v.regs .h ≤ B := by rw [hv2 .h (by decide) (by decide) (by decide)]; exact hh
    obtain ⟨b1, b2⟩ := tr_θ_bd M θ v U B hv1 hvh hUB
    obtain ⟨-, f2⟩ := tr_θ_frame M θ v
    exact ⟨⟨b2, fun x a b c => (f2 x a b c).trans (hv2 x a b c)⟩, b1⟩
  have hP0 : (∀ x, s.regs x ≤ U) ∧ ∀ x, x ≠ .cg → x ≠ .sg → x ≠ .c2 → s.regs x = s.regs x :=
    ⟨hU, fun _ _ _ _ => rfl⟩
  have k1 := tr_cost_fold _ _ _ hstep s hP0
  have hu := tr_foldP _ _ (fun c hc v hv => (hstep c hc v hv).1) s hP0
  have ec : cost (tr_rb M) s = cost (cseq ((wins M.tm).map (transθ M))) s +
      (cost (.add .base .w) (eval (cseq ((wins M.tm).map (transθ M))) s) + 1) := rfl
  have e : eval (tr_rb M) s =
      eval (.add .base .w) (eval (cseq ((wins M.tm).map (transθ M))) s) := rfl
  rw [ec, e]
  rw [List.length_map] at k1
  generalize eval (cseq ((wins M.tm).map (transθ M))) s = u at hu ⊢
  obtain ⟨hu1, hu2⟩ := hu
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hc : cost (Cmd.add GR.base GR.w) u = 4 * u.regs .w + 2 := rfl
    rw [hc, hu2 .w (by decide) (by decide) (by decide)]
    have hQ2 : B + 1 ≤ (U + 1) * (B + 1) := Nat.le_mul_of_pos_left _ (by omega)
    unfold tr_c4
    linarith [k1, hQ2, hw]
  · intro x hx
    simp only [eval, Function.update_of_ne hx]
    exact hu1 x
  · simp only [eval, Function.update_self]
    rw [hu2 .base (by decide) (by decide) (by decide), hu2 .w (by decide) (by decide) (by decide)]
  · intro x a b c d
    simp only [eval, Function.update_of_ne d]
    exact hu2 x a b c

theorem pb_transP : PhaseBound (transP M) := by
  refine ⟨15 + tr_c4 M * (1 + (slack M.tm + dep M.tm + 1) * cK M.tm) +
    (1 + (slack M.tm + dep M.tm + 1) * cK M.tm), fun s B hB => ?_⟩
  have hUB : B + (slack M.tm + dep M.tm + B) * cK M.tm ≤
      B * B + (B + (slack M.tm + dep M.tm + B) * cK M.tm) := by omega
  have hU1 : B * B + (B + (slack M.tm + dep M.tm + B) * cK M.tm) + 1 ≤
      (1 + (slack M.tm + dep M.tm + 1) * cK M.tm) * (B + 1) ^ 2 := by grind
  generalize hU : B * B + (B + (slack M.tm + dep M.tm + B) * cK M.tm) = U at hUB hU1
  have hBU : B * B ≤ U := by omega
  generalize hcU : 1 + (slack M.tm + dep M.tm + 1) * cK M.tm = cU at hU1 ⊢
  have e0 : eval (transP M) s =
      eval (.rep .c1 (tr_rb M)) (eval (copyR .c1 .t) (eval (.clr .base) s)) := rfl
  have c0 : cost (transP M) s = cost (.clr .base) s + (cost (copyR .c1 .t) (eval (.clr .base) s) +
      (cost (.rep .c1 (tr_rb M)) (eval (copyR .c1 .t) (eval (.clr .base) s)) + 1)) := rfl
  have hcb : cost (Cmd.clr GR.base) s = 2 * s.regs .base + 1 := rfl
  have hcp : cost (copyR .c1 .t) (eval (.clr .base) s) =
      2 * s.regs .c1 + 1 + (4 * s.regs .t + 2) := by rfl
  have s1r : (eval (copyR .c1 .t) (eval (.clr .base) s)).regs =
      Function.update (Function.update s.regs .base 0) .c1 (s.regs .t) := by
    rw [eval_copyR (by decide)]; simp [eval]
  rw [e0, c0, hcb, hcp]
  generalize eval (copyR .c1 .t) (eval (.clr .base) s) = s1 at s1r
  rw [cost_rep .c1 (tr_rb M) (tr_rb_c1 M), eval_rep .c1 (tr_rb M) (tr_rb_c1 M)]
  have hc1 : s1.regs .c1 = s.regs .t := by rw [s1r]; simp
  rw [hc1]
  have hs1B : ∀ x, s1.regs x ≤ B := by
    intro x
    rw [s1r]
    grind
  have hinv := tr_iter_lt (tr_rb M) (fun t v => v.regs .base = t * s.regs .w ∧
      v.regs .w = s.regs .w ∧ v.regs .h = s.regs .h ∧ ∀ x, v.regs x ≤ U) (s.regs .t) (by
      intro t v ht hv
      obtain ⟨hv1, hv2, hv3, hv4⟩ := hv
      obtain ⟨r1, r2, r3, r4⟩ := tr_rb_bd M v U B hv4 (by rw [hv3]; exact hB _)
        (by rw [hv2]; exact hB _) hUB
      refine ⟨by rw [r3, hv1, hv2]; ring,
        by rw [r4 .w (by decide) (by decide) (by decide) (by decide), hv2],
        by rw [r4 .h (by decide) (by decide) (by decide) (by decide), hv3], fun x => ?_⟩
      by_cases hx : x = .base
      · subst hx
        rw [r3, hv1, hv2]
        have h1 : t + 1 ≤ B := by have := hB .t; omega
        have h2 : (t + 1) * s.regs .w ≤ B * B := Nat.mul_le_mul h1 (hB _)
        grind
      · exact r2 x hx) s1
    ⟨by rw [s1r]; simp, by rw [s1r]; simp, by rw [s1r]; simp,
      fun x => le_trans (hs1B x) (by omega)⟩
  have hpass : ∀ j, j < s.regs .t →
      cost (tr_rb M) ((eval (tr_rb M))^[j] s1) ≤ tr_c4 M * ((U + 1) * (B + 1)) := by
    intro j hj
    obtain ⟨hv1, hv2, hv3, hv4⟩ := hinv j hj.le
    exact (tr_rb_bd M _ U B hv4 (by rw [hv3]; exact hB _) (by rw [hv2]; exact hB _) hUB).1
  have hsum := tr_sum_le _ _ _ hpass
  have hfin := (hinv (s.regs .t) le_rfl).2.2.2
  have hQ : (U + 1) * (B + 1) ≤ cU * (B + 1) ^ 3 := by
    calc (U + 1) * (B + 1) ≤ cU * (B + 1) ^ 2 * (B + 1) := Nat.mul_le_mul_right _ hU1
      _ = cU * (B + 1) ^ 3 := by ring
  have hN : B + 1 ≤ (B + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
  have hN2 : (B + 1) ^ 2 ≤ (B + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  refine ⟨?_, fun x => ?_⟩
  · have hS : s.regs .t * (tr_c4 M * ((U + 1) * (B + 1))) ≤ tr_c4 M * cU * (B + 1) ^ 4 := by
      calc s.regs .t * (tr_c4 M * ((U + 1) * (B + 1)))
          ≤ (B + 1) * (tr_c4 M * (cU * (B + 1) ^ 3)) :=
            Nat.mul_le_mul (by have := hB .t; omega) (Nat.mul_le_mul_left _ hQ)
        _ = tr_c4 M * cU * (B + 1) ^ 4 := by ring
    grind
  · show Function.update ((eval (tr_rb M))^[s.regs .t] s1).regs .c1 0 x ≤ _
    have hUK : U ≤ (15 + tr_c4 M * cU + cU) * (B + 1) ^ 4 := by
      have h2 : cU * (B + 1) ^ 2 ≤ cU * (B + 1) ^ 4 := Nat.mul_le_mul_left _ hN2
      nlinarith [h2, hU1, Nat.zero_le (tr_c4 M * cU * (B + 1) ^ 4)]
    grind

end TransPh

end B0001.CL
