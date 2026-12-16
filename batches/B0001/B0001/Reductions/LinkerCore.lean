import B0001.Machine.Spec

namespace B0001.Link

open B0001.Univ

theorem la_step_halt {P : Prog} {n : ℕ} {stk : ℕ → List ℕ} (h : P.getD n .halt = .halt) :
    step P ⟨some n, stk⟩ = ⟨none, stk⟩ := by
  simp only [step, h]

theorem la_step_jump {P : Prog} {n m : ℕ} {stk : ℕ → List ℕ} (h : P.getD n .halt = .jump m) :
    step P ⟨some n, stk⟩ = ⟨some m, stk⟩ := by
  simp only [step, h]

theorem la_step_push {P : Prog} {n k s m : ℕ} {stk : ℕ → List ℕ}
    (h : P.getD n .halt = .push k s m) :
    step P ⟨some n, stk⟩ = ⟨some m, Function.update stk k (s :: stk k)⟩ := by
  simp only [step, h]

theorem la_step_pop_nil {P : Prog} {n k e : ℕ} {tbl : List ℕ} {stk : ℕ → List ℕ}
    (h : P.getD n .halt = .pop k e tbl) (hk : stk k = []) :
    step P ⟨some n, stk⟩ = ⟨some e, stk⟩ := by
  simp only [step, h, hk]

theorem la_step_pop_cons {P : Prog} {n k e : ℕ} {tbl : List ℕ} {stk : ℕ → List ℕ} {s : ℕ}
    {r : List ℕ} (h : P.getD n .halt = .pop k e tbl) (hk : stk k = s :: r) :
    step P ⟨some n, stk⟩ = ⟨some (tbl.getD s 0), Function.update stk k r⟩ := by
  simp only [step, h, hk]

theorem la_cfg_eta {C : Cfg} {n : ℕ} (h : C.pc = some n) : C = ⟨some n, C.stk⟩ := by
  obtain ⟨pc, stk⟩ := C
  simp_all

theorem la_iter_trans {α : Type} {f : α → α} {a b c : α} {m n : ℕ} (h1 : f^[m] a = b)
    (h2 : f^[n] b = c) : f^[n + m] a = c := by
  rw [Function.iterate_add_apply, h1, h2]

theorem la_getD_app (P : Prog) (m : ℕ) : (P ++ [Instr.halt]).getD m .halt = P.getD m .halt := by
  grind

theorem la_step_app (P : Prog) : step (P ++ [Instr.halt]) = step P := by
  funext c
  obtain ⟨pc, stk⟩ := c
  cases pc with
  | none => rfl
  | some n => simp only [step, la_getD_app]

theorem la_runFor_app (P : Prog) (e : List ℕ) (f : ℕ) :
    runFor (P ++ [Instr.halt]) e f = runFor P e f := by
  unfold runFor
  rw [la_step_app]

theorem la_step_out {P : Prog} {c : Cfg} {m : ℕ} (hc : c.pc = some m) (hm : P.length ≤ m) :
    step P c = ⟨none, c.stk⟩ := by
  rw [la_cfg_eta hc]
  exact la_step_halt (List.getD_eq_default _ _ hm)

def la_layout (B M : ℕ) (slots : List Prog) : Prog :=
  (List.range M).flatMap fun m => (List.range B).map fun j => (slots.getD j []).getD m .halt

theorem la_layout_succ (B M : ℕ) (slots : List Prog) :
    la_layout B (M + 1) slots =
      la_layout B M slots ++ (List.range B).map fun j => (slots.getD j []).getD M .halt := by
  simp only [la_layout, List.range_succ, List.flatMap_append, List.flatMap_singleton]

theorem la_layout_length (B M : ℕ) (slots : List Prog) :
    (la_layout B M slots).length = B * M := by
  induction M with
  | zero => simp [la_layout]
  | succ M ih =>
      rw [la_layout_succ, List.length_append, ih, List.length_map, List.length_range]
      ring

theorem la_pos_lt {B M j m : ℕ} (hj : j < B) (hm : m < M) : B * m + j < B * M := by
  have h := Nat.mul_le_mul_left B (show m + 1 ≤ M by omega)
  grind

theorem la_layout_getD (B M : ℕ) (slots : List Prog) {j m : ℕ} (hj : j < B) (hm : m < M) :
    (la_layout B M slots).getD (B * m + j) .halt = (slots.getD j []).getD m .halt := by
  induction M with
  | zero => omega
  | succ M ih =>
      rw [la_layout_succ]
      rcases Nat.lt_or_ge m M with h | h
      · have hl0 : B * m + j < (la_layout B M slots).length := by
          rw [la_layout_length]
          exact la_pos_lt hj h
        grind
      · have hmM : m = M := by omega
        rw [hmM]
        have hl1 : (la_layout B M slots).length ≤ B * M + j := by
          rw [la_layout_length]
          omega
        rw [List.getD_append_right _ _ _ _ hl1, la_layout_length,
          show B * M + j - B * M = j by omega]
        simp_all

theorem la_slot {B M : ℕ} {slots : List Prog} {j : ℕ} {s : Prog} (hj : j < B)
    (hs : slots.getD j [] = s) (hM : s.length ≤ M) :
    ∀ m < s.length, (la_layout B M slots).getD (B * m + j) .halt = s.getD m .halt := by
  intro m hm
  rw [la_layout_getD B M slots hj (by omega), hs]

def la_rl (B j X len m : ℕ) : ℕ := if m < len then B * m + j else X

def la_pad (l : List ℕ) (T d : ℕ) : List ℕ := l ++ List.replicate (T - l.length) d

def la_relI (B j X T len : ℕ) (σ : ℕ → ℕ) : Instr → Instr
  | .halt => .jump X
  | .jump m => .jump (la_rl B j X len m)
  | .push k s m => .push (σ k) s (la_rl B j X len m)
  | .pop k e tbl => .pop (σ k) (la_rl B j X len e)
      (la_pad (tbl.map (la_rl B j X len)) T (la_rl B j X len 0))

def la_bslot (B j X T : ℕ) (σ : ℕ → ℕ) (P : Prog) : Prog :=
  (P ++ [Instr.halt]).map (la_relI B j X T (P ++ [Instr.halt]).length σ)

theorem la_bslot_length (B j X T : ℕ) (σ : ℕ → ℕ) (P : Prog) :
    (la_bslot B j X T σ P).length = P.length + 1 := by
  simp [la_bslot]

theorem la_bslot_getD (B j X T : ℕ) (σ : ℕ → ℕ) (P : Prog) {m : ℕ}
    (hm : m < (P ++ [Instr.halt]).length) :
    (la_bslot B j X T σ P).getD m .halt =
      la_relI B j X T (P ++ [Instr.halt]).length σ ((P ++ [Instr.halt]).getD m .halt) := by
  unfold la_bslot
  grind

theorem la_pad_getD (tbl : List ℕ) (g : ℕ → ℕ) {T a : ℕ} (ha : a < T) :
    (la_pad (tbl.map g) T (g 0)).getD a 0 = g (tbl.getD a 0) := by
  unfold la_pad
  grind

def la_cpc (B j X len : ℕ) : Option ℕ → ℕ
  | none => X
  | some m => la_rl B j X len m

def la_Corr (B j X len : ℕ) (σ : ℕ → ℕ) (S₀ : ℕ → List ℕ) (c C : Cfg) : Prop :=
  C.pc = some (la_cpc B j X len c.pc) ∧ (∀ k, C.stk (σ k) = c.stk k) ∧
    ∀ i, (∀ k, σ k ≠ i) → C.stk i = S₀ i

def la_SymLt (T : ℕ) (c : Cfg) : Prop := ∀ k, ∀ a ∈ c.stk k, a < T

def la_PushLt (T : ℕ) (P : Prog) : Prop :=
  ∀ m k a n, P.getD m .halt = .push k a n → a < T

theorem la_pushLt_app {T : ℕ} {P : Prog} (h : la_PushLt T P) : la_PushLt T (P ++ [Instr.halt]) := by
  intro m k a n hm
  rw [la_getD_app] at hm
  exact h m k a n hm

theorem la_symLt_step {P : Prog} {T : ℕ} (hP : la_PushLt T P) {c : Cfg} (hc : la_SymLt T c) :
    la_SymLt T (step P c) := by
  obtain ⟨pc, stk⟩ := c
  cases pc with
  | none => exact hc
  | some n =>
      cases hI : P.getD n .halt with
      | halt => rw [la_step_halt hI]; exact hc
      | jump m => rw [la_step_jump hI]; exact hc
      | push k a m =>
          rw [la_step_push hI]
          intro k' b hb
          simp only [Function.update_apply] at hb
          aesop
      | pop k e tbl =>
          cases hs : stk k with
          | nil => rw [la_step_pop_nil hI hs]; exact hc
          | cons a r =>
              rw [la_step_pop_cons hI hs]
              intro k' b hb
              simp only [Function.update_apply] at hb
              split_ifs at hb with hk
              · exact hc k b (by show b ∈ stk k; rw [hs]; exact List.mem_cons_of_mem _ hb)
              · exact hc k' b hb

theorem la_symLt_iter {P : Prog} {T : ℕ} (hP : la_PushLt T P) {c : Cfg} (hc : la_SymLt T c) :
    ∀ n, la_SymLt T ((step P)^[n] c)
  | 0 => hc
  | n + 1 => by
      rw [Function.iterate_succ_apply']
      exact la_symLt_step hP (la_symLt_iter hP hc n)

section Sim

variable {Q P : Prog} {B j X T : ℕ} {σ : ℕ → ℕ}

theorem la_step_corr (hσ : Function.Injective σ)
    (hQ : ∀ m < P.length, Q.getD (B * m + j) .halt = la_relI B j X T P.length σ (P.getD m .halt))
    {S₀ : ℕ → List ℕ} {c C : Cfg} (hc : la_Corr B j X P.length σ S₀ c C) {m : ℕ}
    (hm : c.pc = some m) (hml : m < P.length) (hT : la_SymLt T c) :
    la_Corr B j X P.length σ S₀ (step P c) (step Q C) := by
  obtain ⟨pc, stk⟩ := c
  obtain ⟨PC, STK⟩ := C
  obtain ⟨h1, h2, h3⟩ := hc
  simp only at hm h1 h2 h3
  subst hm
  have hPC : PC = some (B * m + j) := by
    rw [h1]
    simp [la_cpc, la_rl, hml]
  subst hPC
  have hQm := hQ m hml
  cases hI : P.getD m .halt with
  | halt =>
      rw [hI] at hQm
      simp only [la_relI] at hQm
      rw [la_step_halt hI, la_step_jump hQm]
      exact ⟨rfl, h2, h3⟩
  | jump n =>
      rw [hI] at hQm
      simp only [la_relI] at hQm
      rw [la_step_jump hI, la_step_jump hQm]
      exact ⟨rfl, h2, h3⟩
  | push k a n =>
      rw [hI] at hQm
      simp only [la_relI] at hQm
      rw [la_step_push hI, la_step_push hQm]
      refine ⟨rfl, fun k' => ?_, fun i hi => ?_⟩
      all_goals grind
  | pop k e tbl =>
      rw [hI] at hQm
      simp only [la_relI] at hQm
      cases hs : stk k with
      | nil =>
          rw [la_step_pop_nil hI hs, la_step_pop_nil hQm (by rw [h2, hs])]
          exact ⟨rfl, h2, h3⟩
      | cons a r =>
          have ha : a < T := hT k a (by show a ∈ stk k; rw [hs]; exact List.mem_cons_self ..)
          rw [la_step_pop_cons hI hs, la_step_pop_cons hQm (by rw [h2, hs])]
          refine ⟨?_, fun k' => ?_, fun i hi => ?_⟩
          · simp only [la_cpc]
            rw [la_pad_getD _ _ ha]
          all_goals grind

theorem la_iter_corr (hσ : Function.Injective σ)
    (hQ : ∀ m < P.length, Q.getD (B * m + j) .halt = la_relI B j X T P.length σ (P.getD m .halt))
    (hP : la_PushLt T P) {S₀ : ℕ → List ℕ} {c C : Cfg} (hc : la_Corr B j X P.length σ S₀ c C)
    (hT : la_SymLt T c) :
    ∀ n, (∀ n' < n, ∃ m, ((step P)^[n'] c).pc = some m ∧ m < P.length) →
      la_Corr B j X P.length σ S₀ ((step P)^[n] c) ((step Q)^[n] C)
  | 0, _ => hc
  | n + 1, hin => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      obtain ⟨m, hm, hml⟩ := hin n (Nat.lt_succ_self n)
      exact la_step_corr hσ hQ (la_iter_corr hσ hQ hP hc hT n fun n' h => hin n' (by omega))
        hm hml (la_symLt_iter hP hT n)

theorem la_block (hσ : Function.Injective σ) (hP0 : 0 < P.length)
    (hQ : ∀ m < P.length, Q.getD (B * m + j) .halt = la_relI B j X T P.length σ (P.getD m .halt))
    (hP : la_PushLt T P) {e : List ℕ} (he : ∀ a ∈ e, a < T) {f : ℕ}
    (hf : (runFor P e f).pc = none) {S : ℕ → List ℕ} (hS : ∀ k, S (σ k) = (init e).stk k) :
    ∃ t ≤ f, ((step Q)^[t] ⟨some j, S⟩).pc = some X ∧
      (∀ k, ((step Q)^[t] ⟨some j, S⟩).stk (σ k) = (runFor P e f).stk k) ∧
      (∀ i, (∀ k, σ k ≠ i) → ((step Q)^[t] ⟨some j, S⟩).stk i = S i) ∧
      la_SymLt T (runFor P e f) := by
  classical
  have hc0 : la_SymLt T (init e) := by
    intro k a ha
    simp only [init] at ha
    simp_all
  have hC0 : la_Corr B j X P.length σ S (init e) ⟨some j, S⟩ := by
    refine ⟨?_, fun k => hS k, fun i _ => rfl⟩
    simp [init, la_cpc, la_rl, hP0]
  have hex : ∃ n, ¬ ∃ m, (runFor P e n).pc = some m ∧ m < P.length :=
    ⟨f, by simp [hf]⟩
  have htf : Nat.find hex ≤ f := Nat.find_min' hex (by simp [hf])
  have hin : ∀ n' < Nat.find hex, ∃ m, ((step P)^[n'] (init e)).pc = some m ∧ m < P.length := by
    intro n' hn'
    have h := Nat.find_min hex hn'
    simp only [not_not] at h
    exact h
  have hcorr := la_iter_corr hσ hQ hP hC0 hc0 (Nat.find hex) hin
  have hdone := Nat.find_spec hex
  have hstk : (runFor P e (Nat.find hex)).stk = (runFor P e f).stk := by
    cases hpc : (runFor P e (Nat.find hex)).pc with
    | none => rw [runFor_halted P e hpc f htf]
    | some m =>
        have hm : P.length ≤ m := by
          by_contra h
          exact hdone ⟨m, hpc, by omega⟩
        have h1 : runFor P e (Nat.find hex + 1) = ⟨none, (runFor P e (Nat.find hex)).stk⟩ := by
          rw [runFor_succ]
          exact la_step_out hpc hm
        have hlt : Nat.find hex + 1 ≤ f := by grind
        have h2 : (runFor P e (Nat.find hex + 1)).pc = none := by rw [h1]
        rw [runFor_halted P e h2 f hlt, h1]
  refine ⟨Nat.find hex, htf, ?_, ?_, ?_, la_symLt_iter hP hc0 f⟩
  · rw [hcorr.1]
    cases hpc : ((step P)^[Nat.find hex] (init e)).pc with
    | none => rfl
    | some m =>
        have hm : P.length ≤ m := by
          by_contra h
          exact hdone ⟨m, hpc, by omega⟩
        simp [la_cpc, la_rl, show ¬ m < P.length by omega]
  · intro k
    exact (hcorr.2.1 k).trans (congrFun hstk k)
  · exact hcorr.2.2

end Sim

def la_hd (hs : List ((ℕ × ℕ) × (ℕ × ℕ))) (i : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  hs.getD i ((0, 0), (0, 0))

def la_gat (B j X src : ℕ) (tbl : List ℕ) (hs : List ((ℕ × ℕ) × (ℕ × ℕ))) : ℕ → Instr
  | 0 => .pop src X (tbl.map fun i => B * (2 * i + 1) + j)
  | m + 1 =>
      if m % 2 = 0 then .push (la_hd hs (m / 2)).1.1 (la_hd hs (m / 2)).1.2 (B * (m + 2) + j)
      else .push (la_hd hs (m / 2)).2.1 (la_hd hs (m / 2)).2.2 j

def la_glue (B j X src : ℕ) (tbl : List ℕ) (hs : List ((ℕ × ℕ) × (ℕ × ℕ))) : Prog :=
  (List.range (2 * hs.length + 1)).map (la_gat B j X src tbl hs)

theorem la_glue_length (B j X src : ℕ) (tbl : List ℕ) (hs : List ((ℕ × ℕ) × (ℕ × ℕ))) :
    (la_glue B j X src tbl hs).length = 2 * hs.length + 1 := by
  simp [la_glue]

theorem la_glue_getD (B j X src : ℕ) (tbl : List ℕ) (hs : List ((ℕ × ℕ) × (ℕ × ℕ))) {m : ℕ}
    (hm : m < 2 * hs.length + 1) :
    (la_glue B j X src tbl hs).getD m .halt = la_gat B j X src tbl hs m := by
  unfold la_glue
  simp_all

theorem la_gat_one (B j X src : ℕ) (tbl : List ℕ) (hs : List ((ℕ × ℕ) × (ℕ × ℕ))) (i : ℕ) :
    la_gat B j X src tbl hs (2 * i + 1) =
      .push (la_hd hs i).1.1 (la_hd hs i).1.2 (B * (2 * i + 2) + j) := by
  have h1 : 2 * i % 2 = 0 := by omega
  have h2 : 2 * i / 2 = i := by omega
  simp only [la_gat, h1, h2, if_true]

theorem la_gat_two (B j X src : ℕ) (tbl : List ℕ) (hs : List ((ℕ × ℕ) × (ℕ × ℕ))) (i : ℕ) :
    la_gat B j X src tbl hs (2 * i + 2) = .push (la_hd hs i).2.1 (la_hd hs i).2.2 j := by
  have h1 : (2 * i + 1) % 2 = 1 := by omega
  have h2 : (2 * i + 1) / 2 = i := by omega
  show la_gat B j X src tbl hs (2 * i + 1 + 1) = _
  simp only [la_gat, h1, h2, one_ne_zero, if_false]

def la_pushes (tbl : List ℕ) (hs : List ((ℕ × ℕ) × (ℕ × ℕ))) (l : List ℕ) : List (ℕ × ℕ) :=
  l.flatMap fun a => [(la_hd hs (tbl.getD a 0)).1, (la_hd hs (tbl.getD a 0)).2]

def la_vals (d : ℕ) (ps : List (ℕ × ℕ)) : List ℕ :=
  ps.filterMap fun p => if p.1 = d then some p.2 else none

def la_res (src : ℕ) (ps : List (ℕ × ℕ)) (S : ℕ → List ℕ) : ℕ → List ℕ :=
  fun d => if d = src then [] else (la_vals d ps).reverse ++ S d

def la_upd2 (S : ℕ → List ℕ) (p q : ℕ × ℕ) : ℕ → List ℕ :=
  Function.update (Function.update S p.1 (p.2 :: S p.1)) q.1
    (q.2 :: Function.update S p.1 (p.2 :: S p.1) q.1)

theorem la_upd2_apply (S : ℕ → List ℕ) (p q : ℕ × ℕ) (d : ℕ) :
    la_upd2 S p q d =
      ((if q.1 = d then [q.2] else []) ++ (if p.1 = d then [p.2] else [])) ++ S d := by
  unfold la_upd2
  grind

theorem la_vals_append (d : ℕ) (ps qs : List (ℕ × ℕ)) :
    la_vals d (ps ++ qs) = la_vals d ps ++ la_vals d qs := by
  simp [la_vals, List.filterMap_append]

theorem la_vals_pair_rev (d : ℕ) (p q : ℕ × ℕ) :
    (la_vals d [p, q]).reverse =
      (if q.1 = d then [q.2] else []) ++ (if p.1 = d then [p.2] else []) := by
  unfold la_vals
  by_cases hp : p.1 = d <;> by_cases hq : q.1 = d <;> simp [hp, hq]

theorem la_pushes_cons (tbl : List ℕ) (hs : List ((ℕ × ℕ) × (ℕ × ℕ))) (a : ℕ) (l : List ℕ) :
    la_pushes tbl hs (a :: l) =
      [(la_hd hs (tbl.getD a 0)).1, (la_hd hs (tbl.getD a 0)).2] ++ la_pushes tbl hs l := by rfl

theorem la_xfer {Q : Prog} {B j X src : ℕ} {tbl : List ℕ} {hs : List ((ℕ × ℕ) × (ℕ × ℕ))}
    (hQ : ∀ m < 2 * hs.length + 1, Q.getD (B * m + j) .halt = la_gat B j X src tbl hs m)
    (hsrc : ∀ i < hs.length, (la_hd hs i).1.1 ≠ src ∧ (la_hd hs i).2.1 ≠ src) :
    ∀ (l : List ℕ) (S : ℕ → List ℕ), S src = l →
      (∀ a ∈ l, a < tbl.length ∧ tbl.getD a 0 < hs.length) →
      (step Q)^[3 * l.length + 1] ⟨some j, S⟩ = ⟨some X, la_res src (la_pushes tbl hs l) S⟩ := by
  have h0 : Q.getD j .halt = .pop src X (tbl.map fun i => B * (2 * i + 1) + j) := by
    simpa [la_gat] using hQ 0 (by omega)
  intro l
  induction l with
  | nil =>
      intro S hS _
      show step Q ⟨some j, S⟩ = _
      rw [la_step_pop_nil h0 hS]
      congr 1
      funext d
      simp only [la_res, la_pushes, List.flatMap_nil, la_vals, List.filterMap_nil,
        List.reverse_nil, List.nil_append]
      simp_all
  | cons a l ih =>
      intro S hS hl
      obtain ⟨ha1, ha2⟩ := hl a (List.mem_cons_self ..)
      obtain ⟨i, hi⟩ : ∃ i, tbl.getD a 0 = i := ⟨_, rfl⟩
      rw [hi] at ha2
      have hsi := hsrc i ha2
      have hal : a < (tbl.map fun i => B * (2 * i + 1) + j).length := by simpa using ha1
      have e1 : (tbl.map fun i => B * (2 * i + 1) + j).getD a 0 = B * (2 * i + 1) + j := by simp_all
      have s1 : step Q ⟨some j, S⟩ = ⟨some (B * (2 * i + 1) + j), Function.update S src l⟩ := by
        rw [la_step_pop_cons h0 hS, e1]
      have g1 : Q.getD (B * (2 * i + 1) + j) .halt =
          .push (la_hd hs i).1.1 (la_hd hs i).1.2 (B * (2 * i + 2) + j) := by
        rw [hQ (2 * i + 1) (by omega), la_gat_one]
      have g2 : Q.getD (B * (2 * i + 2) + j) .halt =
          .push (la_hd hs i).2.1 (la_hd hs i).2.2 j := by
        rw [hQ (2 * i + 2) (by omega), la_gat_two]
      have s3 : (step Q)^[3] ⟨some j, S⟩ =
          ⟨some j, la_upd2 (Function.update S src l) (la_hd hs i).1 (la_hd hs i).2⟩ := by
        show step Q (step Q (step Q ⟨some j, S⟩)) = _
        rw [s1, la_step_push g1, la_step_push g2]
        rfl
      have hS3 : la_upd2 (Function.update S src l) (la_hd hs i).1 (la_hd hs i).2 src = l := by
        rw [la_upd2_apply, if_neg hsi.2, if_neg hsi.1, Function.update_self]
        rfl
      have e3 : 3 * (a :: l).length + 1 = (3 * l.length + 1) + 3 := by rfl
      rw [e3, Function.iterate_add_apply, s3,
        ih _ hS3 fun b hb => hl b (List.mem_cons_of_mem _ hb)]
      congr 1
      funext d
      simp only [la_res, la_pushes_cons, hi, la_vals_append, List.reverse_append,
        la_vals_pair_rev]
      by_cases hd : d = src
      · simp [hd]
      · simp only [hd, if_false, la_upd2_apply, Function.update_of_ne hd, List.append_assoc]

end B0001.Link
