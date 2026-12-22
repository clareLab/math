import B0001.Machine.Spec
import B0001.TM2.RegisterProg

noncomputable section

namespace B0001.Univ

open Turing B0001.TM2Block

def ur_inst : ℕ → List Bool → Instr × List Bool
  | 0, x => (.halt, x)
  | 1, x => (.jump (rNum x).1, (rNum x).2)
  | 2, x => (.push (rNum x).1 (rNum (rNum x).2).1 (rNum (rNum (rNum x).2).2).1,
      (rNum (rNum (rNum x).2).2).2)
  | 3, x => (.pop (rNum x).1 (rNum (rNum x).2).1 (rList (rNum (rNum x).2).2).1,
      (rList (rNum (rNum x).2).2).2)
  | _ + 4, x => (.halt, x)

theorem ur_rInstr_eq (r : List Bool) : rInstr r = ur_inst (rNum r).1 (rNum r).2 := by
  unfold rInstr
  rcases (rNum r).1 with _ | _ | _ | _ | n <;> rfl

theorem ur_rNum_u (j : ℕ) (w : List Bool) : rNum (u j ++ w) = ((rNum w).1 + j, (rNum w).2) := by
  induction j with
  | zero => simp
  | succ j ih => simp only [List.replicate_succ, List.cons_append, rNum, ih, Nat.add_assoc]

theorem ur_rNum_nt (w : List Bool) (hw : w.headD false = false) : rNum w = (0, w.drop 1) := by
  rcases w with _ | ⟨_ | _, r⟩ <;> simp_all [rNum]

theorem ur_rInstr_nt (j : ℕ) (w : List Bool) (hw : w.headD false = false) :
    rInstr (u j ++ w) = ur_inst j (w.drop 1) := by
  rw [ur_rInstr_eq, ur_rNum_u, ur_rNum_nt w hw, Nat.zero_add]

theorem ur_rInstr_u4 (w : List Bool) : rInstr (u 4 ++ w) = (.halt, (rNum w).2) := by
  rw [ur_rInstr_eq, ur_rNum_u]; rfl

theorem ur_u_true (j : ℕ) (r : List Bool) : u j ++ true :: r = u (j + 1) ++ r := by
  simp [List.replicate_succ']

theorem ur_hd (w : List Bool) : (∃ r, w = true :: r) ∨ w.headD false = false := by
  rcases w with _ | ⟨_ | _, r⟩
  · right; rfl
  · right; rfl
  · left; exact ⟨r, rfl⟩

def ur_skipN : ℕ → List Bool → List Bool
  | 0, w => w
  | m + 1, w => ur_skipN m (rInstr w).2

theorem ur_rInstr_nil : rInstr [] = (.halt, []) := by
  rw [ur_rInstr_eq]; rfl

theorem ur_skipN_nil : ∀ m, ur_skipN m [] = []
  | 0 => rfl
  | m + 1 => by simp only [ur_skipN, ur_rInstr_nil]; exact ur_skipN_nil m

theorem ur_instrAt : ∀ (n : ℕ) (p : List Bool), instrAt p n = (rInstr (ur_skipN n p)).1
  | 0, [] => by simp [instrAt, ofWord, ur_skipN, ur_rInstr_nil]
  | 0, b :: r => by
      simp only [instrAt, ofWord_ne _ (List.cons_ne_nil b r), ur_skipN, List.getD_cons_zero]
  | n + 1, [] => by
      simp only [ur_skipN, ur_rInstr_nil, ur_skipN_nil]
      simp [instrAt, ofWord]
  | n + 1, b :: r => by
      simp only [instrAt, ofWord_ne _ (List.cons_ne_nil b r), ur_skipN, List.getD_cons_succ]
      exact ur_instrAt n _

def ur_eS : List Bool → List Bool
  | true :: r => (rNum r).2
  | false :: r => false :: r
  | [] => []

def ur_eV : List Bool → ℕ
  | true :: r => (rNum r).1
  | false :: _ => 0
  | [] => 0

theorem ur_eS_fix (w : List Bool) (hw : w.headD false = false) (c : ℕ) : ur_eS^[c] w = w := by
  apply Function.iterate_fixed
  rcases w with _ | ⟨_ | _, r⟩ <;> simp_all [ur_eS]

theorem ur_tbl : ∀ (c : ℕ) (w : List Bool), (rList w).1.getD c 0 = ur_eV (ur_eS^[c] w)
  | c, [] => by rw [ur_eS_fix [] rfl]; simp [rList, ur_eV]
  | c, false :: r => by rw [ur_eS_fix (false :: r) rfl]; simp [rList, ur_eV]
  | 0, true :: r => by rw [rList]; simp [ur_eV]
  | c + 1, true :: r => by
      rw [rList, Function.iterate_succ_apply]
      simp only [List.getD_cons_succ, ur_eS]
      exact ur_tbl c _

theorem ur_pre {a b c p q : List Bool} (h1 : a = p ++ b) (h2 : b = q ++ c) :
    a = p ++ q ++ c := by
  rw [h1, h2, List.append_assoc]

theorem ur_eS_nt (w : List Bool) (hw : w.headD false = false) : ur_eS w = w := by
  rcases w with _ | ⟨_ | _, r⟩ <;> simp_all [ur_eS]

theorem ur_eV_nt (w : List Bool) (hw : w.headD false = false) : ur_eV w = 0 := by
  rcases w with _ | ⟨_ | _, r⟩ <;> simp_all [ur_eV]

section Gen

variable {K : Type} [DecidableEq K]

def ur_X (S : ∀ k, List (BΓ K k)) (D R : K) (w pre rr : List Bool) : ∀ k, List (BΓ K k) :=
  Function.update (Function.update S D w) R (pre.reverse ++ rr)

theorem ur_X_D {D R : K} (hDR : D ≠ R) {S : ∀ k, List (BΓ K k)} {w pre rr : List Bool} :
    ur_X S D R w pre rr D = w := by
  simp [ur_X, Function.update_of_ne hDR]

theorem ur_X_R {D R : K} {S : ∀ k, List (BΓ K k)} {w pre rr : List Bool} :
    ur_X S D R w pre rr R = pre.reverse ++ rr := by
  simp [ur_X]

theorem ur_X_ne {D R k : K} (hkD : k ≠ D) (hkR : k ≠ R) {S : ∀ k, List (BΓ K k)}
    {w pre rr : List Bool} : ur_X S D R w pre rr k = S k := by
  simp [ur_X, Function.update_of_ne hkD, Function.update_of_ne hkR]

theorem ur_X_X {D R : K} (hDR : D ≠ R) (S : ∀ k, List (BΓ K k)) (w1 w2 p1 p2 rr : List Bool) :
    ur_X (ur_X S D R w1 p1 rr) D R w2 p2 (p1.reverse ++ rr) = ur_X S D R w2 (p1 ++ p2) rr := by
  simp only [ur_X]
  stk_eq

theorem ur_X_upd {D R T : K} (hTD : T ≠ D) (hTR : T ≠ R) (S : ∀ k, List (BΓ K k))
    (x w pre rr : List Bool) :
    ur_X (Function.update S T x) D R w pre rr = Function.update (ur_X S D R w pre rr) T x := by
  simp only [ur_X]
  stk_eq

theorem ur_X_self {D R : K} (S : ∀ k, List (BΓ K k)) (w rr : List Bool) (hD : S D = w)
    (hR : S R = rr) : ur_X S D R w [] rr = S := by
  simp only [ur_X]
  stk_eq

abbrev ur_nop : Block K (Option Bool) := blk (.load (fun _ => none) .halt)

theorem ur_runs_nop (v : Option Bool) (S : ∀ k, List (BΓ K k)) :
    RunsLe (ur_nop (K := K)) v S none S 1 := RunsLe.blk rfl

abbrev ur_br (s : TM2.Stmt (BΓ K) Bool (Option Bool)) (G₀ G₁ : Block K (Option Bool)) :
    Block K (Option Bool) where
  L := Unit ⊕ G₀.L ⊕ G₁.L
  start := .inl ()
  code
    | .inl _ => relab (fun b => cond b (.inr (.inr G₁.start)) (.inr (.inl G₀.start))) .halt s
    | .inr (.inl l) => relab (fun l => .inr (.inl l)) .halt (G₀.code l)
    | .inr (.inr l) => relab (fun l => .inr (.inr l)) .halt (G₁.code l)

theorem ur_brT {s : TM2.Stmt (BΓ K) Bool (Option Bool)} {G₀ G₁ : Block K (Option Bool)}
    {v v₁ v' : Option Bool} {S S₁ S' : ∀ k, List (BΓ K k)} {B : ℕ}
    (hs : TM2.stepAux s v S = (⟨some true, v₁, S₁⟩ : TM2.Cfg (BΓ K) Bool (Option Bool)))
    (h : RunsLe G₁ v₁ S₁ v' S' B) : RunsLe (ur_br s G₀ G₁) v S v' S' (B + 1) := by
  obtain ⟨t, ht, hr⟩ := h
  refine ⟨t + 1, by omega, ?_⟩
  unfold Runs at *
  rw [Function.iterate_succ_apply]
  have e1 : flip bind (TM2.step (ur_br s G₀ G₁).code)
      (some ⟨some (ur_br s G₀ G₁).start, v, S⟩) =
      some (embCfg (fun l => (Sum.inr (Sum.inr l) : (ur_br s G₀ G₁).L))
        ⟨some G₁.start, v₁, S₁⟩) := by
    show some (TM2.stepAux (relab _ _ s) v S) = _
    rw [stepAux_relab, hs]; rfl
  rw [e1, iter_emb (F := G₁) (fun l => (Sum.inr (Sum.inr l) : (ur_br s G₀ G₁).L))
    (ur_br s G₀ G₁).code (fun _ => rfl) t, hr]
  rfl

theorem ur_brF {s : TM2.Stmt (BΓ K) Bool (Option Bool)} {G₀ G₁ : Block K (Option Bool)}
    {v v₁ v' : Option Bool} {S S₁ S' : ∀ k, List (BΓ K k)} {B : ℕ}
    (hs : TM2.stepAux s v S = (⟨some false, v₁, S₁⟩ : TM2.Cfg (BΓ K) Bool (Option Bool)))
    (h : RunsLe G₀ v₁ S₁ v' S' B) : RunsLe (ur_br s G₀ G₁) v S v' S' (B + 1) := by
  obtain ⟨t, ht, hr⟩ := h
  refine ⟨t + 1, by omega, ?_⟩
  unfold Runs at *
  rw [Function.iterate_succ_apply]
  have e1 : flip bind (TM2.step (ur_br s G₀ G₁).code)
      (some ⟨some (ur_br s G₀ G₁).start, v, S⟩) =
      some (embCfg (fun l => (Sum.inr (Sum.inl l) : (ur_br s G₀ G₁).L))
        ⟨some G₀.start, v₁, S₁⟩) := by
    show some (TM2.stepAux (relab _ _ s) v S) = _
    rw [stepAux_relab, hs]; rfl
  rw [e1, iter_emb (F := G₀) (fun l => (Sum.inr (Sum.inl l) : (ur_br s G₀ G₁).L))
    (ur_br s G₀ G₁).code (fun _ => rfl) t, hr]
  rfl

abbrev ur_bitS (D R : K) : TM2.Stmt (BΓ K) Bool (Option Bool) :=
  .pop D (fun _ o => o)
    (.branch (fun o => o.getD false)
      (.push R (fun _ => true) (.load (fun _ => none) (.goto fun _ => true)))
      (.branch (fun o => o.isSome)
        (.push R (fun _ => false) (.load (fun _ => none) (.goto fun _ => false)))
        (.load (fun _ => none) (.goto fun _ => false))))

theorem ur_bit_t {D R : K} (hDR : D ≠ R) {G₀ G₁ : Block K (Option Bool)} (r : List Bool)
    (v : Option Bool) (S : ∀ k, List (BΓ K k)) (rr : List Bool) (h : S D = true :: r)
    (hR : S R = rr) {v' : Option Bool} {S' : ∀ k, List (BΓ K k)} {B : ℕ}
    (hG : RunsLe G₁ none (ur_X S D R r [true] rr) v' S' B) :
    RunsLe (ur_br (ur_bitS D R) G₀ G₁) v S v' S' (B + 1) :=
  ur_brT (by simp [ur_X, TM2.stepAux, h, Function.update_of_ne hDR.symm, hR]) hG

theorem ur_bit_nt {D R : K} (hDR : D ≠ R) {G₀ G₁ : Block K (Option Bool)} (w : List Bool)
    (hw : w.headD false = false) (v : Option Bool) (S : ∀ k, List (BΓ K k)) (rr : List Bool)
    (h : S D = w) (hR : S R = rr) {v' : Option Bool} {S' : ∀ k, List (BΓ K k)} {B : ℕ}
    (hG : RunsLe G₀ none (ur_X S D R (w.drop 1) (w.take 1) rr) v' S' B) :
    RunsLe (ur_br (ur_bitS D R) G₀ G₁) v S v' S' (B + 1) := by
  rcases w with _ | ⟨_ | _, r⟩
  · have e : ur_X S D R (([] : List Bool).drop 1) (([] : List Bool).take 1) rr =
        Function.update S D [] := by
      simp only [ur_X]
      stk_eq
    rw [e] at hG
    exact ur_brF (by simp [TM2.stepAux, h]) hG
  · exact ur_brF (by simp [ur_X, TM2.stepAux, h, Function.update_of_ne hDR.symm, hR]) hG
  · simp at hw

abbrev ur_numT (D R T : K) : TM2.Stmt (BΓ K) Unit (Option Bool) :=
  .pop D (fun _ o => o)
    (.branch (fun o => o.getD false)
      (.push R (fun _ => true) (.push T (fun _ => true)
        (.load (fun _ => none) (.goto fun _ => ()))))
      (.branch (fun o => o.isSome)
        (.push R (fun _ => false) (.load (fun _ => none) .halt))
        (.load (fun _ => none) .halt)))

abbrev ur_num (D R T : K) : Block K (Option Bool) := loop (ur_numT D R T) ur_nop

theorem ur_runs_num {D R T : K} (hDR : D ≠ R) (hDT : D ≠ T) (hRT : R ≠ T) :
    ∀ (w : List Bool) (v : Option Bool) (S : ∀ k, List (BΓ K k)) (rr tt : List Bool),
    S D = w → S R = rr → S T = tt →
    ∃ pre, w = pre ++ (rNum w).2 ∧
      RunsLe (ur_num D R T) v S none
        (Function.update (ur_X S D R (rNum w).2 pre rr) T (u (rNum w).1 ++ tt))
        (2 * pre.length + 1)
  | [], v, S, rr, tt, hD, hR, hT => by
      refine ⟨[], rfl, ?_⟩
      have e : TM2.stepAux (ur_numT D R T) v S = ⟨none, none, Function.update S D []⟩ := by
        simp [TM2.stepAux, hD]
      refine ((RunsLe.exit (body := ur_nop) e).stk ?_).mono (by simp)
      simp only [ur_X, rNum]
      stk_eq
  | false :: r, v, S, rr, tt, hD, hR, hT => by
      refine ⟨[false], rfl, ?_⟩
      have e : TM2.stepAux (ur_numT D R T) v S =
          ⟨none, none, Function.update (Function.update S D r) R (false :: rr)⟩ := by
        simp [TM2.stepAux, hD, Function.update_of_ne hDR.symm, hR]
      refine ((RunsLe.exit (body := ur_nop) e).stk ?_).mono (by simp)
      simp only [ur_X, rNum]
      stk_eq
  | true :: r, v, S, rr, tt, hD, hR, hT => by
      have e : TM2.stepAux (ur_numT D R T) v S =
          ⟨some (), none, Function.update (ur_X S D R r [true] rr) T (true :: tt)⟩ := by
        simp [ur_X, TM2.stepAux, hD, Function.update_of_ne hDR.symm,
          Function.update_of_ne hDT.symm, Function.update_of_ne hRT.symm, hR, hT]
      obtain ⟨pre, hpre, ih⟩ := ur_runs_num hDR hDT hRT r none
        (Function.update (ur_X S D R r [true] rr) T (true :: tt)) ([true].reverse ++ rr)
        (true :: tt) (by rw [Function.update_of_ne hDT, ur_X_D hDR])
        (by rw [Function.update_of_ne hRT, ur_X_R]) (by rw [Function.update_self])
      refine ⟨[true] ++ pre, ?_, ?_⟩
      · rw [show (rNum (true :: r)).2 = (rNum r).2 from rfl, List.append_assoc, ← hpre]; rfl
      · rw [ur_X_upd hDT.symm hRT.symm, Function.update_idem, ur_X_X hDR, ur_u_true] at ih
        exact (RunsLe.iter e (ur_runs_nop _ _) ih).mono
          (by simp only [List.length_append, List.length_singleton]; omega)

abbrev ur_skT (D R : K) : TM2.Stmt (BΓ K) Unit (Option Bool) :=
  .pop D (fun _ o => o)
    (.branch (fun o => o.getD false)
      (.push R (fun _ => true) (.load (fun _ => none) (.goto fun _ => ())))
      (.branch (fun o => o.isSome)
        (.push R (fun _ => false) (.load (fun _ => none) .halt))
        (.load (fun _ => none) .halt)))

abbrev ur_sk (D R : K) : Block K (Option Bool) := loop (ur_skT D R) ur_nop

theorem ur_runs_sk {D R : K} (hDR : D ≠ R) :
    ∀ (w : List Bool) (v : Option Bool) (S : ∀ k, List (BΓ K k)) (rr : List Bool),
    S D = w → S R = rr →
    ∃ pre, w = pre ++ (rNum w).2 ∧
      RunsLe (ur_sk D R) v S none (ur_X S D R (rNum w).2 pre rr) (2 * pre.length + 1)
  | [], v, S, rr, hD, hR => by
      refine ⟨[], rfl, ?_⟩
      have e : TM2.stepAux (ur_skT D R) v S = ⟨none, none, Function.update S D []⟩ := by
        simp [TM2.stepAux, hD]
      refine ((RunsLe.exit (body := ur_nop) e).stk ?_).mono (by simp)
      simp only [ur_X, rNum]
      stk_eq
  | false :: r, v, S, rr, hD, hR => by
      refine ⟨[false], rfl, ?_⟩
      have e : TM2.stepAux (ur_skT D R) v S =
          ⟨none, none, Function.update (Function.update S D r) R (false :: rr)⟩ := by
        simp [TM2.stepAux, hD, Function.update_of_ne hDR.symm, hR]
      refine ((RunsLe.exit (body := ur_nop) e).stk ?_).mono (by simp)
      simp only [ur_X, rNum]
      stk_eq
  | true :: r, v, S, rr, hD, hR => by
      have e : TM2.stepAux (ur_skT D R) v S = ⟨some (), none, ur_X S D R r [true] rr⟩ := by
        simp [ur_X, TM2.stepAux, hD, Function.update_of_ne hDR.symm, hR]
      obtain ⟨pre, hpre, ih⟩ := ur_runs_sk hDR r none (ur_X S D R r [true] rr)
        ([true].reverse ++ rr) (ur_X_D hDR) ur_X_R
      refine ⟨[true] ++ pre, ?_, ?_⟩
      · rw [show (rNum (true :: r)).2 = (rNum r).2 from rfl, List.append_assoc, ← hpre]; rfl
      · rw [ur_X_X hDR] at ih
        exact (RunsLe.iter e (ur_runs_nop _ _) ih).mono
          (by simp only [List.length_append, List.length_singleton]; omega)

abbrev ur_lst (D R : K) : Block K (Option Bool) := loop (ur_skT D R) (ur_sk D R)

theorem ur_runs_lst {D R : K} (hDR : D ≠ R) (w : List Bool) :
    ∀ (v : Option Bool) (S : ∀ k, List (BΓ K k)) (rr : List Bool), S D = w → S R = rr →
    ∃ pre, w = pre ++ (rList w).2 ∧
      RunsLe (ur_lst D R) v S none (ur_X S D R (rList w).2 pre rr) (2 * pre.length + 1) := by
  induction w using rList.induct with
  | case1 =>
      intro v S rr hD hR
      refine ⟨[], by simp [rList], ?_⟩
      have e : TM2.stepAux (ur_skT D R) v S = ⟨none, none, Function.update S D []⟩ := by
        simp [TM2.stepAux, hD]
      refine ((RunsLe.exit (body := ur_sk D R) e).stk ?_).mono (by simp)
      simp only [ur_X, rList]
      stk_eq
  | case2 r =>
      intro v S rr hD hR
      refine ⟨[false], by simp [rList], ?_⟩
      have e : TM2.stepAux (ur_skT D R) v S =
          ⟨none, none, Function.update (Function.update S D r) R (false :: rr)⟩ := by
        simp [TM2.stepAux, hD, Function.update_of_ne hDR.symm, hR]
      refine ((RunsLe.exit (body := ur_sk D R) e).stk ?_).mono (by simp)
      simp only [ur_X, rList]
      stk_eq
  | case3 r ih =>
      intro v S rr hD hR
      have e : TM2.stepAux (ur_skT D R) v S = ⟨some (), none, ur_X S D R r [true] rr⟩ := by
        simp [ur_X, TM2.stepAux, hD, Function.update_of_ne hDR.symm, hR]
      have er : (rList (true :: r)).2 = (rList (rNum r).2).2 := by rw [rList]
      obtain ⟨p1, hp1, h1⟩ := ur_runs_sk hDR r none (ur_X S D R r [true] rr)
        ([true].reverse ++ rr) (ur_X_D hDR) ur_X_R
      rw [ur_X_X hDR] at h1
      obtain ⟨p2, hp2, h2⟩ := ih none (ur_X S D R (rNum r).2 ([true] ++ p1) rr)
        (([true] ++ p1).reverse ++ rr) (ur_X_D hDR) ur_X_R
      rw [ur_X_X hDR] at h2
      refine ⟨[true] ++ p1 ++ p2, ?_, ?_⟩
      · rw [er]; exact ur_pre (ur_pre (rfl : true :: r = [true] ++ r) hp1) hp2
      · rw [er]
        exact (RunsLe.iter e h1 h2).mono
          (by simp only [List.length_append, List.length_singleton]; omega)

abbrev ur_qS (D R : K) : TM2.Stmt (BΓ K) Bool (Option Bool) :=
  .peek D (fun _ o => o)
    (.branch (fun o => o.getD false)
      (.pop D (fun _ _ => none) (.push R (fun _ => true) (.goto fun _ => true)))
      (.load (fun _ => none) (.goto fun _ => false)))

theorem ur_qS_t {D R : K} (hDR : D ≠ R) (v : Option Bool) (S : ∀ k, List (BΓ K k))
    (r rr : List Bool) (hD : S D = true :: r) (hR : S R = rr) :
    TM2.stepAux (ur_qS D R) v S = ⟨some true, none, ur_X S D R r [true] rr⟩ := by
  simp [ur_X, TM2.stepAux, hD, Function.update_of_ne hDR.symm, hR]

theorem ur_qS_nt {D R : K} (v : Option Bool) (S : ∀ k, List (BΓ K k)) (w : List Bool)
    (hD : S D = w) (hw : w.headD false = false) :
    TM2.stepAux (ur_qS D R) v S = ⟨some false, none, S⟩ := by
  rcases w with _ | ⟨_ | _, r⟩ <;> simp_all [TM2.stepAux]

abbrev ur_skE (D R : K) : Block K (Option Bool) := ur_br (ur_qS D R) ur_nop (ur_sk D R)

theorem ur_runs_skE {D R : K} (hDR : D ≠ R) (w : List Bool) (v : Option Bool)
    (S : ∀ k, List (BΓ K k)) (rr : List Bool) (hD : S D = w) (hR : S R = rr) :
    ∃ pre, w = pre ++ ur_eS w ∧
      RunsLe (ur_skE D R) v S none (ur_X S D R (ur_eS w) pre rr) (2 * pre.length + 2) := by
  rcases ur_hd w with ⟨r, rfl⟩ | hw
  · obtain ⟨p, hp, h⟩ := ur_runs_sk hDR r none (ur_X S D R r [true] rr) ([true].reverse ++ rr)
      (ur_X_D hDR) ur_X_R
    rw [ur_X_X hDR] at h
    refine ⟨[true] ++ p, ?_, ?_⟩
    · show true :: r = [true] ++ p ++ (rNum r).2
      rw [List.append_assoc, ← hp]; rfl
    · exact (ur_brT (ur_qS_t hDR v S r rr hD hR) h).mono
        (by simp only [List.length_append, List.length_singleton]; omega)
  · refine ⟨[], by rw [ur_eS_nt w hw]; rfl, ?_⟩
    rw [ur_eS_nt w hw, ur_X_self S w rr hD hR]
    exact (ur_brF (ur_qS_nt v S w hD hw) (ur_runs_nop none S)).mono (by simp)

abbrev ur_rdE (D R T : K) : Block K (Option Bool) := ur_br (ur_qS D R) ur_nop (ur_num D R T)

theorem ur_runs_rdE {D R T : K} (hDR : D ≠ R) (hDT : D ≠ T) (hRT : R ≠ T) (w : List Bool)
    (v : Option Bool) (S : ∀ k, List (BΓ K k)) (rr tt : List Bool) (hD : S D = w)
    (hR : S R = rr) (hT : S T = tt) :
    ∃ pre w', w = pre ++ w' ∧
      RunsLe (ur_rdE D R T) v S none
        (Function.update (ur_X S D R w' pre rr) T (u (ur_eV w) ++ tt)) (2 * pre.length + 2) := by
  rcases ur_hd w with ⟨r, rfl⟩ | hw
  · obtain ⟨p, hp, h⟩ := ur_runs_num hDR hDT hRT r none (ur_X S D R r [true] rr)
      ([true].reverse ++ rr) tt (ur_X_D hDR) ur_X_R (by rw [ur_X_ne hDT.symm hRT.symm, hT])
    rw [ur_X_X hDR] at h
    refine ⟨[true] ++ p, (rNum r).2, by rw [List.append_assoc, ← hp]; rfl, ?_⟩
    exact (ur_brT (ur_qS_t hDR v S r rr hD hR) h).mono
      (by simp only [List.length_append, List.length_singleton]; omega)
  · refine ⟨[], w, rfl, ?_⟩
    rw [ur_eV_nt w hw, ur_X_self S w rr hD hR]
    have e : Function.update S T (u 0 ++ tt) = S := by
      rw [← hT]; simp
    rw [e]
    exact (ur_brF (ur_qS_nt v S w hD hw) (ur_runs_nop none S)).mono (by simp)

abbrev ur_twL (D R V C : K) : Block K (Option Bool) :=
  loop (popTest V) (seq (blk (push1 C)) (ur_skE D R))

theorem ur_runs_twL {D R V C : K} (hDR : D ≠ R) (hDV : D ≠ V) (hDC : D ≠ C) (hRV : R ≠ V)
    (hRC : R ≠ C) (hVC : V ≠ C) :
    ∀ (c : ℕ) (w : List Bool) (v : Option Bool) (S : ∀ k, List (BΓ K k)) (rr cc : List Bool),
    S D = w → S R = rr → S V = u c → S C = cc →
    ∃ pre, w = pre ++ ur_eS^[c] w ∧
      RunsLe (ur_twL D R V C) v S none
        (Function.update (Function.update (ur_X S D R (ur_eS^[c] w) pre rr) V []) C (u c ++ cc))
        (2 * pre.length + 4 * c + 1)
  | 0, w, v, S, rr, cc, hD, hR, hV, hC => by
      refine ⟨[], rfl, ?_⟩
      have e : Function.update (Function.update (ur_X S D R (ur_eS^[0] w) [] rr) V []) C
          (u 0 ++ cc) = S := by
        simp only [ur_X, Function.iterate_zero_apply]
        stk_eq
      rw [e]
      exact (RunsLe.exit (popTest_none V v S hV)).mono (by simp)
  | c + 1, w, v, S, rr, cc, hD, hR, hV, hC => by
      obtain ⟨S1, hS1⟩ : ∃ S1, S1 = Function.update (Function.update S V (u c)) C (true :: cc) :=
        ⟨_, rfl⟩
      have h1 := popTest_some V v S true (u c) (by simpa [List.replicate_succ] using hV)
      have h2 : TM2.stepAux (push1 C) (some true) (Function.update S V (u c)) =
          ⟨none, none, S1⟩ := by
        rw [stepAux_push1, Function.update_of_ne hVC.symm, hC, hS1]
      obtain ⟨p1, hp1, r1⟩ := ur_runs_skE hDR w none S1 rr
        (by rw [hS1, Function.update_of_ne hDC, Function.update_of_ne hDV, hD])
        (by rw [hS1, Function.update_of_ne hRC, Function.update_of_ne hRV, hR])
      obtain ⟨p2, hp2, r2⟩ := ur_runs_twL hDR hDV hDC hRV hRC hVC c (ur_eS w) none
        (ur_X S1 D R (ur_eS w) p1 rr) (p1.reverse ++ rr) (true :: cc) (ur_X_D hDR) ur_X_R
        (by rw [ur_X_ne hDV.symm hRV.symm, hS1, Function.update_of_ne hVC, Function.update_self])
        (by rw [ur_X_ne hDC.symm hRC.symm, hS1, Function.update_self])
      rw [ur_X_X hDR] at r2
      refine ⟨p1 ++ p2, by rw [Function.iterate_succ_apply]; exact ur_pre hp1 hp2, ?_⟩
      refine ((RunsLe.iter h1 ((RunsLe.blk h2).seq r1) r2).stk ?_).mono
        (by simp only [List.length_append]; omega)
      clear hp1 hp2 r1 r2 h1 h2
      rw [Function.iterate_succ_apply, ur_u_true]
      subst hS1
      simp only [ur_X]
      stk_eq

abbrev ur_tw (D R V C T : K) : Block K (Option Bool) :=
  seq (ur_twL D R V C) (seq (ur_rdE D R T) (mv C V))

theorem ur_runs_tw {D R V C T : K} (hDR : D ≠ R) (hDV : D ≠ V) (hDC : D ≠ C) (hDT : D ≠ T)
    (hRV : R ≠ V) (hRC : R ≠ C) (hRT : R ≠ T) (hVC : V ≠ C) (hVT : V ≠ T) (hCT : C ≠ T)
    (c : ℕ) (w : List Bool) (v : Option Bool) (S : ∀ k, List (BΓ K k)) (rr tt : List Bool)
    (hD : S D = w) (hR : S R = rr) (hV : S V = u c) (hC : S C = []) (hT : S T = tt) :
    ∃ pre w', w = pre ++ w' ∧
      RunsLe (ur_tw D R V C T) v S none
        (Function.update (ur_X S D R w' pre rr) T (u ((rList w).1.getD c 0) ++ tt))
        (2 * pre.length + 6 * c + 4) := by
  obtain ⟨p1, hp1, r1⟩ := ur_runs_twL hDR hDV hDC hRV hRC hVC c w v S rr [] hD hR hV hC
  obtain ⟨S1, hS1⟩ : ∃ S1, S1 = Function.update (Function.update S V []) C (u c) := ⟨_, rfl⟩
  have e1 : Function.update (Function.update (ur_X S D R (ur_eS^[c] w) p1 rr) V []) C
      (u c ++ []) = ur_X S1 D R (ur_eS^[c] w) p1 rr := by
    rw [hS1, ur_X_upd hDC.symm hRC.symm, ur_X_upd hDV.symm hRV.symm, List.append_nil]
  rw [e1] at r1
  obtain ⟨p2, w', hp2, r2⟩ := ur_runs_rdE hDR hDT hRT (ur_eS^[c] w) none
    (ur_X S1 D R (ur_eS^[c] w) p1 rr) (p1.reverse ++ rr) tt (ur_X_D hDR) ur_X_R
    (by rw [ur_X_ne hDT.symm hRT.symm, hS1, Function.update_of_ne hCT.symm,
      Function.update_of_ne hVT.symm, hT])
  rw [ur_X_X hDR] at r2
  obtain ⟨S2, hS2⟩ : ∃ S2, S2 = Function.update (ur_X S1 D R w' (p1 ++ p2) rr) T
      (u (ur_eV (ur_eS^[c] w)) ++ tt) := ⟨_, rfl⟩
  rw [← hS2] at r2
  have r3 := runs_mv (a := C) (b := V) hVC.symm c none S2
    (by rw [hS2, Function.update_of_ne hCT, ur_X_ne hDC.symm hRC.symm, hS1, Function.update_self])
  have hS2V : S2 V = [] := by
    rw [hS2, Function.update_of_ne hVT, ur_X_ne hDV.symm hRV.symm, hS1,
      Function.update_of_ne hVC, Function.update_self]
  rw [hS2V, List.append_nil] at r3
  refine ⟨p1 ++ p2, w', ur_pre hp1 hp2, ?_⟩
  refine ((r1.seq (r2.seq r3)).stk ?_).mono (by simp only [List.length_append]; omega)
  clear hp1 hp2 r1 r2 r3 e1 hS2V
  rw [ur_tbl]
  subst hS2
  subst hS1
  simp only [ur_X]
  stk_eq

theorem ur_skX {D R : K} (hDR : D ≠ R) (S : ∀ k, List (BΓ K k)) (x P rr : List Bool)
    (v : Option Bool) :
    ∃ p, x = p ++ (rNum x).2 ∧
      RunsLe (ur_sk D R) v (ur_X S D R x P rr) none (ur_X S D R (rNum x).2 (P ++ p) rr)
        (2 * p.length + 1) := by
  obtain ⟨p, hp, h⟩ := ur_runs_sk hDR x v (ur_X S D R x P rr) (P.reverse ++ rr)
    (ur_X_D hDR) ur_X_R
  rw [ur_X_X hDR] at h
  exact ⟨p, hp, h⟩

theorem ur_lstX {D R : K} (hDR : D ≠ R) (S : ∀ k, List (BΓ K k)) (x P rr : List Bool)
    (v : Option Bool) :
    ∃ p, x = p ++ (rList x).2 ∧
      RunsLe (ur_lst D R) v (ur_X S D R x P rr) none (ur_X S D R (rList x).2 (P ++ p) rr)
        (2 * p.length + 1) := by
  obtain ⟨p, hp, h⟩ := ur_runs_lst hDR x v (ur_X S D R x P rr) (P.reverse ++ rr)
    (ur_X_D hDR) ur_X_R
  rw [ur_X_X hDR] at h
  exact ⟨p, hp, h⟩

theorem ur_numX0 {D R T : K} (hDR : D ≠ R) (hDT : D ≠ T) (hRT : R ≠ T)
    (S : ∀ k, List (BΓ K k)) (x P rr : List Bool) (v : Option Bool) (hT : S T = []) :
    ∃ p, x = p ++ (rNum x).2 ∧
      RunsLe (ur_num D R T) v (ur_X S D R x P rr) none
        (ur_X (Function.update S T (u (rNum x).1)) D R (rNum x).2 (P ++ p) rr)
        (2 * p.length + 1) := by
  obtain ⟨p, hp, h⟩ := ur_runs_num hDR hDT hRT x v (ur_X S D R x P rr) (P.reverse ++ rr) []
    (ur_X_D hDR) ur_X_R (by rw [ur_X_ne hDT.symm hRT.symm, hT])
  rw [ur_X_X hDR, List.append_nil, ← ur_X_upd hDT.symm hRT.symm] at h
  exact ⟨p, hp, h⟩

theorem ur_twX {D R V C T : K} (hDR : D ≠ R) (hDV : D ≠ V) (hDC : D ≠ C) (hDT : D ≠ T)
    (hRV : R ≠ V) (hRC : R ≠ C) (hRT : R ≠ T) (hVC : V ≠ C) (hVT : V ≠ T) (hCT : C ≠ T)
    (S : ∀ k, List (BΓ K k)) (c : ℕ) (x P rr : List Bool) (v : Option Bool) (hV : S V = u c)
    (hC : S C = []) (hT : S T = []) :
    ∃ p x', x = p ++ x' ∧
      RunsLe (ur_tw D R V C T) v (ur_X S D R x P rr) none
        (ur_X (Function.update S T (u ((rList x).1.getD c 0))) D R x' (P ++ p) rr)
        (2 * p.length + 6 * c + 4) := by
  obtain ⟨p, x', hp, h⟩ := ur_runs_tw hDR hDV hDC hDT hRV hRC hRT hVC hVT hCT c x v
    (ur_X S D R x P rr) (P.reverse ++ rr) [] (ur_X_D hDR) ur_X_R
    (by rw [ur_X_ne hDV.symm hRV.symm, hV]) (by rw [ur_X_ne hDC.symm hRC.symm, hC])
    (by rw [ur_X_ne hDT.symm hRT.symm, hT])
  rw [ur_X_X hDR, List.append_nil, ← ur_X_upd hDT.symm hRT.symm] at h
  exact ⟨p, x', hp, h⟩

theorem ur_bit_tX {D R : K} (hDR : D ≠ R) {G₀ G₁ : Block K (Option Bool)}
    (S : ∀ k, List (BΓ K k)) (r P rr : List Bool) (v : Option Bool) {v' : Option Bool}
    {S' : ∀ k, List (BΓ K k)} {B : ℕ}
    (hG : RunsLe G₁ none (ur_X S D R r (P ++ [true]) rr) v' S' B) :
    RunsLe (ur_br (ur_bitS D R) G₀ G₁) v (ur_X S D R (true :: r) P rr) v' S' (B + 1) := by
  refine ur_bit_t hDR r v (ur_X S D R (true :: r) P rr) (P.reverse ++ rr) (ur_X_D hDR) ur_X_R ?_
  rwa [ur_X_X hDR]

theorem ur_bit_ntX {D R : K} (hDR : D ≠ R) {G₀ G₁ : Block K (Option Bool)}
    (S : ∀ k, List (BΓ K k)) (w P rr : List Bool) (hw : w.headD false = false) (v : Option Bool)
    {v' : Option Bool} {S' : ∀ k, List (BΓ K k)} {B : ℕ}
    (hG : RunsLe G₀ none (ur_X S D R (w.drop 1) (P ++ w.take 1) rr) v' S' B) :
    RunsLe (ur_br (ur_bitS D R) G₀ G₁) v (ur_X S D R w P rr) v' S' (B + 1) := by
  refine ur_bit_nt hDR w hw v (ur_X S D R w P rr) (P.reverse ++ rr) (ur_X_D hDR) ur_X_R ?_
  rwa [ur_X_X hDR]

theorem ur_pushX {D R T : K} (hTD : T ≠ D) (hTR : T ≠ R) (c : ℕ) (v : Option Bool)
    (S : ∀ k, List (BΓ K k)) (w P rr : List Bool) :
    TM2.stepAux (pushU T c) v (ur_X S D R w P rr) =
      ⟨none, none, ur_X (Function.update S T (u c ++ S T)) D R w P rr⟩ := by
  rw [stepAux_pushU, ur_X_ne hTD hTR, ur_X_upd hTD hTR]

abbrev ur_skI4 (D R : K) : Block K (Option Bool) := ur_sk D R
abbrev ur_skI3 (D R : K) : Block K (Option Bool) :=
  ur_br (ur_bitS D R) (seq (ur_sk D R) (seq (ur_sk D R) (ur_lst D R))) (ur_skI4 D R)
abbrev ur_skI2 (D R : K) : Block K (Option Bool) :=
  ur_br (ur_bitS D R) (seq (ur_sk D R) (seq (ur_sk D R) (ur_sk D R))) (ur_skI3 D R)
abbrev ur_skI1 (D R : K) : Block K (Option Bool) := ur_br (ur_bitS D R) (ur_sk D R) (ur_skI2 D R)
abbrev ur_skI (D R : K) : Block K (Option Bool) := ur_br (ur_bitS D R) ur_nop (ur_skI1 D R)

theorem ur_runs_skI4 {D R : K} (hDR : D ≠ R) (w : List Bool) (v : Option Bool)
    (S : ∀ k, List (BΓ K k)) (rr : List Bool) (hD : S D = w) (hR : S R = rr) :
    ∃ pre, w = pre ++ (rInstr (u 4 ++ w)).2 ∧
      RunsLe (ur_skI4 D R) v S none (ur_X S D R (rInstr (u 4 ++ w)).2 pre rr)
        (2 * pre.length + 8) := by
  rw [ur_rInstr_u4]
  obtain ⟨pre, hp, h⟩ := ur_runs_sk hDR w v S rr hD hR
  exact ⟨pre, hp, h.mono (by omega)⟩

theorem ur_runs_skI3 {D R : K} (hDR : D ≠ R) (w : List Bool) (v : Option Bool)
    (S : ∀ k, List (BΓ K k)) (rr : List Bool) (hD : S D = w) (hR : S R = rr) :
    ∃ pre, w = pre ++ (rInstr (u 3 ++ w)).2 ∧
      RunsLe (ur_skI3 D R) v S none (ur_X S D R (rInstr (u 3 ++ w)).2 pre rr)
        (2 * pre.length + 8) := by
  rcases ur_hd w with ⟨r, rfl⟩ | hw
  · rw [show u 3 ++ true :: r = u 4 ++ r from ur_u_true 3 r]
    obtain ⟨p, hp, h⟩ := ur_runs_skI4 hDR r none (ur_X S D R r [true] rr) ([true].reverse ++ rr)
      (ur_X_D hDR) ur_X_R
    rw [ur_X_X hDR] at h
    refine ⟨[true] ++ p, by rw [List.append_assoc, ← hp]; rfl, ?_⟩
    exact (ur_bit_t hDR r v S rr hD hR h).mono
      (by simp only [List.length_append, List.length_singleton]; omega)
  · rw [ur_rInstr_nt 3 w hw]
    simp only [ur_inst]
    obtain ⟨p1, hp1, h1⟩ := ur_skX hDR S (w.drop 1) (w.take 1) rr none
    obtain ⟨p2, hp2, h2⟩ := ur_skX hDR S (rNum (w.drop 1)).2 (w.take 1 ++ p1) rr none
    obtain ⟨p3, hp3, h3⟩ := ur_lstX hDR S (rNum (rNum (w.drop 1)).2).2 (w.take 1 ++ p1 ++ p2) rr
      none
    refine ⟨w.take 1 ++ p1 ++ p2 ++ p3,
      ur_pre (ur_pre (ur_pre (List.take_append_drop 1 w).symm hp1) hp2) hp3, ?_⟩
    exact (ur_bit_nt hDR w hw v S rr hD hR (h1.seq (h2.seq h3))).mono
      (by simp only [List.length_append]; omega)

theorem ur_runs_skI2 {D R : K} (hDR : D ≠ R) (w : List Bool) (v : Option Bool)
    (S : ∀ k, List (BΓ K k)) (rr : List Bool) (hD : S D = w) (hR : S R = rr) :
    ∃ pre, w = pre ++ (rInstr (u 2 ++ w)).2 ∧
      RunsLe (ur_skI2 D R) v S none (ur_X S D R (rInstr (u 2 ++ w)).2 pre rr)
        (2 * pre.length + 8) := by
  rcases ur_hd w with ⟨r, rfl⟩ | hw
  · rw [show u 2 ++ true :: r = u 3 ++ r from ur_u_true 2 r]
    obtain ⟨p, hp, h⟩ := ur_runs_skI3 hDR r none (ur_X S D R r [true] rr) ([true].reverse ++ rr)
      (ur_X_D hDR) ur_X_R
    rw [ur_X_X hDR] at h
    refine ⟨[true] ++ p, by rw [List.append_assoc, ← hp]; rfl, ?_⟩
    exact (ur_bit_t hDR r v S rr hD hR h).mono
      (by simp only [List.length_append, List.length_singleton]; omega)
  · rw [ur_rInstr_nt 2 w hw]
    simp only [ur_inst]
    obtain ⟨p1, hp1, h1⟩ := ur_skX hDR S (w.drop 1) (w.take 1) rr none
    obtain ⟨p2, hp2, h2⟩ := ur_skX hDR S (rNum (w.drop 1)).2 (w.take 1 ++ p1) rr none
    obtain ⟨p3, hp3, h3⟩ := ur_skX hDR S (rNum (rNum (w.drop 1)).2).2 (w.take 1 ++ p1 ++ p2) rr
      none
    refine ⟨w.take 1 ++ p1 ++ p2 ++ p3,
      ur_pre (ur_pre (ur_pre (List.take_append_drop 1 w).symm hp1) hp2) hp3, ?_⟩
    exact (ur_bit_nt hDR w hw v S rr hD hR (h1.seq (h2.seq h3))).mono
      (by simp only [List.length_append]; omega)

theorem ur_runs_skI1 {D R : K} (hDR : D ≠ R) (w : List Bool) (v : Option Bool)
    (S : ∀ k, List (BΓ K k)) (rr : List Bool) (hD : S D = w) (hR : S R = rr) :
    ∃ pre, w = pre ++ (rInstr (u 1 ++ w)).2 ∧
      RunsLe (ur_skI1 D R) v S none (ur_X S D R (rInstr (u 1 ++ w)).2 pre rr)
        (2 * pre.length + 8) := by
  rcases ur_hd w with ⟨r, rfl⟩ | hw
  · rw [show u 1 ++ true :: r = u 2 ++ r from ur_u_true 1 r]
    obtain ⟨p, hp, h⟩ := ur_runs_skI2 hDR r none (ur_X S D R r [true] rr) ([true].reverse ++ rr)
      (ur_X_D hDR) ur_X_R
    rw [ur_X_X hDR] at h
    refine ⟨[true] ++ p, by rw [List.append_assoc, ← hp]; rfl, ?_⟩
    exact (ur_bit_t hDR r v S rr hD hR h).mono
      (by simp only [List.length_append, List.length_singleton]; omega)
  · rw [ur_rInstr_nt 1 w hw]
    simp only [ur_inst]
    obtain ⟨p1, hp1, h1⟩ := ur_skX hDR S (w.drop 1) (w.take 1) rr none
    refine ⟨w.take 1 ++ p1, ur_pre (List.take_append_drop 1 w).symm hp1, ?_⟩
    exact (ur_bit_nt hDR w hw v S rr hD hR h1).mono
      (by simp only [List.length_append]; omega)

theorem ur_runs_skI {D R : K} (hDR : D ≠ R) (w : List Bool) (v : Option Bool)
    (S : ∀ k, List (BΓ K k)) (rr : List Bool) (hD : S D = w) (hR : S R = rr) :
    ∃ pre, w = pre ++ (rInstr w).2 ∧
      RunsLe (ur_skI D R) v S none (ur_X S D R (rInstr w).2 pre rr) (2 * pre.length + 8) := by
  rcases ur_hd w with ⟨r, rfl⟩ | hw
  · obtain ⟨p, hp, h⟩ := ur_runs_skI1 hDR r none (ur_X S D R r [true] rr) ([true].reverse ++ rr)
      (ur_X_D hDR) ur_X_R
    rw [ur_X_X hDR] at h
    refine ⟨[true] ++ p, ?_, ?_⟩
    · show true :: r = [true] ++ p ++ (rInstr (u 1 ++ r)).2
      rw [List.append_assoc, ← hp]; rfl
    · exact (ur_bit_t hDR r v S rr hD hR h).mono
        (by simp only [List.length_append, List.length_singleton]; omega)
  · have e0 : rInstr w = ur_inst 0 (w.drop 1) := by
      have h0 := ur_rInstr_nt 0 w hw
      rwa [show u 0 ++ w = w from rfl] at h0
    rw [e0]
    simp only [ur_inst]
    refine ⟨w.take 1, (List.take_append_drop 1 w).symm, ?_⟩
    exact (ur_bit_nt hDR w hw v S rr hD hR (ur_runs_nop none _)).mono (by omega)

abbrev ur_seek (D R L C : K) : Block K (Option Bool) :=
  loop (popTest L) (seq (blk (push1 C)) (ur_skI D R))

theorem ur_runs_seek {D R L C : K} (hDR : D ≠ R) (hDL : D ≠ L) (hDC : D ≠ C) (hRL : R ≠ L)
    (hRC : R ≠ C) (hLC : L ≠ C) :
    ∀ (m : ℕ) (w : List Bool) (v : Option Bool) (S : ∀ k, List (BΓ K k)) (rr cc : List Bool),
    S D = w → S R = rr → S L = u m → S C = cc →
    ∃ pre, w = pre ++ ur_skipN m w ∧
      RunsLe (ur_seek D R L C) v S none
        (Function.update (Function.update (ur_X S D R (ur_skipN m w) pre rr) L []) C (u m ++ cc))
        (2 * pre.length + 10 * m + 1)
  | 0, w, v, S, rr, cc, hD, hR, hL, hC => by
      refine ⟨[], rfl, ?_⟩
      have e : Function.update (Function.update (ur_X S D R (ur_skipN 0 w) [] rr) L []) C
          (u 0 ++ cc) = S := by
        simp only [ur_X, ur_skipN]
        stk_eq
      rw [e]
      exact (RunsLe.exit (popTest_none L v S hL)).mono (by simp)
  | m + 1, w, v, S, rr, cc, hD, hR, hL, hC => by
      obtain ⟨S1, hS1⟩ : ∃ S1, S1 = Function.update (Function.update S L (u m)) C (true :: cc) :=
        ⟨_, rfl⟩
      have h1 := popTest_some L v S true (u m) (by simpa [List.replicate_succ] using hL)
      have h2 : TM2.stepAux (push1 C) (some true) (Function.update S L (u m)) =
          ⟨none, none, S1⟩ := by
        rw [stepAux_push1, Function.update_of_ne hLC.symm, hC, hS1]
      obtain ⟨p1, hp1, r1⟩ := ur_runs_skI hDR w none S1 rr
        (by rw [hS1, Function.update_of_ne hDC, Function.update_of_ne hDL, hD])
        (by rw [hS1, Function.update_of_ne hRC, Function.update_of_ne hRL, hR])
      obtain ⟨p2, hp2, r2⟩ := ur_runs_seek hDR hDL hDC hRL hRC hLC m (rInstr w).2 none
        (ur_X S1 D R (rInstr w).2 p1 rr) (p1.reverse ++ rr) (true :: cc) (ur_X_D hDR) ur_X_R
        (by rw [ur_X_ne hDL.symm hRL.symm, hS1, Function.update_of_ne hLC, Function.update_self])
        (by rw [ur_X_ne hDC.symm hRC.symm, hS1, Function.update_self])
      rw [ur_X_X hDR] at r2
      refine ⟨p1 ++ p2, ur_pre hp1 hp2, ?_⟩
      refine ((RunsLe.iter h1 ((RunsLe.blk h2).seq r1) r2).stk ?_).mono
        (by simp only [List.length_append]; omega)
      clear hp1 hp2 r1 r2 h1 h2
      rw [ur_u_true]
      subst hS1
      simp only [ur_X, ur_skipN]
      stk_eq

end Gen

theorem ur_d0 : UK.desc ≠ UK.rs 0 := by decide

macro "ur_fx" "[" xs:term,* "]" : tactic => do
  let mut t ← `(tactic| funext j)
  for x in xs.getElems do
    t ← `(tactic| ($t; by_cases hj : j = $x <;>
      first | (subst hj; simp_all (config := {decide := true}); done) | skip))
  `(tactic| ($t; simp_all (config := {decide := true})))

def ur_F (S : ∀ k, List (BΓ UK k)) (f : ℕ × ℕ × ℕ × ℕ) : ∀ k, List (BΓ UK k) :=
  Function.update (Function.update (Function.update (Function.update S UK.ftag (u f.1))
    UK.fa (u f.2.1)) UK.fb (u f.2.2.1)) UK.fc (u f.2.2.2)

theorem ur_F_zero (S : ∀ k, List (BΓ UK k)) (ht : S UK.ftag = []) (ha : S UK.fa = [])
    (hb : S UK.fb = []) (hc : S UK.fc = []) : ur_F S (0, 0, 0, 0) = S := by
  simp only [ur_F]
  ur_fx [UK.ftag, UK.fa, UK.fb, UK.fc]

abbrev ur_rd3 : Block UK (Option Bool) :=
  ur_br (ur_bitS UK.desc (UK.rs 0))
    (seq (blk (pushU UK.ftag 3))
      (seq (ur_num UK.desc (UK.rs 0) UK.fa) (ur_num UK.desc (UK.rs 0) UK.fb)))
    ur_nop
abbrev ur_rd2 : Block UK (Option Bool) :=
  ur_br (ur_bitS UK.desc (UK.rs 0))
    (seq (blk (pushU UK.ftag 2)) (seq (ur_num UK.desc (UK.rs 0) UK.fa)
      (seq (ur_num UK.desc (UK.rs 0) UK.fb) (ur_num UK.desc (UK.rs 0) UK.fc))))
    ur_rd3
abbrev ur_rd1 : Block UK (Option Bool) :=
  ur_br (ur_bitS UK.desc (UK.rs 0))
    (seq (blk (pushU UK.ftag 1)) (ur_num UK.desc (UK.rs 0) UK.fa)) ur_rd2
abbrev ur_rd : Block UK (Option Bool) := ur_br (ur_bitS UK.desc (UK.rs 0)) ur_nop ur_rd1

theorem ur_runs_rd3 (S : ∀ k, List (BΓ UK k)) (w P rr : List Bool) (v : Option Bool)
    (ht : S UK.ftag = []) (ha : S UK.fa = []) (hb : S UK.fb = []) (hc : S UK.fc = []) :
    ∃ p w', w = p ++ w' ∧
      RunsLe ur_rd3 v (ur_X S UK.desc (UK.rs 0) w P rr) none
        (ur_X (ur_F S (fieldsOf (rInstr (u 3 ++ w)).1)) UK.desc (UK.rs 0) w' (P ++ p) rr)
        (2 * p.length + 16) := by
  rcases ur_hd w with ⟨r, rfl⟩ | hw
  · refine ⟨[true], r, rfl, ?_⟩
    rw [show u 3 ++ true :: r = u 4 ++ r from ur_u_true 3 r, ur_rInstr_u4]
    simp only [fieldsOf]
    rw [ur_F_zero S ht ha hb hc]
    exact (ur_bit_tX ur_d0 S r P rr v (ur_runs_nop none _)).mono (by simp)
  · rw [ur_rInstr_nt 3 w hw]
    simp only [ur_inst, fieldsOf]
    have hs := ur_pushX (D := UK.desc) (R := UK.rs 0) (T := UK.ftag) (by decide) (by decide) 3
      none S (w.drop 1) (P ++ w.take 1) rr
    obtain ⟨p1, hp1, h1⟩ := ur_numX0 (T := UK.fa) ur_d0 (by decide) (by decide)
      (Function.update S UK.ftag (u 3 ++ S UK.ftag)) (w.drop 1) (P ++ w.take 1) rr none
      (by simp (config := {decide := true}) [ha])
    obtain ⟨p2, hp2, h2⟩ := ur_numX0 (T := UK.fb) ur_d0 (by decide) (by decide)
      (Function.update (Function.update S UK.ftag (u 3 ++ S UK.ftag)) UK.fa
        (u (rNum (w.drop 1)).1)) (rNum (w.drop 1)).2 (P ++ w.take 1 ++ p1) rr none
      (by simp (config := {decide := true}) [hb])
    refine ⟨w.take 1 ++ p1 ++ p2, _, ur_pre (ur_pre (List.take_append_drop 1 w).symm hp1) hp2,
      ?_⟩
    refine ((ur_bit_ntX ur_d0 S w P rr hw v ((RunsLe.blk hs).seq (h1.seq h2))).stk ?_).mono
      (by simp only [List.length_append]; omega)
    clear hp1 hp2 h1 h2 hs
    simp only [List.append_assoc]
    congr 1
    simp only [ur_F]
    ur_fx [UK.ftag, UK.fa, UK.fb, UK.fc]

theorem ur_runs_rd2 (S : ∀ k, List (BΓ UK k)) (w P rr : List Bool) (v : Option Bool)
    (ht : S UK.ftag = []) (ha : S UK.fa = []) (hb : S UK.fb = []) (hc : S UK.fc = []) :
    ∃ p w', w = p ++ w' ∧
      RunsLe ur_rd2 v (ur_X S UK.desc (UK.rs 0) w P rr) none
        (ur_X (ur_F S (fieldsOf (rInstr (u 2 ++ w)).1)) UK.desc (UK.rs 0) w' (P ++ p) rr)
        (2 * p.length + 16) := by
  rcases ur_hd w with ⟨r, rfl⟩ | hw
  · rw [show u 2 ++ true :: r = u 3 ++ r from ur_u_true 2 r]
    obtain ⟨p, w', hp, h⟩ := ur_runs_rd3 S r (P ++ [true]) rr none ht ha hb hc
    refine ⟨[true] ++ p, w', by rw [List.append_assoc, ← hp]; rfl, ?_⟩
    rw [← List.append_assoc]
    exact (ur_bit_tX ur_d0 S r P rr v h).mono
      (by simp only [List.length_append, List.length_singleton]; omega)
  · rw [ur_rInstr_nt 2 w hw]
    simp only [ur_inst, fieldsOf]
    have hs := ur_pushX (D := UK.desc) (R := UK.rs 0) (T := UK.ftag) (by decide) (by decide) 2
      none S (w.drop 1) (P ++ w.take 1) rr
    obtain ⟨p1, hp1, h1⟩ := ur_numX0 (T := UK.fa) ur_d0 (by decide) (by decide)
      (Function.update S UK.ftag (u 2 ++ S UK.ftag)) (w.drop 1) (P ++ w.take 1) rr none
      (by simp (config := {decide := true}) [ha])
    obtain ⟨p2, hp2, h2⟩ := ur_numX0 (T := UK.fb) ur_d0 (by decide) (by decide)
      (Function.update (Function.update S UK.ftag (u 2 ++ S UK.ftag)) UK.fa
        (u (rNum (w.drop 1)).1)) (rNum (w.drop 1)).2 (P ++ w.take 1 ++ p1) rr none
      (by simp (config := {decide := true}) [hb])
    obtain ⟨p3, hp3, h3⟩ := ur_numX0 (T := UK.fc) ur_d0 (by decide) (by decide)
      (Function.update (Function.update (Function.update S UK.ftag (u 2 ++ S UK.ftag)) UK.fa
        (u (rNum (w.drop 1)).1)) UK.fb (u (rNum (rNum (w.drop 1)).2).1))
      (rNum (rNum (w.drop 1)).2).2 (P ++ w.take 1 ++ p1 ++ p2) rr none
      (by simp (config := {decide := true}) [hc])
    refine ⟨w.take 1 ++ p1 ++ p2 ++ p3, _,
      ur_pre (ur_pre (ur_pre (List.take_append_drop 1 w).symm hp1) hp2) hp3, ?_⟩
    refine ((ur_bit_ntX ur_d0 S w P rr hw v
      ((RunsLe.blk hs).seq (h1.seq (h2.seq h3)))).stk ?_).mono
      (by simp only [List.length_append]; omega)
    clear hp1 hp2 hp3 h1 h2 h3 hs
    simp only [List.append_assoc]
    congr 1
    simp only [ur_F]
    ur_fx [UK.ftag, UK.fa, UK.fb, UK.fc]

theorem ur_runs_rd1 (S : ∀ k, List (BΓ UK k)) (w P rr : List Bool) (v : Option Bool)
    (ht : S UK.ftag = []) (ha : S UK.fa = []) (hb : S UK.fb = []) (hc : S UK.fc = []) :
    ∃ p w', w = p ++ w' ∧
      RunsLe ur_rd1 v (ur_X S UK.desc (UK.rs 0) w P rr) none
        (ur_X (ur_F S (fieldsOf (rInstr (u 1 ++ w)).1)) UK.desc (UK.rs 0) w' (P ++ p) rr)
        (2 * p.length + 16) := by
  rcases ur_hd w with ⟨r, rfl⟩ | hw
  · rw [show u 1 ++ true :: r = u 2 ++ r from ur_u_true 1 r]
    obtain ⟨p, w', hp, h⟩ := ur_runs_rd2 S r (P ++ [true]) rr none ht ha hb hc
    refine ⟨[true] ++ p, w', by rw [List.append_assoc, ← hp]; rfl, ?_⟩
    rw [← List.append_assoc]
    exact (ur_bit_tX ur_d0 S r P rr v h).mono
      (by simp only [List.length_append, List.length_singleton]; omega)
  · rw [ur_rInstr_nt 1 w hw]
    simp only [ur_inst, fieldsOf]
    have hs := ur_pushX (D := UK.desc) (R := UK.rs 0) (T := UK.ftag) (by decide) (by decide) 1
      none S (w.drop 1) (P ++ w.take 1) rr
    obtain ⟨p1, hp1, h1⟩ := ur_numX0 (T := UK.fa) ur_d0 (by decide) (by decide)
      (Function.update S UK.ftag (u 1 ++ S UK.ftag)) (w.drop 1) (P ++ w.take 1) rr none
      (by simp (config := {decide := true}) [ha])
    refine ⟨w.take 1 ++ p1, _, ur_pre (List.take_append_drop 1 w).symm hp1, ?_⟩
    refine ((ur_bit_ntX ur_d0 S w P rr hw v ((RunsLe.blk hs).seq h1)).stk ?_).mono
      (by simp only [List.length_append]; omega)
    clear hp1 h1 hs
    simp only [List.append_assoc]
    congr 1
    simp only [ur_F]
    ur_fx [UK.ftag, UK.fa, UK.fb, UK.fc]

theorem ur_runs_rd (S : ∀ k, List (BΓ UK k)) (w P rr : List Bool) (v : Option Bool)
    (ht : S UK.ftag = []) (ha : S UK.fa = []) (hb : S UK.fb = []) (hc : S UK.fc = []) :
    ∃ p w', w = p ++ w' ∧
      RunsLe ur_rd v (ur_X S UK.desc (UK.rs 0) w P rr) none
        (ur_X (ur_F S (fieldsOf (rInstr w).1)) UK.desc (UK.rs 0) w' (P ++ p) rr)
        (2 * p.length + 16) := by
  rcases ur_hd w with ⟨r, rfl⟩ | hw
  · obtain ⟨p, w', hp, h⟩ := ur_runs_rd1 S r (P ++ [true]) rr none ht ha hb hc
    refine ⟨[true] ++ p, w', by rw [List.append_assoc, ← hp]; rfl, ?_⟩
    rw [← List.append_assoc]
    exact (ur_bit_tX ur_d0 S r P rr v h).mono
      (by simp only [List.length_append, List.length_singleton]; omega)
  · have e0 : rInstr w = ur_inst 0 (w.drop 1) := by
      have h0 := ur_rInstr_nt 0 w hw
      rwa [show u 0 ++ w = w from rfl] at h0
    rw [e0]
    simp only [ur_inst, fieldsOf]
    rw [ur_F_zero S ht ha hb hc]
    refine ⟨w.take 1, w.drop 1, (List.take_append_drop 1 w).symm, ?_⟩
    exact (ur_bit_ntX ur_d0 S w P rr hw v (ur_runs_nop none _)).mono (by omega)

abbrev ur_lk3 : Block UK (Option Bool) :=
  ur_br (ur_bitS UK.desc (UK.rs 0))
    (seq (ur_sk UK.desc (UK.rs 0)) (seq (ur_sk UK.desc (UK.rs 0))
      (ur_tw UK.desc (UK.rs 0) UK.sv (UK.rs 2) UK.fc)))
    ur_nop
abbrev ur_lk2 : Block UK (Option Bool) := ur_br (ur_bitS UK.desc (UK.rs 0)) ur_nop ur_lk3
abbrev ur_lk1 : Block UK (Option Bool) := ur_br (ur_bitS UK.desc (UK.rs 0)) ur_nop ur_lk2
abbrev ur_lk : Block UK (Option Bool) := ur_br (ur_bitS UK.desc (UK.rs 0)) ur_nop ur_lk1

theorem ur_upd_fc0 (S : ∀ k, List (BΓ UK k)) (hT : S UK.fc = []) :
    Function.update S UK.fc (u 0) = S := by
  rw [Function.update_eq_self_iff, hT]; rfl

theorem ur_runs_lk3 (S : ∀ k, List (BΓ UK k)) (c : ℕ) (w P rr : List Bool) (v : Option Bool)
    (hV : S UK.sv = u c) (hC : S (UK.rs 2) = []) (hT : S UK.fc = []) :
    ∃ p w', w = p ++ w' ∧
      RunsLe ur_lk3 v (ur_X S UK.desc (UK.rs 0) w P rr) none
        (ur_X (Function.update S UK.fc (u ((tblOf (rInstr (u 3 ++ w)).1).getD c 0)))
          UK.desc (UK.rs 0) w' (P ++ p) rr)
        (2 * p.length + 6 * c + 16) := by
  rcases ur_hd w with ⟨r, rfl⟩ | hw
  · refine ⟨[true], r, rfl, ?_⟩
    have e : (tblOf (rInstr (u 3 ++ true :: r)).1).getD c 0 = 0 := by
      rw [show u 3 ++ true :: r = u 4 ++ r from ur_u_true 3 r, ur_rInstr_u4]; simp [tblOf]
    rw [e, ur_upd_fc0 S hT]
    exact (ur_bit_tX ur_d0 S r P rr v (ur_runs_nop none _)).mono (by simp)
  · rw [ur_rInstr_nt 3 w hw]
    simp only [ur_inst, tblOf]
    obtain ⟨p1, hp1, h1⟩ := ur_skX ur_d0 S (w.drop 1) (P ++ w.take 1) rr none
    obtain ⟨p2, hp2, h2⟩ := ur_skX ur_d0 S (rNum (w.drop 1)).2 (P ++ w.take 1 ++ p1) rr none
    obtain ⟨p3, x3, hp3, h3⟩ := ur_twX (D := UK.desc) (R := UK.rs 0) (V := UK.sv)
      (C := UK.rs 2) (T := UK.fc) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) S c
      (rNum (rNum (w.drop 1)).2).2 (P ++ w.take 1 ++ p1 ++ p2) rr none hV hC hT
    refine ⟨w.take 1 ++ p1 ++ p2 ++ p3, x3,
      ur_pre (ur_pre (ur_pre (List.take_append_drop 1 w).symm hp1) hp2) hp3, ?_⟩
    refine ((ur_bit_ntX ur_d0 S w P rr hw v (h1.seq (h2.seq h3))).stk ?_).mono
      (by simp only [List.length_append]; omega)
    simp only [List.append_assoc]

theorem ur_runs_lk2 (S : ∀ k, List (BΓ UK k)) (c : ℕ) (w P rr : List Bool) (v : Option Bool)
    (hV : S UK.sv = u c) (hC : S (UK.rs 2) = []) (hT : S UK.fc = []) :
    ∃ p w', w = p ++ w' ∧
      RunsLe ur_lk2 v (ur_X S UK.desc (UK.rs 0) w P rr) none
        (ur_X (Function.update S UK.fc (u ((tblOf (rInstr (u 2 ++ w)).1).getD c 0)))
          UK.desc (UK.rs 0) w' (P ++ p) rr)
        (2 * p.length + 6 * c + 16) := by
  rcases ur_hd w with ⟨r, rfl⟩ | hw
  · rw [show u 2 ++ true :: r = u 3 ++ r from ur_u_true 2 r]
    obtain ⟨p, w', hp, h⟩ := ur_runs_lk3 S c r (P ++ [true]) rr none hV hC hT
    refine ⟨[true] ++ p, w', by rw [List.append_assoc, ← hp]; rfl, ?_⟩
    rw [← List.append_assoc]
    exact (ur_bit_tX ur_d0 S r P rr v h).mono
      (by simp only [List.length_append, List.length_singleton]; omega)
  · have e : (tblOf (rInstr (u 2 ++ w)).1).getD c 0 = 0 := by
      rw [ur_rInstr_nt 2 w hw]; simp [ur_inst, tblOf]
    rw [e, ur_upd_fc0 S hT]
    refine ⟨w.take 1, w.drop 1, (List.take_append_drop 1 w).symm, ?_⟩
    exact (ur_bit_ntX ur_d0 S w P rr hw v (ur_runs_nop none _)).mono (by omega)

theorem ur_runs_lk1 (S : ∀ k, List (BΓ UK k)) (c : ℕ) (w P rr : List Bool) (v : Option Bool)
    (hV : S UK.sv = u c) (hC : S (UK.rs 2) = []) (hT : S UK.fc = []) :
    ∃ p w', w = p ++ w' ∧
      RunsLe ur_lk1 v (ur_X S UK.desc (UK.rs 0) w P rr) none
        (ur_X (Function.update S UK.fc (u ((tblOf (rInstr (u 1 ++ w)).1).getD c 0)))
          UK.desc (UK.rs 0) w' (P ++ p) rr)
        (2 * p.length + 6 * c + 16) := by
  rcases ur_hd w with ⟨r, rfl⟩ | hw
  · rw [show u 1 ++ true :: r = u 2 ++ r from ur_u_true 1 r]
    obtain ⟨p, w', hp, h⟩ := ur_runs_lk2 S c r (P ++ [true]) rr none hV hC hT
    refine ⟨[true] ++ p, w', by rw [List.append_assoc, ← hp]; rfl, ?_⟩
    rw [← List.append_assoc]
    exact (ur_bit_tX ur_d0 S r P rr v h).mono
      (by simp only [List.length_append, List.length_singleton]; omega)
  · have e : (tblOf (rInstr (u 1 ++ w)).1).getD c 0 = 0 := by
      rw [ur_rInstr_nt 1 w hw]; simp [ur_inst, tblOf]
    rw [e, ur_upd_fc0 S hT]
    refine ⟨w.take 1, w.drop 1, (List.take_append_drop 1 w).symm, ?_⟩
    exact (ur_bit_ntX ur_d0 S w P rr hw v (ur_runs_nop none _)).mono (by omega)

theorem ur_runs_lk (S : ∀ k, List (BΓ UK k)) (c : ℕ) (w P rr : List Bool) (v : Option Bool)
    (hV : S UK.sv = u c) (hC : S (UK.rs 2) = []) (hT : S UK.fc = []) :
    ∃ p w', w = p ++ w' ∧
      RunsLe ur_lk v (ur_X S UK.desc (UK.rs 0) w P rr) none
        (ur_X (Function.update S UK.fc (u ((tblOf (rInstr w).1).getD c 0)))
          UK.desc (UK.rs 0) w' (P ++ p) rr)
        (2 * p.length + 6 * c + 16) := by
  rcases ur_hd w with ⟨r, rfl⟩ | hw
  · obtain ⟨p, w', hp, h⟩ := ur_runs_lk1 S c r (P ++ [true]) rr none hV hC hT
    refine ⟨[true] ++ p, w', by rw [List.append_assoc, ← hp]; rfl, ?_⟩
    rw [← List.append_assoc]
    exact (ur_bit_tX ur_d0 S r P rr v h).mono
      (by simp only [List.length_append, List.length_singleton]; omega)
  · have e : (tblOf (rInstr w).1).getD c 0 = 0 := by
      have h0 := ur_rInstr_nt 0 w hw
      rw [show u 0 ++ w = w from rfl] at h0
      rw [h0]; simp [ur_inst, tblOf]
    rw [e, ur_upd_fc0 S hT]
    refine ⟨w.take 1, w.drop 1, (List.take_append_drop 1 w).symm, ?_⟩
    exact (ur_bit_ntX ur_d0 S w P rr hw v (ur_runs_nop none _)).mono (by omega)

abbrev ur_decodeInstr : Block UK (Option Bool) :=
  seq (ur_seek UK.desc (UK.rs 0) UK.lbl (UK.rs 1))
    (seq ur_rd (seq (mvBits (UK.rs 0) UK.desc) (mv (UK.rs 1) UK.lbl)))

abbrev ur_lookup : Block UK (Option Bool) :=
  seq (ur_seek UK.desc (UK.rs 0) UK.lbl (UK.rs 1))
    (seq ur_lk (seq (mvBits (UK.rs 0) UK.desc) (mv (UK.rs 1) UK.lbl)))

theorem ur_seek_exit (S : ∀ k, List (BΓ UK k)) (w p1 : List Bool) (n : ℕ) :
    Function.update (Function.update (ur_X S UK.desc (UK.rs 0) w p1 []) UK.lbl []) (UK.rs 1)
      (u n ++ []) =
      ur_X (Function.update (Function.update S UK.lbl []) (UK.rs 1) (u n)) UK.desc (UK.rs 0)
        w p1 [] := by
  simp only [ur_X, List.append_nil]
  ur_fx [UK.desc, UK.rs 0, UK.lbl, UK.rs 1]

theorem ur_decodeInstr_spec (S : UK → List Bool) (p : List Bool) (n : ℕ)
    (hD : S UK.desc = p) (hL : S UK.lbl = u n) (ht : S UK.ftag = []) (ha : S UK.fa = [])
    (hb : S UK.fb = []) (hc : S UK.fc = []) (hP : ∀ j, RFree j → S j = []) :
    RunsLe ur_decodeInstr none S none
      (fun j => if j = UK.ftag then u (fieldsOf (instrAt p n)).1
        else if j = UK.fa then u (fieldsOf (instrAt p n)).2.1
        else if j = UK.fb then u (fieldsOf (instrAt p n)).2.2.1
        else if j = UK.fc then u (fieldsOf (instrAt p n)).2.2.2 else S j)
      (64 * (p.length + n + 1) ^ 1) := by
  have h0 : S (UK.rs 0) = [] := hP _ (by decide)
  have h1 : S (UK.rs 1) = [] := hP _ (by decide)
  clear hP
  obtain ⟨p1, hp1, r1⟩ := ur_runs_seek (D := UK.desc) (R := UK.rs 0) (L := UK.lbl)
    (C := UK.rs 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    n p none S [] [] hD h0 hL h1
  rw [ur_seek_exit] at r1
  obtain ⟨S1, hS1⟩ : ∃ S1 : ∀ k, List (BΓ UK k),
      S1 = Function.update (Function.update S UK.lbl []) (UK.rs 1) (u n) := ⟨_, rfl⟩
  rw [← hS1] at r1
  obtain ⟨p2, w2, hp2, r2⟩ := ur_runs_rd S1 (ur_skipN n p) p1 [] none
    (by rw [hS1]; simp (config := {decide := true}) [ht])
    (by rw [hS1]; simp (config := {decide := true}) [ha])
    (by rw [hS1]; simp (config := {decide := true}) [hb])
    (by rw [hS1]; simp (config := {decide := true}) [hc])
  obtain ⟨X, hX⟩ : ∃ X : ∀ k, List (BΓ UK k),
      X = ur_X (ur_F S1 (fieldsOf (rInstr (ur_skipN n p)).1)) UK.desc (UK.rs 0) w2 (p1 ++ p2)
        [] := ⟨_, rfl⟩
  rw [← hX] at r2
  have r3 := runs_mvBits (a := UK.rs 0) (b := UK.desc) (by decide) ((p1 ++ p2).reverse ++ [])
    none X (by rw [hX]; exact ur_X_R)
  have r4 := runs_mv (a := UK.rs 1) (b := UK.lbl) (by decide) n none
    (Function.update (Function.update X (UK.rs 0) []) UK.desc
      (((p1 ++ p2).reverse ++ []).reverse ++ X UK.desc))
    (by rw [hX, hS1]; simp (config := {decide := true}) [ur_X, ur_F])
  have hpp : p1 ++ (p2 ++ w2) = p := by rw [← hp2, ← hp1]
  have hl : p1.length + p2.length ≤ p.length := by
    rw [← hpp]; simp only [List.length_append]; omega
  refine ((r1.seq (r2.seq (r3.seq r4))).stk ?_).mono ?_
  · clear r1 r2 r3 r4 hp1 hp2 hl
    rw [ur_instrAt]
    subst hX
    subst hS1
    simp only [ur_X, ur_F]
    ur_fx [UK.desc, UK.rs 0, UK.lbl, UK.rs 1, UK.ftag, UK.fa, UK.fb, UK.fc]
  · simp only [List.length_append, List.length_reverse, List.append_nil, pow_one]
    omega

theorem ur_lookup_spec (S : UK → List Bool) (p : List Bool) (n c : ℕ)
    (hD : S UK.desc = p) (hL : S UK.lbl = u n) (hV : S UK.sv = u c) (hc : S UK.fc = [])
    (hP : ∀ j, RFree j → S j = []) :
    RunsLe ur_lookup none S none
      (fun j => if j = UK.fc then u ((tblOf (instrAt p n)).getD c 0) else S j)
      (64 * (p.length + n + c + 1) ^ 1) := by
  have h0 : S (UK.rs 0) = [] := hP _ (by decide)
  have h1 : S (UK.rs 1) = [] := hP _ (by decide)
  have h2 : S (UK.rs 2) = [] := hP _ (by decide)
  clear hP
  obtain ⟨p1, hp1, r1⟩ := ur_runs_seek (D := UK.desc) (R := UK.rs 0) (L := UK.lbl)
    (C := UK.rs 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    n p none S [] [] hD h0 hL h1
  rw [ur_seek_exit] at r1
  obtain ⟨S1, hS1⟩ : ∃ S1 : ∀ k, List (BΓ UK k),
      S1 = Function.update (Function.update S UK.lbl []) (UK.rs 1) (u n) := ⟨_, rfl⟩
  rw [← hS1] at r1
  obtain ⟨p2, w2, hp2, r2⟩ := ur_runs_lk S1 c (ur_skipN n p) p1 [] none
    (by rw [hS1]; simp (config := {decide := true}) [hV])
    (by rw [hS1]; simp (config := {decide := true}) [h2])
    (by rw [hS1]; simp (config := {decide := true}) [hc])
  obtain ⟨X, hX⟩ : ∃ X : ∀ k, List (BΓ UK k),
      X = ur_X (Function.update S1 UK.fc (u ((tblOf (rInstr (ur_skipN n p)).1).getD c 0)))
        UK.desc (UK.rs 0) w2 (p1 ++ p2) [] := ⟨_, rfl⟩
  rw [← hX] at r2
  have r3 := runs_mvBits (a := UK.rs 0) (b := UK.desc) (by decide) ((p1 ++ p2).reverse ++ [])
    none X (by rw [hX]; exact ur_X_R)
  have r4 := runs_mv (a := UK.rs 1) (b := UK.lbl) (by decide) n none
    (Function.update (Function.update X (UK.rs 0) []) UK.desc
      (((p1 ++ p2).reverse ++ []).reverse ++ X UK.desc))
    (by rw [hX, hS1]; simp (config := {decide := true}) [ur_X])
  have hpp : p1 ++ (p2 ++ w2) = p := by rw [← hp2, ← hp1]
  have hl : p1.length + p2.length ≤ p.length := by
    rw [← hpp]; simp only [List.length_append]; omega
  refine ((r1.seq (r2.seq (r3.seq r4))).stk ?_).mono ?_
  · clear r1 r2 r3 r4 hp1 hp2 hl
    rw [ur_instrAt]
    subst hX
    subst hS1
    simp only [ur_X]
    ur_fx [UK.desc, UK.rs 0, UK.lbl, UK.rs 1, UK.fc]
  · simp only [List.length_append, List.length_reverse, List.append_nil, pow_one]
    omega

def decoder : Decoder where
  decodeInstr := ur_decodeInstr
  lookup := ur_lookup
  a := 64
  d := 1
  decodeInstr_spec := ur_decodeInstr_spec
  lookup_spec := ur_lookup_spec

end B0001.Univ
