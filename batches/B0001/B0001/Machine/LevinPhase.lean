import B0001.Machine.LevinBasic

noncomputable section

namespace B0001.Univ

open Turing B0001.TM2Block

def ls_E : UK := UK.ws 0
def ls_B : UK := UK.ws 1
def ls_C : UK := UK.ws 2
def ls_A : UK := UK.ws 3
def ls_Y : UK := UK.ws 4
def ls_W : UK := UK.ws 5
def ls_N : UK := UK.ws 6
def ls_T : UK := UK.ws 7
def ls_Y1 : UK := UK.ws 8
def ls_Y2 : UK := UK.ws 9
def ls_T2 : UK := UK.ws 10

structure ls_St where
  inp : List Bool
  out : List Bool
  desc : List Bool
  ext : List Bool
  clock : List Bool
  res : List Bool
  E : List Bool
  B : List Bool
  C : List Bool
  A : List Bool
  Y : List Bool
  W : List Bool
  N : List Bool
  T : List Bool
  Y1 : List Bool
  Y2 : List Bool
  T2 : List Bool

abbrev ls_e : ls_St := ⟨[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []⟩

def ls_toS (s : ls_St) : ∀ k : UK, List (BΓ UK k) := fun j =>
  if j = UK.inp then s.inp else
  if j = UK.out then s.out else
  if j = UK.desc then s.desc else
  if j = UK.ext then s.ext else
  if j = UK.clock then s.clock else
  if j = UK.res then s.res else
  if j = ls_E then s.E else
  if j = ls_B then s.B else
  if j = ls_C then s.C else
  if j = ls_A then s.A else
  if j = ls_Y then s.Y else
  if j = ls_W then s.W else
  if j = ls_N then s.N else
  if j = ls_T then s.T else
  if j = ls_Y1 then s.Y1 else
  if j = ls_Y2 then s.Y2 else
  if j = ls_T2 then s.T2 else
  []

@[simp] theorem ls_p_inp (s : ls_St) : ls_toS s UK.inp = s.inp := rfl
@[simp] theorem ls_p_out (s : ls_St) : ls_toS s UK.out = s.out := rfl
@[simp] theorem ls_p_desc (s : ls_St) : ls_toS s UK.desc = s.desc := rfl
@[simp] theorem ls_p_ext (s : ls_St) : ls_toS s UK.ext = s.ext := rfl
@[simp] theorem ls_p_clock (s : ls_St) : ls_toS s UK.clock = s.clock := rfl
@[simp] theorem ls_p_res (s : ls_St) : ls_toS s UK.res = s.res := rfl
@[simp] theorem ls_p_E (s : ls_St) : ls_toS s ls_E = s.E := rfl
@[simp] theorem ls_p_B (s : ls_St) : ls_toS s ls_B = s.B := rfl
@[simp] theorem ls_p_C (s : ls_St) : ls_toS s ls_C = s.C := rfl
@[simp] theorem ls_p_A (s : ls_St) : ls_toS s ls_A = s.A := rfl
@[simp] theorem ls_p_Y (s : ls_St) : ls_toS s ls_Y = s.Y := rfl
@[simp] theorem ls_p_W (s : ls_St) : ls_toS s ls_W = s.W := rfl
@[simp] theorem ls_p_N (s : ls_St) : ls_toS s ls_N = s.N := rfl
@[simp] theorem ls_p_T (s : ls_St) : ls_toS s ls_T = s.T := rfl
@[simp] theorem ls_p_Y1 (s : ls_St) : ls_toS s ls_Y1 = s.Y1 := rfl
@[simp] theorem ls_p_Y2 (s : ls_St) : ls_toS s ls_Y2 = s.Y2 := rfl
@[simp] theorem ls_p_T2 (s : ls_St) : ls_toS s ls_T2 = s.T2 := rfl

theorem ls_u_inp (s : ls_St) (l : List Bool) :
    Function.update (ls_toS s) UK.inp l = ls_toS { s with inp := l } := by
  funext j
  by_cases h : j = UK.inp
  · subst h; rw [Function.update_self]; rfl
  · rw [Function.update_of_ne h]; simp [ls_toS, h]

theorem ls_u_out (s : ls_St) (l : List Bool) :
    Function.update (ls_toS s) UK.out l = ls_toS { s with out := l } := by
  funext j
  by_cases h : j = UK.out
  · subst h; rw [Function.update_self]; rfl
  · rw [Function.update_of_ne h]; simp [ls_toS, h]

theorem ls_u_desc (s : ls_St) (l : List Bool) :
    Function.update (ls_toS s) UK.desc l = ls_toS { s with desc := l } := by
  funext j
  by_cases h : j = UK.desc
  · subst h; rw [Function.update_self]; rfl
  · rw [Function.update_of_ne h]; simp [ls_toS, h]

theorem ls_u_ext (s : ls_St) (l : List Bool) :
    Function.update (ls_toS s) UK.ext l = ls_toS { s with ext := l } := by
  funext j
  by_cases h : j = UK.ext
  · subst h; rw [Function.update_self]; rfl
  · rw [Function.update_of_ne h]; simp [ls_toS, h]

theorem ls_u_clock (s : ls_St) (l : List Bool) :
    Function.update (ls_toS s) UK.clock l = ls_toS { s with clock := l } := by
  funext j
  by_cases h : j = UK.clock
  · subst h; rw [Function.update_self]; rfl
  · rw [Function.update_of_ne h]; simp [ls_toS, h]

theorem ls_u_res (s : ls_St) (l : List Bool) :
    Function.update (ls_toS s) UK.res l = ls_toS { s with res := l } := by
  funext j
  by_cases h : j = UK.res
  · subst h; rw [Function.update_self]; rfl
  · rw [Function.update_of_ne h]; simp [ls_toS, h]

theorem ls_u_E (s : ls_St) (l : List Bool) :
    Function.update (ls_toS s) ls_E l = ls_toS { s with E := l } := by
  funext j
  by_cases h : j = ls_E
  · subst h; rw [Function.update_self]; rfl
  · rw [Function.update_of_ne h]; simp [ls_toS, h]

theorem ls_u_B (s : ls_St) (l : List Bool) :
    Function.update (ls_toS s) ls_B l = ls_toS { s with B := l } := by
  funext j
  by_cases h : j = ls_B
  · subst h; rw [Function.update_self]; rfl
  · rw [Function.update_of_ne h]; simp [ls_toS, h]

theorem ls_u_C (s : ls_St) (l : List Bool) :
    Function.update (ls_toS s) ls_C l = ls_toS { s with C := l } := by
  funext j
  by_cases h : j = ls_C
  · subst h; rw [Function.update_self]; rfl
  · rw [Function.update_of_ne h]; simp [ls_toS, h]

theorem ls_u_A (s : ls_St) (l : List Bool) :
    Function.update (ls_toS s) ls_A l = ls_toS { s with A := l } := by
  funext j
  by_cases h : j = ls_A
  · subst h; rw [Function.update_self]; rfl
  · rw [Function.update_of_ne h]; simp [ls_toS, h]

theorem ls_u_Y (s : ls_St) (l : List Bool) :
    Function.update (ls_toS s) ls_Y l = ls_toS { s with Y := l } := by
  funext j
  by_cases h : j = ls_Y
  · subst h; rw [Function.update_self]; rfl
  · rw [Function.update_of_ne h]; simp [ls_toS, h]

theorem ls_u_W (s : ls_St) (l : List Bool) :
    Function.update (ls_toS s) ls_W l = ls_toS { s with W := l } := by
  funext j
  by_cases h : j = ls_W
  · subst h; rw [Function.update_self]; rfl
  · rw [Function.update_of_ne h]; simp [ls_toS, h]

theorem ls_u_N (s : ls_St) (l : List Bool) :
    Function.update (ls_toS s) ls_N l = ls_toS { s with N := l } := by
  funext j
  by_cases h : j = ls_N
  · subst h; rw [Function.update_self]; rfl
  · rw [Function.update_of_ne h]; simp [ls_toS, h]

theorem ls_u_T (s : ls_St) (l : List Bool) :
    Function.update (ls_toS s) ls_T l = ls_toS { s with T := l } := by
  funext j
  by_cases h : j = ls_T
  · subst h; rw [Function.update_self]; rfl
  · rw [Function.update_of_ne h]; simp [ls_toS, h]

theorem ls_u_Y1 (s : ls_St) (l : List Bool) :
    Function.update (ls_toS s) ls_Y1 l = ls_toS { s with Y1 := l } := by
  funext j
  by_cases h : j = ls_Y1
  · subst h; rw [Function.update_self]; rfl
  · rw [Function.update_of_ne h]; simp [ls_toS, h]

theorem ls_u_Y2 (s : ls_St) (l : List Bool) :
    Function.update (ls_toS s) ls_Y2 l = ls_toS { s with Y2 := l } := by
  funext j
  by_cases h : j = ls_Y2
  · subst h; rw [Function.update_self]; rfl
  · rw [Function.update_of_ne h]; simp [ls_toS, h]

theorem ls_u_T2 (s : ls_St) (l : List Bool) :
    Function.update (ls_toS s) ls_T2 l = ls_toS { s with T2 := l } := by
  funext j
  by_cases h : j = ls_T2
  · subst h; rw [Function.update_self]; rfl
  · rw [Function.update_of_ne h]; simp [ls_toS, h]

theorem ls_toS_free (s : ls_St) : ∀ j, IFree j → ls_toS s j = [] := by
  intro j hj
  have hn : ∀ K : UK, ¬ IFree K → ¬ j = K := fun K hK hjK => hK (hjK ▸ hj)
  simp only [ls_toS,
    if_neg (hn UK.inp (by decide)),
    if_neg (hn UK.out (by decide)),
    if_neg (hn UK.desc (by decide)),
    if_neg (hn UK.ext (by decide)),
    if_neg (hn UK.clock (by decide)),
    if_neg (hn UK.res (by decide)),
    if_neg (hn ls_E (by decide)),
    if_neg (hn ls_B (by decide)),
    if_neg (hn ls_C (by decide)),
    if_neg (hn ls_A (by decide)),
    if_neg (hn ls_Y (by decide)),
    if_neg (hn ls_W (by decide)),
    if_neg (hn ls_N (by decide)),
    if_neg (hn ls_T (by decide)),
    if_neg (hn ls_Y1 (by decide)),
    if_neg (hn ls_Y2 (by decide)),
    if_neg (hn ls_T2 (by decide))]

def ls_sA : Option (List Bool) → List Bool
  | none => []
  | some _ => [true]

def ls_sY : Option (List Bool) → List Bool
  | none => []
  | some y => y.reverse

abbrev ls_ts (s : ls_St) (desc ext clock res A Y T Y1 Y2 : List Bool) : ls_St :=
  { s with desc := desc, ext := ext, clock := clock, res := res, A := A, Y := Y, T := T,
           Y1 := Y1, Y2 := Y2 }

abbrev ls_ps (E : List Bool) (b : ℕ) (st : Option (List Bool)) (W N : List Bool) : ls_St :=
  { ls_e with E := E, B := u b, A := ls_sA st, Y := ls_sY st, W := W, N := N }

abbrev ls_H (E : List Bool) (i : ℕ) : ls_St := { ls_e with E := E, B := u (2 ^ i), C := [true] }

macro "ls_rec" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp only [
  ls_u_inp, ls_u_out, ls_u_desc, ls_u_ext, ls_u_clock, ls_u_res, ls_u_E, ls_u_B, ls_u_C, ls_u_A,
  ls_u_Y, ls_u_W, ls_u_N, ls_u_T, ls_u_Y1, ls_u_Y2, ls_u_T2, ls_p_inp, ls_p_out, ls_p_desc,
  ls_p_ext, ls_p_clock, ls_p_res, ls_p_E, ls_p_B, ls_p_C, ls_p_A, ls_p_Y, ls_p_W, ls_p_N, ls_p_T,
  ls_p_Y1, ls_p_Y2, ls_p_T2, ls_ts, ls_ps, ls_H, ls_e, List.append_nil, List.nil_append,
  List.reverse_reverse, List.reverse_nil] $[$loc]?)

theorem ls_simOut (S : ∀ k : UK, List (BΓ UK k)) (c : Cfg) :
    simOut S c = Function.update (Function.update (Function.update S UK.ext []) UK.clock [])
      UK.res (resBits c) := by
  funext j
  by_cases h1 : j = UK.res
  · subst h1; simp [simOut, show UK.res ≠ UK.ext by decide, show UK.res ≠ UK.clock by decide]
  · by_cases h2 : j = UK.ext
    · aesop
    · by_cases h3 : j = UK.clock
      · subst h3; simp [simOut, show UK.clock ≠ UK.res by decide]
      · simp [simOut, h1, h2, h3]

theorem ls_simOut_toS (s : ls_St) (c : Cfg) :
    simOut (ls_toS s) c = ls_toS { s with ext := [], clock := [], res := resBits c } := by
  rw [ls_simOut]; ls_rec

def ls_VH (vcode : List Bool) (V : List Bool × List Bool → Bool) (cV qV : ℕ) : Prop :=
  ∀ x y : List Bool, HaltsWithin (ofWord vcode) (pairCode x y)
    (cV * (x.length + y.length + 1) ^ qV) [bitCode (V (x, y))]

def ls_RF (I : Simulator) (Q : ℕ) : ℕ := I.a * (Q + 1) ^ I.d

def ls_R (I : Simulator) (Q : ℕ) : ℕ := ls_RF I Q * ls_mp I.F

def ls_RH (I : Simulator) (vl cV qV Q : ℕ) : ℕ :=
  I.a * (vl + Q + 4 * ls_R I Q + cV * (Q + ls_R I Q + 1) ^ qV + 1) ^ I.d

def ls_TC (I : Simulator) (vl cV qV Q : ℕ) : ℕ :=
  16 * (Q + ls_R I Q + vl) + ls_RF I Q + ls_RH I vl cV qV Q + 64

theorem ls_RF_mono (I : Simulator) {Q Q' : ℕ} (h : Q ≤ Q') : ls_RF I Q ≤ ls_RF I Q' :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem ls_R_mono (I : Simulator) {Q Q' : ℕ} (h : Q ≤ Q') : ls_R I Q ≤ ls_R I Q' :=
  Nat.mul_le_mul_right _ (ls_RF_mono I h)

theorem ls_RH_mono (I : Simulator) (vl cV qV : ℕ) {Q Q' : ℕ} (h : Q ≤ Q') :
    ls_RH I vl cV qV Q ≤ ls_RH I vl cV qV Q' := by
  have h1 := ls_R_mono I h
  have h2 : (Q + ls_R I Q + 1) ^ qV ≤ (Q' + ls_R I Q' + 1) ^ qV := Nat.pow_le_pow_left (by omega) _
  have h3 := Nat.mul_le_mul_left cV h2
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem ls_TC_mono (I : Simulator) (vl cV qV : ℕ) {Q Q' : ℕ} (h : Q ≤ Q') :
    ls_TC I vl cV qV Q ≤ ls_TC I vl cV qV Q' := by
  have h1 := ls_R_mono I h
  have h2 := ls_RF_mono I h
  have h3 := ls_RH_mono I vl cV qV h
  unfold ls_TC
  omega

abbrev ls_skip : Block UK (Option Bool) := blk (.load (fun _ => none) .halt)

abbrev ls_guard (F : Block UK (Option Bool)) : Block UK (Option Bool) :=
  seq (blk (.peek ls_A (fun _ o => o) .halt)) (br F ls_skip)

theorem ls_run_guard_go (F : Block UK (Option Bool)) (s s' : ls_St) (hA : s.A = [])
    (v : Option Bool) (c : ℕ) (h : RunsLe F none (ls_toS s) none (ls_toS s') c) :
    RunsLe (ls_guard F) v (ls_toS s) none (ls_toS s') (c + 2) := by
  have h0 : RunsLe (blk (.peek ls_A (fun _ o => o) .halt) : Block UK (Option Bool)) v
      (ls_toS s) none (ls_toS s) 1 := by
    refine RunsLe.blk ?_
    simp only [TM2.stepAux, ls_p_A, hA, List.head?_nil]
  exact (h0.seq (ls_brN h)).mono (by omega)

theorem ls_run_guard_skip (F : Block UK (Option Bool)) (s : ls_St) (hA : s.A = [true])
    (v : Option Bool) : RunsLe (ls_guard F) v (ls_toS s) none (ls_toS s) 3 := by
  have h0 : RunsLe (blk (.peek ls_A (fun _ o => o) .halt) : Block UK (Option Bool)) v
      (ls_toS s) (some true) (ls_toS s) 1 := by
    refine RunsLe.blk ?_
    simp only [TM2.stepAux, ls_p_A, hA, List.head?_cons]
  exact h0.seq (RunsLe.brT (RunsLe.blk rfl))

theorem ls_run_pushBits (k : UK) (bs : List Bool) (s : ls_St) (v : Option Bool) :
    RunsLe (blk (pushBits k bs)) v (ls_toS s) none
      (Function.update (ls_toS s) k (bs.reverse ++ ls_toS s k)) 1 :=
  RunsLe.blk (stepAux_pushBits k bs v (ls_toS s))

abbrev ls_pop1 (k : UK) : TM2.Stmt (BΓ UK) Unit (Option Bool) := .pop k (fun _ o => o) .halt

theorem ls_run_pop1 (k : UK) (s : ls_St) (v : Option Bool) :
    RunsLe (blk (ls_pop1 k)) v (ls_toS s) (ls_toS s k).head?
      (Function.update (ls_toS s) k (ls_toS s k).tail) 1 :=
  RunsLe.blk rfl

abbrev ls_pop2 : TM2.Stmt (BΓ UK) Unit (Option Bool) :=
  .pop UK.res (fun _ _ => none) (.pop UK.res (fun _ o => o) .halt)

abbrev ls_raise : TM2.Stmt (BΓ UK) Unit (Option Bool) :=
  .pop UK.res (fun _ _ => none) (.push ls_A (fun _ => true) (.load (fun _ => none) .halt))

abbrev ls_accept : Block UK (Option Bool) := seq (blk ls_raise) (mvBits ls_Y2 ls_Y)

def ls_ver (I : Simulator) (vcode : List Bool) : Block UK (Option Bool) :=
  seq (ls_dec UK.res ls_Y1)
  (seq (ls_encK ls_Y1 UK.ext ls_Y2 (fun b => 2 + bitCode b))
  (seq (Search.SC.cpBits ls_E UK.ext ls_T)
  (seq (blk (pushBits UK.desc vcode.reverse))
  (seq I.H
  (seq (clr UK.desc)
  (seq (blk ls_pop2)
  (br (clr ls_Y2) ls_accept)))))))

def ls_core (I : Simulator) (vcode : List Bool) : Block UK (Option Bool) :=
  seq (Search.SC.cpBits ls_E UK.ext ls_T)
  (seq I.F
  (seq (clr UK.desc)
  (seq (blk (ls_pop1 UK.res))
  (br ls_skip (ls_ver I vcode)))))

theorem ls_run_ver (I : Simulator) (vcode : List Bool) (V : List Bool × List Bool → Bool)
    (cV qV : ℕ) (hV : ls_VH vcode V cV qV) (x : List Bool) (o : List ℕ) (s : ls_St)
    (hE : s.E = ulist (x.map bitCode)) (v : Option Bool) :
    RunsLe (ls_ver I vcode) v (ls_toS (ls_ts s [] [] [] (ulist o) [] [] [] [] [])) none
      (ls_toS (ls_ts s [] [] [] []
        (ls_sA (if V (x, decodeBits o) = true then some (decodeBits o) else none))
        (ls_sY (if V (x, decodeBits o) = true then some (decodeBits o) else none)) [] [] []))
      (8 * (ulist o).length + 4 * s.E.length + 2 * vcode.length + 10 +
        I.a * (vcode.length + (ulist (pairCode x (decodeBits o))).length +
          cV * (x.length + (decodeBits o).length + 1) ^ qV + 1) ^ I.d) := by
  have hyo : (decodeBits o).length ≤ (ulist o).length := by
    simp only [decodeBits, List.length_map]; exact ls_len_le_ulist o
  have ha : RunsLe (ls_dec UK.res ls_Y1) v (ls_toS (ls_ts s [] [] [] (ulist o) [] [] [] [] []))
      none (ls_toS (ls_ts s [] [] [] [] [] [] [] (decodeBits o).reverse []))
      (3 * (ulist o).length + 1) := by
    have h := ls_runs_dec (a := UK.res) (y := ls_Y1) (by decide) o v
      (ls_toS (ls_ts s [] [] [] (ulist o) [] [] [] [] [])) rfl
    ls_rec at h
    exact h
  have hb : RunsLe (ls_encK ls_Y1 UK.ext ls_Y2 (fun b => 2 + bitCode b)) none
      (ls_toS (ls_ts s [] [] [] [] [] [] [] (decodeBits o).reverse [])) none
      (ls_toS (ls_ts s [] (ulist ((decodeBits o).map fun b => 2 + bitCode b)) [] [] [] [] [] []
        (decodeBits o)))
      (3 * (decodeBits o).length + 1) := by
    have h := ls_runs_encK (a := ls_Y1) (o := UK.ext) (k := ls_Y2) (by decide) (by decide)
      (by decide) (fun b => 2 + bitCode b) (decodeBits o).reverse none
      (ls_toS (ls_ts s [] [] [] [] [] [] [] (decodeBits o).reverse [])) rfl
    ls_rec at h
    grind
  have hc : RunsLe (Search.SC.cpBits ls_E UK.ext ls_T) none
      (ls_toS (ls_ts s [] (ulist ((decodeBits o).map fun b => 2 + bitCode b)) [] [] [] [] [] []
        (decodeBits o))) none
      (ls_toS (ls_ts s [] (s.E ++ ulist ((decodeBits o).map fun b => 2 + bitCode b)) [] [] [] []
        [] [] (decodeBits o)))
      (4 * s.E.length + 2) := by
    have h := Search.SC.runs_cpBits (a := ls_E) (b := UK.ext) (t := ls_T) (by decide) (by decide)
      (by decide) s.E none
      (ls_toS (ls_ts s [] (ulist ((decodeBits o).map fun b => 2 + bitCode b)) [] [] [] [] [] []
        (decodeBits o))) rfl rfl
    ls_rec at h
    exact h
  have hd : RunsLe (blk (pushBits UK.desc vcode.reverse)) none
      (ls_toS (ls_ts s [] (s.E ++ ulist ((decodeBits o).map fun b => 2 + bitCode b)) [] [] [] []
        [] [] (decodeBits o))) none
      (ls_toS (ls_ts s vcode (s.E ++ ulist ((decodeBits o).map fun b => 2 + bitCode b)) [] [] []
        [] [] [] (decodeBits o))) 1 := by
    have h := ls_run_pushBits UK.desc vcode.reverse
      (ls_ts s [] (s.E ++ ulist ((decodeBits o).map fun b => 2 + bitCode b)) [] [] [] [] [] []
        (decodeBits o)) none
    ls_rec at h
    exact h
  have hpc : ulist (pairCode x (decodeBits o)) =
      s.E ++ ulist ((decodeBits o).map fun b => 2 + bitCode b) := by
    rw [hE, pairCode, ls_ulist_append]
  obtain ⟨hH1, hH2⟩ := hV x (decodeBits o)
  obtain ⟨tH, htH, hrH⟩ := I.H_spec
    (ls_toS (ls_ts s vcode (s.E ++ ulist ((decodeBits o).map fun b => 2 + bitCode b)) [] [] [] []
      [] [] (decodeBits o))) vcode (pairCode x (decodeBits o))
    (cV * (x.length + (decodeBits o).length + 1) ^ qV) rfl hpc.symm rfl rfl (ls_toS_free _) hH1
  rw [ls_simOut_toS] at hrH
  cases hv : V (x, decodeBits o)
  · have hrb : resBits (runFor (ofWord vcode) (pairCode x (decodeBits o))
        (cV * (x.length + (decodeBits o).length + 1) ^ qV)) = [true, false] := by
      simp [resBits, hH1, hH2, hv, ulist, wNum, bitCode]
    rw [hrb] at hrH
    have he : RunsLe I.H none
        (ls_toS (ls_ts s vcode (s.E ++ ulist ((decodeBits o).map fun b => 2 + bitCode b)) [] [] []
          [] [] [] (decodeBits o))) none
        (ls_toS (ls_ts s vcode [] [] [true, false] [] [] [] [] (decodeBits o))) tH :=
      ⟨tH, le_rfl, hrH⟩
    have hf : RunsLe (clr UK.desc) none
        (ls_toS (ls_ts s vcode [] [] [true, false] [] [] [] [] (decodeBits o))) none
        (ls_toS (ls_ts s [] [] [] [true, false] [] [] [] [] (decodeBits o)))
        (2 * vcode.length + 1) := by
      have h := runs_clr UK.desc vcode none
        (ls_toS (ls_ts s vcode [] [] [true, false] [] [] [] [] (decodeBits o))) rfl
      ls_rec at h
      exact h
    have hg : RunsLe (blk ls_pop2) none
        (ls_toS (ls_ts s [] [] [] [true, false] [] [] [] [] (decodeBits o))) (some false)
        (ls_toS (ls_ts s [] [] [] [] [] [] [] [] (decodeBits o))) 1 := by
      refine RunsLe.blk ?_
      simp only [TM2.stepAux, ls_p_res, ls_u_res, ls_ts, List.head?_cons, List.tail_cons]
    have hh : RunsLe (br (clr ls_Y2) ls_accept) (some false)
        (ls_toS (ls_ts s [] [] [] [] [] [] [] [] (decodeBits o))) none
        (ls_toS (ls_ts s [] [] [] [] [] [] [] [] [])) (2 * (decodeBits o).length + 1 + 1) := by
      refine RunsLe.brF ?_
      have h := runs_clr ls_Y2 (decodeBits o) (some false)
        (ls_toS (ls_ts s [] [] [] [] [] [] [] [] (decodeBits o))) rfl
      ls_rec at h
      exact h
    refine (ha.seq (hb.seq (hc.seq (hd.seq (he.seq (hf.seq (hg.seq hh))))))).mono ?_
    omega
  · have hrb : resBits (runFor (ofWord vcode) (pairCode x (decodeBits o))
        (cV * (x.length + (decodeBits o).length + 1) ^ qV)) = [true, true, false] := by
      simp [resBits, hH1, hH2, hv, ulist, wNum, bitCode]
    rw [hrb] at hrH
    have he : RunsLe I.H none
        (ls_toS (ls_ts s vcode (s.E ++ ulist ((decodeBits o).map fun b => 2 + bitCode b)) [] [] []
          [] [] [] (decodeBits o))) none
        (ls_toS (ls_ts s vcode [] [] [true, true, false] [] [] [] [] (decodeBits o))) tH :=
      ⟨tH, le_rfl, hrH⟩
    have hf : RunsLe (clr UK.desc) none
        (ls_toS (ls_ts s vcode [] [] [true, true, false] [] [] [] [] (decodeBits o))) none
        (ls_toS (ls_ts s [] [] [] [true, true, false] [] [] [] [] (decodeBits o)))
        (2 * vcode.length + 1) := by
      have h := runs_clr UK.desc vcode none
        (ls_toS (ls_ts s vcode [] [] [true, true, false] [] [] [] [] (decodeBits o))) rfl
      ls_rec at h
      exact h
    have hg : RunsLe (blk ls_pop2) none
        (ls_toS (ls_ts s [] [] [] [true, true, false] [] [] [] [] (decodeBits o))) (some true)
        (ls_toS (ls_ts s [] [] [] [false] [] [] [] [] (decodeBits o))) 1 := by
      refine RunsLe.blk ?_
      simp only [TM2.stepAux, ls_p_res, ls_u_res, ls_ts, List.head?_cons, List.tail_cons]
    have h1 : RunsLe (blk ls_raise) (some true)
        (ls_toS (ls_ts s [] [] [] [false] [] [] [] [] (decodeBits o))) none
        (ls_toS (ls_ts s [] [] [] [] [true] [] [] [] (decodeBits o))) 1 := by
      refine RunsLe.blk ?_
      simp only [TM2.stepAux, ls_p_res, ls_p_A, ls_u_res, ls_u_A, ls_ts, List.tail_cons]
    have h2 := runs_mvBits (a := ls_Y2) (b := ls_Y) (by decide) (decodeBits o) none
      (ls_toS (ls_ts s [] [] [] [] [true] [] [] [] (decodeBits o))) rfl
    ls_rec at h2
    have hh : RunsLe (br (clr ls_Y2) ls_accept) (some true)
        (ls_toS (ls_ts s [] [] [] [false] [] [] [] [] (decodeBits o))) none
        (ls_toS (ls_ts s [] [] [] [] [true] (decodeBits o).reverse [] [] []))
        (1 + (2 * (decodeBits o).length + 1) + 1) :=
      RunsLe.brT (h1.seq h2)
    refine (ha.seq (hb.seq (hc.seq (hd.seq (he.seq (hf.seq (hg.seq hh))))))).mono ?_
    omega

theorem ls_run_core (I : Simulator) (vcode : List Bool) (V : List Bool × List Bool → Bool)
    (cV qV : ℕ) (hV : ls_VH vcode V cV qV) (x p : List Bool) (f : ℕ) (s : ls_St)
    (hE : s.E = ulist (x.map bitCode)) (v : Option Bool) :
    RunsLe (ls_core I vcode) v (ls_toS (ls_ts s p [] (u f) [] [] [] [] [] [])) none
      (ls_toS (ls_ts s [] [] [] [] (ls_sA (ls_acc V x p f)) (ls_sY (ls_acc V x p f)) [] [] []))
      (ls_TC I vcode.length cV qV (p.length + s.E.length + f)) := by
  have h1 : RunsLe (Search.SC.cpBits ls_E UK.ext ls_T) v
      (ls_toS (ls_ts s p [] (u f) [] [] [] [] [] [])) none
      (ls_toS (ls_ts s p s.E (u f) [] [] [] [] [] [])) (4 * s.E.length + 2) := by
    have h := Search.SC.runs_cpBits (a := ls_E) (b := UK.ext) (t := ls_T) (by decide) (by decide)
      (by decide) s.E v (ls_toS (ls_ts s p [] (u f) [] [] [] [] [] [])) rfl rfl
    ls_rec at h
    exact h
  obtain ⟨tF, htF, hrF⟩ := I.F_spec (ls_toS (ls_ts s p s.E (u f) [] [] [] [] [] [])) p
    (x.map bitCode) f rfl hE rfl rfl (ls_toS_free _)
  have hlen := ls_runs_len hrF UK.res
  rw [ls_simOut_toS] at hrF hlen
  have hlen' : (resBits (runFor (ofWord p) (x.map bitCode) f)).length ≤ tF * ls_mp I.F := by
    simp_all
  have h2 : RunsLe I.F none (ls_toS (ls_ts s p s.E (u f) [] [] [] [] [] [])) none
      (ls_toS (ls_ts s p [] [] (resBits (runFor (ofWord p) (x.map bitCode) f)) [] [] [] [] []))
      tF := ⟨tF, le_rfl, hrF⟩
  have h3 : RunsLe (clr UK.desc) none
      (ls_toS (ls_ts s p [] [] (resBits (runFor (ofWord p) (x.map bitCode) f)) [] [] [] [] []))
      none
      (ls_toS (ls_ts s [] [] [] (resBits (runFor (ofWord p) (x.map bitCode) f)) [] [] [] [] []))
      (2 * p.length + 1) := by
    have h := runs_clr UK.desc p none
      (ls_toS (ls_ts s p [] [] (resBits (runFor (ofWord p) (x.map bitCode) f)) [] [] [] [] []))
      rfl
    ls_rec at h
    exact h
  have hTF : tF ≤ ls_RF I (p.length + s.E.length + f) := by aesop
  have hR : (resBits (runFor (ofWord p) (x.map bitCode) f)).length ≤
      ls_R I (p.length + s.E.length + f) :=
    hlen'.trans (Nat.mul_le_mul_right _ hTF)
  rcases hpc : (runFor (ofWord p) (x.map bitCode) f).pc with _ | n
  · have hrb : resBits (runFor (ofWord p) (x.map bitCode) f) =
        true :: ulist ((runFor (ofWord p) (x.map bitCode) f).stk 1) := by
      simp [resBits, hpc]
    have hacc : ls_acc V x p f =
        if V (x, decodeBits ((runFor (ofWord p) (x.map bitCode) f).stk 1)) = true then
          some (decodeBits ((runFor (ofWord p) (x.map bitCode) f).stk 1)) else none := by
      unfold ls_acc; simp [hpc]
    rw [hrb] at h3 hR
    rw [hrb] at h2
    rw [hacc]
    generalize (runFor (ofWord p) (x.map bitCode) f).stk 1 = o at h2 h3 hR ⊢
    have h4 : RunsLe (blk (ls_pop1 UK.res)) none
        (ls_toS (ls_ts s [] [] [] (true :: ulist o) [] [] [] [] [])) (some true)
        (ls_toS (ls_ts s [] [] [] (ulist o) [] [] [] [] [])) 1 := by
      have h := ls_run_pop1 UK.res (ls_ts s [] [] [] (true :: ulist o) [] [] [] [] []) none
      ls_rec at h
      grind
    have h5 := ls_run_ver I vcode V cV qV hV x o s hE (some true)
    have h6 := RunsLe.brT (F₀ := ls_skip) h5
    refine (h1.seq (h2.seq (h3.seq (h4.seq h6)))).mono ?_
    have hx := (ls_ulist_bits_len x).1
    rw [← hE] at hx
    have hy : (decodeBits o).length ≤ (ulist o).length := by
      simp only [decodeBits, List.length_map]; exact ls_len_le_ulist o
    have hR' : (ulist o).length + 1 ≤ ls_R I (p.length + s.E.length + f) := by omega
    have hpl :
        (ulist (pairCode x (decodeBits o))).length ≤ s.E.length + 4 * (decodeBits o).length := by
      rw [pairCode, ls_ulist_append, List.length_append, ← hE]
      have := ls_ulist_out_len (decodeBits o)
      omega
    have hHB : I.a * (vcode.length + (ulist (pairCode x (decodeBits o))).length +
        cV * (x.length + (decodeBits o).length + 1) ^ qV + 1) ^ I.d ≤
        ls_RH I vcode.length cV qV (p.length + s.E.length + f) := by
      unfold ls_RH
      apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_left
      have e1 : (x.length + (decodeBits o).length + 1) ^ qV ≤
          (p.length + s.E.length + f + ls_R I (p.length + s.E.length + f) + 1) ^ qV :=
        Nat.pow_le_pow_left (by omega) _
      have e2 := Nat.mul_le_mul_left cV e1
      omega
    unfold ls_TC
    omega
  · have hrb : resBits (runFor (ofWord p) (x.map bitCode) f) = [false] := by
      simp [resBits, hpc]
    have hacc : ls_acc V x p f = none := by
      unfold ls_acc; simp [hpc]
    rw [hrb] at h2 h3
    rw [hacc]
    have h4 : RunsLe (blk (ls_pop1 UK.res)) none
        (ls_toS (ls_ts s [] [] [] [false] [] [] [] [] [])) (some false)
        (ls_toS (ls_ts s [] [] [] [] [] [] [] [] [])) 1 := by
      have h := ls_run_pop1 UK.res (ls_ts s [] [] [] [false] [] [] [] [] []) none
      ls_rec at h
      grind
    have h5 : RunsLe (br ls_skip (ls_ver I vcode)) (some false)
        (ls_toS (ls_ts s [] [] [] [] [] [] [] [] [])) none
        (ls_toS (ls_ts s [] [] [] [] [] [] [] [] [])) 2 := RunsLe.brF (RunsLe.blk rfl)
    refine (h1.seq (h2.seq (h3.seq (h4.seq h5)))).mono ?_
    unfold ls_TC
    omega

def ls_tryD (I : Simulator) (vcode : List Bool) : Block UK (Option Bool) :=
  ls_guard (seq (Search.SC.cpBits ls_W UK.desc ls_T)
    (seq (cp ls_B UK.clock ls_T) (ls_core I vcode)))

theorem ls_run_tryD (I : Simulator) (vcode : List Bool) (V : List Bool × List Bool → Bool)
    (cV qV : ℕ) (hV : ls_VH vcode V cV qV) (x E : List Bool) (hE : E = ulist (x.map bitCode))
    (b : ℕ) (W N : List Bool) (st : Option (List Bool)) (v : Option Bool) :
    RunsLe (ls_tryD I vcode) v (ls_toS (ls_ps E b st W N)) none
      (ls_toS (ls_ps E b (ls_stp V x st (W, b)) W N))
      (4 * W.length + 4 * b + 8 + ls_TC I vcode.length cV qV (W.length + E.length + b)) := by
  cases st with
  | some y => exact (ls_run_guard_skip _ (ls_ps E b (some y) W N) rfl v).mono (by omega)
  | none =>
      have i1 : RunsLe (Search.SC.cpBits ls_W UK.desc ls_T) none (ls_toS (ls_ps E b none W N))
          none (ls_toS (ls_ts (ls_ps E b none W N) W [] [] [] [] [] [] [] []))
          (4 * W.length + 2) := by
        have h := Search.SC.runs_cpBits (a := ls_W) (b := UK.desc) (t := ls_T) (by decide)
          (by decide) (by decide) W none (ls_toS (ls_ps E b none W N)) rfl rfl
        ls_rec at h
        exact h
      have i2 : RunsLe (cp ls_B UK.clock ls_T) none
          (ls_toS (ls_ts (ls_ps E b none W N) W [] [] [] [] [] [] [] [])) none
          (ls_toS (ls_ts (ls_ps E b none W N) W [] (u b) [] [] [] [] [] [])) (4 * b + 2) := by
        have h := runs_cp (a := ls_B) (b := UK.clock) (t := ls_T) (by decide) (by decide)
          (by decide) b none (ls_toS (ls_ts (ls_ps E b none W N) W [] [] [] [] [] [] [] [])) rfl
          rfl
        ls_rec at h
        exact h
      have i3 : RunsLe (ls_core I vcode) none
          (ls_toS (ls_ts (ls_ps E b none W N) W [] (u b) [] [] [] [] [] [])) none
          (ls_toS (ls_ps E b (ls_acc V x W b) W N))
          (ls_TC I vcode.length cV qV (W.length + E.length + b)) :=
        ls_run_core I vcode V cV qV hV x W b (ls_ps E b none W N) hE none
      exact (ls_run_guard_go _ (ls_ps E b none W N) _ rfl v _ (i1.seq (i2.seq i3))).mono
        (by omega)

abbrev ls_dloop (I : Simulator) (vcode : List Bool) : Block UK (Option Bool) :=
  loop (popTest ls_N) (seq (ls_tryD I vcode) (ls_succW ls_W ls_T))

theorem ls_run_dloop (I : Simulator) (vcode : List Bool) (V : List Bool × List Bool → Bool)
    (cV qV : ℕ) (hV : ls_VH vcode V cV qV) (x E : List Bool) (hE : E = ulist (x.map bitCode))
    (b : ℕ) : ∀ (m k : ℕ) (st : Option (List Bool)) (v : Option Bool), k + m ≤ b * 2 →
      RunsLe (ls_dloop I vcode) v (ls_toS (ls_ps E b st (ls_wd k) (u m))) none
        (ls_toS (ls_ps E b (((List.range' k m).map fun n => (ls_wd n, b)).foldl (ls_stp V x) st)
          (ls_wd (k + m)) []))
        (m * (20 * b + 16 + ls_TC I vcode.length cV qV (3 * b + E.length)) + 1)
  | 0, k, st, v, _ => by
      have h := RunsLe.exit (body := seq (ls_tryD I vcode) (ls_succW ls_W ls_T))
        (popTest_none ls_N v (ls_toS (ls_ps E b st (ls_wd k) (u 0))) rfl)
      exact h.mono (by simp)
  | m + 1, k, st, v, hk => by
      have h0 := popTest_some ls_N v (ls_toS (ls_ps E b st (ls_wd k) (u (m + 1)))) true (u m) rfl
      rw [ls_u_N] at h0
      have h1 := ls_run_tryD I vcode V cV qV hV x E hE b (ls_wd k) (u m) st (some true)
      have h2 : RunsLe (ls_succW ls_W ls_T) none
          (ls_toS (ls_ps E b (ls_stp V x st (ls_wd k, b)) (ls_wd k) (u m))) none
          (ls_toS (ls_ps E b (ls_stp V x st (ls_wd k, b)) (ls_wd (k + 1)) (u m)))
          (4 * (ls_wd k).length + 4) := by
        have h := ls_runs_succW (w := ls_W) (t := ls_T) (by decide) (ls_wd k) none
          (ls_toS (ls_ps E b (ls_stp V x st (ls_wd k, b)) (ls_wd k) (u m))) rfl rfl
        ls_rec at h
        rw [show ls_succ (ls_wd k) = ls_wd (k + 1) from
          (Function.iterate_succ_apply' ls_succ k []).symm] at h
        exact h
      have ih := ls_run_dloop I vcode V cV qV hV x E hE b m (k + 1) (ls_stp V x st (ls_wd k, b))
        none (by omega)
      have hwl := ls_wd_len k
      have hm := ls_TC_mono I vcode.length cV qV
        (show (ls_wd k).length + E.length + b ≤ 3 * b + E.length by omega)
      rw [show k + (m + 1) = k + 1 + m by omega]
      refine (RunsLe.iter h0 (h1.seq h2) ih).mono ?_
      grind

def ls_enum (I : Simulator) (vcode : List Bool) : Block UK (Option Bool) :=
  seq (cp ls_B ls_T2 ls_T) (seq (Search.SC.scale ls_T2 ls_N 2) (seq (ls_dloop I vcode) (clr ls_W)))

theorem ls_run_enum (I : Simulator) (vcode : List Bool) (V : List Bool × List Bool → Bool)
    (cV qV : ℕ) (hV : ls_VH vcode V cV qV) (x E : List Bool) (hE : E = ulist (x.map bitCode))
    (b : ℕ) (st : Option (List Bool)) (v : Option Bool) :
    RunsLe (ls_enum I vcode) v (ls_toS (ls_ps E b st [] [])) none
      (ls_toS (ls_ps E b (((List.range' 0 (b * 2)).map fun n => (ls_wd n, b)).foldl
        (ls_stp V x) st) [] []))
      (b * 2 * (20 * b + 16 + ls_TC I vcode.length cV qV (3 * b + E.length)) + 10 * b + 6) := by
  have i1 : RunsLe (cp ls_B ls_T2 ls_T) v (ls_toS (ls_ps E b st [] [])) none
      (ls_toS { ls_ps E b st [] [] with T2 := u b }) (4 * b + 2) := by
    have h := runs_cp (a := ls_B) (b := ls_T2) (t := ls_T) (by decide) (by decide) (by decide) b
      v (ls_toS (ls_ps E b st [] [])) rfl rfl
    ls_rec at h
    exact h
  have i2 : RunsLe (Search.SC.scale ls_T2 ls_N 2) none
      (ls_toS { ls_ps E b st [] [] with T2 := u b }) none
      (ls_toS (ls_ps E b st (ls_wd 0) (u (b * 2)))) (2 * b + 1) := by
    have h := Search.SC.runs_scale (a := ls_T2) (b := ls_N) (by decide) 2 b none
      (ls_toS { ls_ps E b st [] [] with T2 := u b }) rfl
    ls_rec at h
    exact h
  have i3 := ls_run_dloop I vcode V cV qV hV x E hE b (b * 2) 0 st none (by omega)
  have i4 : ∀ st' : Option (List Bool), RunsLe (clr ls_W) none
      (ls_toS (ls_ps E b st' (ls_wd (0 + b * 2)) [])) none (ls_toS (ls_ps E b st' [] []))
      (2 * (ls_wd (0 + b * 2)).length + 1) := by
    intro st'
    have h := runs_clr ls_W (ls_wd (0 + b * 2)) none (ls_toS (ls_ps E b st' (ls_wd (0 + b * 2)) []))
      rfl
    ls_rec at h
    exact h
  have hl := ls_wd_len (0 + b * 2)
  exact (i1.seq (i2.seq (i3.seq (i4 _)))).mono (by omega)

def ls_phaseF (I : Simulator) (vcode : List Bool) : Block UK (Option Bool) :=
  ls_enum I vcode

def ls_cands (b : ℕ) : List (List Bool × ℕ) :=
  (List.range' 0 (b * 2)).map fun n => (ls_wd n, b)

def ls_out (V : List Bool × List Bool → Bool) (x : List Bool) (b : ℕ) : Option (List Bool) :=
  (ls_cands b).foldl (ls_stp V x) none

def ls_PB0 (I : Simulator) (vl cV qV : ℕ) (e b : ℕ) : ℕ :=
  b * 2 * (20 * b + 16 + ls_TC I vl cV qV (3 * b + e)) + 10 * b + 6

theorem ls_run_phase (I : Simulator) (vcode : List Bool) (V : List Bool × List Bool → Bool)
    (cV qV : ℕ) (hV : ls_VH vcode V cV qV) (x E : List Bool) (hE : E = ulist (x.map bitCode))
    (b : ℕ) (v : Option Bool) :
    RunsLe (ls_phaseF I vcode) v (ls_toS (ls_ps E b none [] [])) none
      (ls_toS (ls_ps E b (ls_out V x b) [] []))
      (ls_PB0 I vcode.length cV qV E.length b) := by
  unfold ls_phaseF ls_out ls_cands ls_PB0
  exact ls_run_enum I vcode V cV qV hV x E hE b none v

theorem ls_out_sound {V : List Bool × List Bool → Bool} {x : List Bool} {b : ℕ} {y : List Bool}
    (h : ls_out V x b = some y) : V (x, y) = true ∧ y.length ≤ b := by
  refine ls_fold_sound V x (fun y => V (x, y) = true ∧ y.length ≤ b) (ls_cands b) none
    (fun _ h => by cases h) ?_ y h
  intro c hc y' hy'
  obtain ⟨hv, hl⟩ := ls_acc_sound hy'
  refine ⟨hv, le_trans hl ?_⟩
  simp only [ls_cands, List.mem_map] at hc
  grind

theorem ls_out_some {V : List Bool × List Bool → Bool} {x : List Bool}
    {b : ℕ} {c : List Bool × ℕ} (hc : c ∈ ls_cands b)
    (h : (ls_acc V x c.1 c.2).isSome) : (ls_out V x b).isSome :=
  ls_fold_some V x (ls_cands b) none (Or.inr ⟨c, hc, h⟩)

theorem ls_mem_word {b : ℕ} {p : List Bool} (h : ls_num p < b * 2) :
    (p, b) ∈ ls_cands b := by
  refine List.mem_map.2 ⟨ls_num p, ?_, by rw [ls_wd_num]⟩
  simp only [List.mem_range'_1]; omega

def ls_next : Block UK (Option Bool) :=
  seq (Search.SC.scale ls_B ls_T2 2) (seq (mv ls_T2 ls_B) (blk (push1 ls_C)))

def ls_finish : Block UK (Option Bool) :=
  seq (mvBits ls_Y UK.out) (seq (clr ls_E) (clr ls_B))

def ls_body (I : Simulator) (vcode : List Bool) : Block UK (Option Bool) :=
  seq (ls_phaseF I vcode) (seq (blk (ls_pop1 ls_A)) (br ls_next ls_finish))

theorem ls_H_succ (E : List Bool) (i : ℕ) :
    ls_toS (ls_H E (i + 1)) = ls_toS { ls_e with E := E, B := u (2 ^ i * 2), C := [true] } := by rfl

theorem ls_run_body_none (I : Simulator) (vcode : List Bool) (V : List Bool × List Bool → Bool)
    (cV qV : ℕ) (hV : ls_VH vcode V cV qV) (x E : List Bool) (hE : E = ulist (x.map bitCode))
    (i : ℕ) (h : ls_out V x (2 ^ i) = none) (v : Option Bool) :
    RunsLe (ls_body I vcode) v (ls_toS (ls_ps E (2 ^ i) none [] [])) none
      (ls_toS (ls_H E (i + 1)))
      (ls_PB0 I vcode.length cV qV E.length (2 ^ i) + 6 * 2 ^ i + 6) := by
  have h1 := ls_run_phase I vcode V cV qV hV x E hE (2 ^ i) v
  rw [h] at h1
  have h2 : RunsLe (blk (ls_pop1 ls_A)) none (ls_toS (ls_ps E (2 ^ i) none [] [])) none
      (ls_toS (ls_ps E (2 ^ i) none [] [])) 1 := by
    have h := ls_run_pop1 ls_A (ls_ps E (2 ^ i) none [] []) none
    ls_rec at h
    aesop
  have a1 := Search.SC.runs_scale (a := ls_B) (b := ls_T2) (by decide) 2 (2 ^ i) none
    (ls_toS (ls_ps E (2 ^ i) none [] [])) rfl
  ls_rec at a1
  have a2 := runs_mv (a := ls_T2) (b := ls_B) (by decide) (2 ^ i * 2) none
    (ls_toS { ls_ps E (2 ^ i) none [] [] with B := [], T2 := u (2 ^ i * 2) }) rfl
  ls_rec at a2
  have a3 := RunsLe.blk (stepAux_push1 ls_C none
    (ls_toS { ls_ps E (2 ^ i) none [] [] with B := u (2 ^ i * 2) }))
  ls_rec at a3
  have h3 : RunsLe ls_next none (ls_toS (ls_ps E (2 ^ i) none [] [])) none
      (ls_toS { ls_e with E := E, B := u (2 ^ i * 2), C := [true] }) (6 * 2 ^ i + 3) :=
    (a1.seq (a2.seq a3)).mono (by omega)
  rw [ls_H_succ]
  exact (h1.seq (h2.seq (ls_brN h3))).mono (by omega)

theorem ls_run_body_some (I : Simulator) (vcode : List Bool) (V : List Bool × List Bool → Bool)
    (cV qV : ℕ) (hV : ls_VH vcode V cV qV) (x E : List Bool) (hE : E = ulist (x.map bitCode))
    (i : ℕ) (y : List Bool) (h : ls_out V x (2 ^ i) = some y) (v : Option Bool) :
    RunsLe (ls_body I vcode) v (ls_toS (ls_ps E (2 ^ i) none [] [])) none
      (ls_toS { ls_e with out := y })
      (ls_PB0 I vcode.length cV qV E.length (2 ^ i) + 2 * y.length + 2 * E.length +
        2 * 2 ^ i + 6) := by
  have h1 := ls_run_phase I vcode V cV qV hV x E hE (2 ^ i) v
  rw [h] at h1
  have h2 : RunsLe (blk (ls_pop1 ls_A)) none (ls_toS (ls_ps E (2 ^ i) (some y) [] [])) (some true)
      (ls_toS { ls_ps E (2 ^ i) (some y) [] [] with A := [] }) 1 := by
    have h := ls_run_pop1 ls_A (ls_ps E (2 ^ i) (some y) [] []) none
    ls_rec at h
    aesop
  have a1 := runs_mvBits (a := ls_Y) (b := UK.out) (by decide) y.reverse (some true)
    (ls_toS { ls_ps E (2 ^ i) (some y) [] [] with A := [] }) rfl
  ls_rec at a1
  have a2 := runs_clr ls_E E none
    (ls_toS { ls_ps E (2 ^ i) (some y) [] [] with A := [], Y := [], out := y }) rfl
  ls_rec at a2
  have a3 := runs_clr ls_B (u (2 ^ i)) none
    (ls_toS { ls_ps E (2 ^ i) (some y) [] [] with A := [], Y := [], out := y, E := [] }) rfl
  ls_rec at a3
  have h3 : RunsLe ls_finish (some true) (ls_toS { ls_ps E (2 ^ i) (some y) [] [] with A := [] })
      none
      (ls_toS { ls_e with out := y }) (2 * y.length + 2 * E.length + 2 * 2 ^ i + 3) :=
    (a1.seq (a2.seq a3)).mono (by simp only [List.length_reverse, List.length_replicate]; omega)
  exact (h1.seq (h2.seq (RunsLe.brT h3))).mono (by omega)

def ls_pre : Block UK (Option Bool) :=
  seq (mvBits UK.inp ls_T)
    (seq (ls_encK ls_T ls_E ls_T2 bitCode) (seq (clr ls_T2) (blk (push2 ls_B ls_C))))

theorem ls_run_pre (x : List Bool) :
    RunsLe ls_pre none (ls_toS { ls_e with inp := x }) none
      (ls_toS (ls_H (ulist (x.map bitCode)) 0)) (7 * x.length + 4) := by
  have a1 := runs_mvBits (a := UK.inp) (b := ls_T) (by decide) x none
    (ls_toS { ls_e with inp := x }) rfl
  ls_rec at a1
  have a2 := ls_runs_encK (a := ls_T) (o := ls_E) (k := ls_T2) (by decide) (by decide) (by decide)
    bitCode x.reverse none (ls_toS { ls_e with T := x.reverse }) rfl
  ls_rec at a2
  have a3 := runs_clr ls_T2 x none (ls_toS { ls_e with E := ulist (x.map bitCode), T2 := x }) rfl
  ls_rec at a3
  have a4 := RunsLe.blk (stepAux_push2 ls_B ls_C (by decide) none
    (ls_toS { ls_e with E := ulist (x.map bitCode) }))
  ls_rec at a4
  exact (a1.seq (a2.seq (a3.seq a4))).mono (by simp only [List.length_reverse]; omega)

end B0001.Univ
