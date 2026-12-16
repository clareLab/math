import B0001.Machine.Spec
import B0001.Statements.Levin
import B0001.Search.ToDecision
import B0001.CookLevin.Theorem
import B0001.CookLevin.SatTM
import B0001.TM2.RegDSL
import B0001.TM2.Comp

noncomputable section

namespace B0001.Univ

open Turing B0001.FragLib

theorem ud_poly_le (p : Polynomial ℕ) (n : ℕ) :
    p.eval n ≤ p.eval 1 * (n + 1) ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range (x := 1), Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [one_pow, mul_one]
  apply Nat.mul_le_mul_left
  calc n ^ i ≤ (n + 1) ^ i := Nat.pow_le_pow_left (Nat.le_succ n) i
    _ ≤ (n + 1) ^ p.natDegree :=
        Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

theorem ud_time_bound (p : Polynomial ℕ) (c n : ℕ) :
    c * (p.eval n + n + 1) ≤ c * (p.eval 1 + 1) * (n + 1) ^ (p.natDegree + 1) := by
  have h1 := ud_poly_le p n
  have h2 : (n + 1) ^ p.natDegree ≤ (n + 1) ^ (p.natDegree + 1) :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_succ _)
  have h3 : n + 1 ≤ (n + 1) ^ (p.natDegree + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) _
  have h4 := Nat.mul_le_mul_left (p.eval 1) h2
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  grind

theorem ud_decide_iff {p : Prop} (inst : Decidable p) : @decide p inst = true ↔ p :=
  ⟨of_decide_eq_true, decide_eq_true⟩

theorem ud_satVerify_eq :
    (fun p : List Bool × List Bool => SatNP.chk p.2 p.1 false 0 false true) =
      B0001.Statements.Levin.satVerify := by
  funext p
  apply Bool.eq_iff_iff.2
  rw [SatNP.chk_iff]
  unfold B0001.Statements.Levin.satVerify
  aesop

theorem satVerify_poly : Statements.PNP.PolyTimeVerifier Statements.Levin.satVerify := by
  rw [← ud_satVerify_eq]
  exact ⟨SatTM.satVerifier⟩

theorem ud_sat_of_verify {x w : List Bool} (h : B0001.Statements.Levin.satVerify (x, w) = true) :
    B0001.Statements.PNP.SATLang x := by
  unfold B0001.Statements.Levin.satVerify at h
  rw [ud_decide_iff] at h
  obtain ⟨φ, hφ, ha⟩ := h
  exact ⟨φ, hφ, _, ha⟩

def ud_ei : Bool ⊕ Bool → ℕ
  | .inl b => bitCode b
  | .inr b => 2 + bitCode b

theorem ud_ei_inj : Function.Injective ud_ei := by decide

theorem ud_pair_map (x y : List Bool) :
    (x.map Sum.inl ++ y.map Sum.inr).map ud_ei = pairCode x y := by aesop

theorem vcode_exists (hC : CompileSpec) {V : List Bool × List Bool → Bool}
    (hV : B0001.Statements.PNP.PolyTimeVerifier V) : ∃ vcode, VCode V vcode := by
  obtain ⟨M⟩ := hV
  obtain ⟨P, c, -, hP⟩ := hC M.tm (Bool ⊕ Bool) Bool ud_ei bitCode ud_ei_inj bitCode_injective
    M.inputAlphabet M.outputAlphabet
  refine ⟨toWord P, c * (M.time.eval 1 + 1), M.time.natDegree + 1, fun x y => ?_⟩
  rw [ofWord_toWord]
  have h1 := hP (x.map Sum.inl ++ y.map Sum.inr) [V (x, y)] _ ⟨M.outputsFun (x, y)⟩
  rw [ud_pair_map] at h1
  have h2 : List.map bitCode [V (x, y)] = [bitCode (V (x, y))] := rfl
  rw [h2] at h1
  refine h1.mono (le_of_eq_of_le ?_ (ud_time_bound M.time c (x.length + y.length)))
  simp [Computability.encodingProd, Computability.encodingList, add_assoc]

theorem ud_poly_of_eq (U : B0001.Statements.Levin.BinTM)
    (hU : B0001.Statements.Levin.UniversalSearcher B0001.Statements.Levin.satVerify U)
    (hEq : B0001.Statements.PNP.PEqNP) : B0001.Statements.Levin.PolyOnSat U := by
  obtain ⟨F, ⟨MF⟩, hF, -⟩ :=
    B0001.searchToDecision hEq B0001.Statements.Levin.satVerify Polynomial.X satVerify_poly
  obtain ⟨d, hd⟩ := hU.2
  obtain ⟨c, hc⟩ := hd ⟨MF.tm, MF.inputAlphabet, MF.outputAlphabet⟩
  refine ⟨Polynomial.C c * (MF.time + Polynomial.X + 1) ^ d, fun x hx => ?_⟩
  have hw : ∃ w : List Bool, w.length ≤ Polynomial.X.eval x.length ∧
      B0001.Statements.Levin.satVerify (x, w) = true := by
    obtain ⟨w, hwl, hw⟩ := (SatNP.sat_iff_chk x).1 hx
    refine ⟨w, by simpa using hwl, ?_⟩
    rw [← ud_satVerify_eq]
    exact hw
  obtain ⟨-, hFx⟩ := hF x hw
  obtain ⟨y, T, hT, hy⟩ := hc x (F x) (MF.time.eval x.length) ⟨MF.outputsFun x⟩ hFx
  refine ⟨y, T, ?_, hy⟩
  simpa using hT

theorem invariant_of (h : B0001.Statements.Levin.UniversalPolyIff) :
    B0001.Statements.Levin.UniversalInvariant :=
  fun U U' hU hU' => (h U hU).trans (h U' hU').symm

def ud_W0 : UK := UK.ws 0
def ud_W1 : UK := UK.ws 1
def ud_W2 : UK := UK.ws 2
def ud_W3 : UK := UK.ws 3
def ud_W4 : UK := UK.ws 4
def ud_W5 : UK := UK.ws 5
def ud_W6 : UK := UK.ws 6
def ud_W7 : UK := UK.ws 7

structure ud_St where
  inp : List Bool
  out : List Bool
  desc : List Bool
  ext : List Bool
  budget : List Bool
  res : List Bool
  w0 : List Bool
  w1 : List Bool
  w2 : List Bool
  w3 : List Bool
  w4 : List Bool
  w5 : List Bool
  w6 : List Bool
  w7 : List Bool

def ud_St.toS (s : ud_St) : UK → List Bool := fun j =>
  if j = UK.inp then s.inp else if j = UK.out then s.out else if j = UK.desc then s.desc
  else if j = UK.ext then s.ext else if j = UK.budget then s.budget else if j = UK.res then s.res
  else if j = ud_W0 then s.w0 else if j = ud_W1 then s.w1 else if j = ud_W2 then s.w2
  else if j = ud_W3 then s.w3 else if j = ud_W4 then s.w4 else if j = ud_W5 then s.w5
  else if j = ud_W6 then s.w6 else if j = ud_W7 then s.w7 else []

def ud_St.nil : ud_St := ⟨[], [], [], [], [], [], [], [], [], [], [], [], [], []⟩

section Rec

variable (s : ud_St) (l : List Bool)

@[simp] theorem ud_g_inp : s.toS UK.inp = s.inp := by simp (config := {decide := true}) [ud_St.toS]
@[simp] theorem ud_g_out : s.toS UK.out = s.out := by simp (config := {decide := true}) [ud_St.toS]
@[simp] theorem ud_g_desc : s.toS UK.desc = s.desc := by rfl
@[simp] theorem ud_g_ext : s.toS UK.ext = s.ext := by simp (config := {decide := true}) [ud_St.toS]
@[simp] theorem ud_g_budget : s.toS UK.budget = s.budget := by rfl
@[simp] theorem ud_g_res : s.toS UK.res = s.res := by simp (config := {decide := true}) [ud_St.toS]
@[simp] theorem ud_g_w0 : s.toS ud_W0 = s.w0 := by simp (config := {decide := true}) [ud_St.toS]
@[simp] theorem ud_g_w1 : s.toS ud_W1 = s.w1 := by simp (config := {decide := true}) [ud_St.toS]
@[simp] theorem ud_g_w2 : s.toS ud_W2 = s.w2 := by simp (config := {decide := true}) [ud_St.toS]
@[simp] theorem ud_g_w3 : s.toS ud_W3 = s.w3 := by simp (config := {decide := true}) [ud_St.toS]
@[simp] theorem ud_g_w4 : s.toS ud_W4 = s.w4 := by simp (config := {decide := true}) [ud_St.toS]
@[simp] theorem ud_g_w5 : s.toS ud_W5 = s.w5 := by simp (config := {decide := true}) [ud_St.toS]
@[simp] theorem ud_g_w6 : s.toS ud_W6 = s.w6 := by simp (config := {decide := true}) [ud_St.toS]
@[simp] theorem ud_g_w7 : s.toS ud_W7 = s.w7 := by simp (config := {decide := true}) [ud_St.toS]

@[simp] theorem ud_s_inp : Function.update s.toS UK.inp l = { s with inp := l }.toS := by
  funext j; by_cases h : j = UK.inp
  · subst h; simp
  · rw [Function.update_of_ne h]; simp [ud_St.toS, h]
@[simp] theorem ud_s_out : Function.update s.toS UK.out l = { s with out := l }.toS := by
  funext j; by_cases h : j = UK.out
  · subst h; simp
  · rw [Function.update_of_ne h]; simp [ud_St.toS, h]
@[simp] theorem ud_s_desc : Function.update s.toS UK.desc l = { s with desc := l }.toS := by
  funext j; by_cases h : j = UK.desc
  · subst h; simp
  · rw [Function.update_of_ne h]; simp [ud_St.toS, h]
@[simp] theorem ud_s_ext : Function.update s.toS UK.ext l = { s with ext := l }.toS := by
  funext j; by_cases h : j = UK.ext
  · subst h; simp
  · rw [Function.update_of_ne h]; simp [ud_St.toS, h]
@[simp] theorem ud_s_budget : Function.update s.toS UK.budget l = { s with budget := l }.toS := by
  funext j; by_cases h : j = UK.budget
  · subst h; simp
  · rw [Function.update_of_ne h]; simp [ud_St.toS, h]
@[simp] theorem ud_s_res : Function.update s.toS UK.res l = { s with res := l }.toS := by
  funext j; by_cases h : j = UK.res
  · subst h; simp
  · rw [Function.update_of_ne h]; simp [ud_St.toS, h]
@[simp] theorem ud_s_w0 : Function.update s.toS ud_W0 l = { s with w0 := l }.toS := by
  funext j; by_cases h : j = ud_W0
  · subst h; simp
  · rw [Function.update_of_ne h]; simp [ud_St.toS, h]
@[simp] theorem ud_s_w1 : Function.update s.toS ud_W1 l = { s with w1 := l }.toS := by
  funext j; by_cases h : j = ud_W1
  · subst h; simp
  · rw [Function.update_of_ne h]; simp [ud_St.toS, h]
@[simp] theorem ud_s_w2 : Function.update s.toS ud_W2 l = { s with w2 := l }.toS := by
  funext j; by_cases h : j = ud_W2
  · subst h; simp
  · rw [Function.update_of_ne h]; simp [ud_St.toS, h]
@[simp] theorem ud_s_w3 : Function.update s.toS ud_W3 l = { s with w3 := l }.toS := by
  funext j; by_cases h : j = ud_W3
  · subst h; simp
  · rw [Function.update_of_ne h]; simp [ud_St.toS, h]
@[simp] theorem ud_s_w4 : Function.update s.toS ud_W4 l = { s with w4 := l }.toS := by
  funext j; by_cases h : j = ud_W4
  · subst h; simp
  · rw [Function.update_of_ne h]; simp [ud_St.toS, h]
@[simp] theorem ud_s_w5 : Function.update s.toS ud_W5 l = { s with w5 := l }.toS := by
  funext j; by_cases h : j = ud_W5
  · subst h; simp
  · rw [Function.update_of_ne h]; simp [ud_St.toS, h]
@[simp] theorem ud_s_w6 : Function.update s.toS ud_W6 l = { s with w6 := l }.toS := by
  funext j; by_cases h : j = ud_W6
  · subst h; simp
  · rw [Function.update_of_ne h]; simp [ud_St.toS, h]
@[simp] theorem ud_s_w7 : Function.update s.toS ud_W7 l = { s with w7 := l }.toS := by
  funext j; by_cases h : j = ud_W7
  · subst h; simp
  · rw [Function.update_of_ne h]; simp [ud_St.toS, h]

theorem ud_priv (j : UK) (hj : IPriv j) : s.toS j = [] := by
  have ne : ∀ k : UK, ¬ IPriv k → j ≠ k := fun k hk h => hk (h ▸ hj)
  simp [ud_St.toS, ne UK.inp (by decide), ne UK.out (by decide), ne UK.desc (by decide),
    ne UK.ext (by decide), ne UK.budget (by decide), ne UK.res (by decide), ne ud_W0 (by decide),
    ne ud_W1 (by decide), ne ud_W2 (by decide), ne ud_W3 (by decide), ne ud_W4 (by decide),
    ne ud_W5 (by decide), ne ud_W6 (by decide), ne ud_W7 (by decide)]

theorem ud_interpOut (c : Cfg) :
    interpOut s.toS c = { s with ext := [], budget := [], res := resBits c }.toS := by
  funext j
  simp only [interpOut]
  by_cases h1 : j = UK.ext
  · subst h1; simp
  by_cases h2 : j = UK.budget
  · subst h2; simp (config := {decide := true})
  by_cases h3 : j = UK.res
  · subst h3; simp (config := {decide := true})
  simp [h1, h2, h3, ud_St.toS]

end Rec

theorem ud_init (x : List Bool) :
    (fun k => if k = UK.inp then x else []) = ({ ud_St.nil with inp := x }).toS := by
  funext j
  by_cases h : j = UK.inp
  · subst h; simp
  · simp [ud_St.toS, h, ud_St.nil]

theorem ud_fin (y : List Bool) :
    (fun k => if k = UK.out then y else []) = ({ ud_St.nil with out := y }).toS := by
  funext j
  by_cases h : j = UK.out
  · subst h; simp
  · simp [ud_St.toS, h, ud_St.nil]

def ud_mp (F : Frag UK (Option Bool)) : ℕ :=
  Finset.univ.sup fun l => TMComp.pushes (F.code l)

theorem ud_iter_len (F : Frag UK (Option Bool)) :
    ∀ (t : ℕ) (c c' : TM2.Cfg (BΓ UK) F.L (Option Bool)),
    (flip bind (TM2.step F.code))^[t] (some c) = some c' →
    ∀ k, (c'.stk k).length ≤ (c.stk k).length + ud_mp F * t
  | 0, c, c', h, k => by simp_all
  | t + 1, c, c', h, k => by
      rw [Function.iterate_succ_apply'] at h
      cases hr : (flip bind (TM2.step F.code))^[t] (some c) with
      | none => rw [hr] at h; simp [flip] at h
      | some c'' =>
          rw [hr] at h
          have h1 := ud_iter_len F t c c'' hr k
          have h2 : (c'.stk k).length ≤ (c''.stk k).length + ud_mp F := by
            obtain ⟨l, v, S⟩ := c''
            cases l with
            | none => exact absurd h (by simp [flip, TM2.step])
            | some l =>
                have h' : TM2.stepAux (F.code l) v S = c' := by simpa [flip, TM2.step] using h
                subst h'
                have hp : TMComp.pushes (F.code l) ≤ ud_mp F :=
                  Finset.le_sup (f := fun l => TMComp.pushes (F.code l)) (Finset.mem_univ l)
                exact le_trans (TMComp.stepAux_len _ v S k) (Nat.add_le_add_left hp _)
          rw [Nat.mul_succ]; omega

theorem ud_runsLe_len {F : Frag UK (Option Bool)} {v v' : Option Bool} {S S' : UK → List Bool}
    {B : ℕ} (h : RunsLe F v S v' S' B) (k : UK) : (S' k).length ≤ (S k).length + ud_mp F * B := by
  obtain ⟨t, ht, hr⟩ := h
  have := ud_iter_len F t ⟨some F.start, v, S⟩ ⟨none, v', S'⟩ hr k
  exact this.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ht) _)

def ud_mvb (a b : UK) : Frag UK (Option Bool) :=
  loop (popTest a) (blk (.push b (fun v => v.getD false) (.load (fun _ => none) .halt)))

theorem ud_mvb_run {a b : UK} (hab : a ≠ b) : ∀ (l : List Bool) (v : Option Bool)
    (S : ∀ k, List (BΓ UK k)), S a = l →
    RunsLe (ud_mvb a b) v S none (Function.update (Function.update S a []) b (l.reverse ++ S b))
      (2 * l.length + 1)
  | [], v, S, h => by
      refine (RunsLe.exit (popTest_none a v S h)).stk ?_
      stk_eq
  | x :: l, v, S, h => by
      have h1 := popTest_some a v S x l h
      have hb : TM2.stepAux (TM2.Stmt.push b (fun v => v.getD false) (.load (fun _ => none) .halt) :
          TM2.Stmt (BΓ UK) Unit (Option Bool)) (some x) (Function.update S a l) =
          ⟨none, none, Function.update (Function.update S a l) b (x :: S b)⟩ := by
        simp [TM2.stepAux, Function.update_of_ne (Ne.symm hab)]
      have ih := ud_mvb_run hab l none (Function.update (Function.update S a l) b (x :: S b))
        (by simp [hab])
      refine ((RunsLe.iter h1 (RunsLe.blk hb) ih).stk ?_).mono
        (by simp only [List.length_cons]; omega)
      stk_eq

theorem ud_mulLoop_run {a b c t : UK} (hab : a ≠ b) (hac : a ≠ c) (hat : a ≠ t) (hbc : b ≠ c)
    (hbt : b ≠ t) (hct : c ≠ t) : ∀ (p m : ℕ) (v : Option Bool) (S : ∀ k, List (BΓ UK k)),
    S a = u p → S b = u m → S t = [] →
    RunsLe (loop (popTest a) (cp b c t)) v S none
      (Function.update (Function.update S a []) c (u (p * m) ++ S c)) (p * (4 * m + 3) + 1)
  | 0, m, v, S, ha, hb, ht => by
      refine ((RunsLe.exit (popTest_none a v S (by simpa using ha))).stk ?_).mono (by omega)
      stk_eq
  | p + 1, m, v, S, ha, hb, ht => by
      have h1 := popTest_some a v S true (u p) (by simpa [List.replicate_succ] using ha)
      have hcp := runs_cp hbc hbt hct m (some true) (Function.update S a (u p))
        (by simp [Function.update_of_ne (Ne.symm hab), hb])
        (by simp [Function.update_of_ne (Ne.symm hat), ht])
      have ih := ud_mulLoop_run hab hac hat hbc hbt hct p m none
        (Function.update (Function.update S a (u p)) c (u m ++ Function.update S a (u p) c))
        (by simp [Function.update_of_ne hac]) (by grind)
        (by simp [Function.update_of_ne (Ne.symm hct), Function.update_of_ne (Ne.symm hat), ht])
      have hu : u (p * m) ++ (u m ++ S c) = u ((p + 1) * m) ++ S c := by
        rw [← List.append_assoc, List.replicate_append_replicate, add_one_mul]
      have hcost : (p + 1) * (4 * m + 3) = p * (4 * m + 3) + (4 * m + 3) := by ring
      refine ((RunsLe.iter h1 hcp ih).stk ?_).mono (by omega)
      grind

def ud_mulStep (a b c t : UK) : Frag UK (Option Bool) := seq (loop (popTest a) (cp b c t)) (mv c a)

theorem ud_mulStep_run {a b c t : UK} (hab : a ≠ b) (hac : a ≠ c) (hat : a ≠ t) (hbc : b ≠ c)
    (hbt : b ≠ t) (hct : c ≠ t) (p m : ℕ) (v : Option Bool) (S : ∀ k, List (BΓ UK k))
    (ha : S a = u p) (hb : S b = u m) (hc : S c = []) (ht : S t = []) :
    RunsLe (ud_mulStep a b c t) v S none (Function.update S a (u (p * m)))
      (p * (4 * m + 3) + 1 + (2 * (p * m) + 1)) := by
  have r1 := ud_mulLoop_run hab hac hat hbc hbt hct p m v S ha hb ht
  have r2 := runs_mv (Ne.symm hac) (p * m) none
    (Function.update (Function.update S a []) c (u (p * m) ++ S c)) (by simp [hc])
  refine (r1.seq r2).stk ?_
  stk_eq

def ud_powK (a b c t : UK) : ℕ → Frag UK (Option Bool)
  | 0 => blk (.load (fun _ => none) .halt)
  | k + 1 => seq (ud_mulStep a b c t) (ud_powK a b c t k)

def ud_powCost (m : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, k + 1 => p * (4 * m + 3) + 1 + (2 * (p * m) + 1) + ud_powCost m (p * m) k

theorem ud_powK_run {a b c t : UK} (hab : a ≠ b) (hac : a ≠ c) (hat : a ≠ t) (hbc : b ≠ c)
    (hbt : b ≠ t) (hct : c ≠ t) (m : ℕ) : ∀ (k p : ℕ) (v : Option Bool) (S : ∀ k, List (BΓ UK k)),
    S a = u p → S b = u m → S c = [] → S t = [] →
    RunsLe (ud_powK a b c t k) v S none (Function.update S a (u (p * m ^ k))) (ud_powCost m p k)
  | 0, p, v, S, ha, hb, hc, ht => by
      refine (RunsLe.blk (s := (TM2.Stmt.load (fun _ => none) .halt : TM2.Stmt (BΓ UK) Unit
        (Option Bool))) rfl).stk ?_
      rw [pow_zero, mul_one, ← ha, Function.update_eq_self]
  | k + 1, p, v, S, ha, hb, hc, ht => by
      have r1 := ud_mulStep_run hab hac hat hbc hbt hct p m v S ha hb hc ht
      have r2 := ud_powK_run hab hac hat hbc hbt hct m k (p * m) none
        (Function.update S a (u (p * m))) (by simp) (by simp [Function.update_of_ne hab.symm, hb])
        (by simp [Function.update_of_ne (Ne.symm hac), hc])
        (by simp [Function.update_of_ne (Ne.symm hat), ht])
      refine (r1.seq r2).stk ?_
      rw [Function.update_idem, mul_assoc, ← pow_succ']

theorem ud_powCost_le (m : ℕ) (hm : 1 ≤ m) : ∀ k p : ℕ,
    ud_powCost m p k ≤ (k + 1) * (9 * (p * m ^ (k + 1)) + 2)
  | 0, p => by
      simp only [ud_powCost]
      omega
  | k + 1, p => by
      have ih := ud_powCost_le m hm k (p * m)
      have e1 : p * m * m ^ (k + 1) = p * m ^ (k + 1 + 1) := by ring
      rw [e1] at ih
      have hpm : p ≤ p * m := Nat.le_mul_of_pos_right p hm
      have hA : p * m ≤ p * m ^ (k + 1 + 1) :=
        Nat.mul_le_mul_left p (Nat.le_self_pow (by omega) m)
      have e3 : p * (4 * m + 3) = 4 * (p * m) + 3 * p := by ring
      have e4 : (k + 1 + 1) * (9 * (p * m ^ (k + 1 + 1)) + 2) =
          (k + 1) * (9 * (p * m ^ (k + 1 + 1)) + 2) + 9 * (p * m ^ (k + 1 + 1)) + 2 := by ring
      simp only [ud_powCost]
      omega

def ud_zx (x : List Bool) : List Bool := ulist (x.map bitCode)

def ud_rz (x : List Bool) : List Bool := (ud_zx x).reverse

def ud_zy (o : List ℕ) : List Bool := ulist ((decodeBits o).map fun b => 2 + bitCode b)

theorem ud_wNum0 : wNum 0 = [false] := rfl
theorem ud_wNum1 : wNum 1 = [true, false] := rfl
theorem ud_wNum2 : wNum 2 = [true, true, false] := rfl
theorem ud_wNum3 : wNum 3 = [true, true, true, false] := rfl

theorem ud_ulist_cons (n : ℕ) (o : List ℕ) : ulist (n :: o) = wNum n ++ ulist o := by rfl

theorem ud_ulist_append (a b : List ℕ) : ulist (a ++ b) = ulist a ++ ulist b := by
  simp [ulist]

theorem ud_len_wNum (n : ℕ) : (wNum n).length = n + 1 := by simp [wNum]

theorem ud_rz_cons (b : Bool) (x : List Bool) :
    ud_rz (b :: x) = ud_rz x ++ (wNum (bitCode b)).reverse := by
  simp [ud_rz, ud_zx, ud_ulist_cons]

theorem ud_bitCode_le (b : Bool) : bitCode b ≤ 1 := by cases b <;> decide

theorem ud_len_zx (x : List Bool) : (ud_zx x).length ≤ 2 * x.length := by
  induction x with
  | nil => simp [ud_zx, ulist]
  | cons b x ih =>
      simp only [ud_zx, List.map_cons, ud_ulist_cons, List.length_append, ud_len_wNum,
        List.length_cons] at ih ⊢
      have := ud_bitCode_le b
      omega

theorem ud_len_rz (x : List Bool) : (ud_rz x).length ≤ 2 * x.length := by
  simpa [ud_rz] using ud_len_zx x

theorem ud_len_zy' (y : List Bool) :
    (ulist (y.map fun b => 2 + bitCode b)).length ≤ 4 * y.length := by
  induction y with
  | nil => simp [ulist]
  | cons b y ih =>
      rw [List.map_cons, ud_ulist_cons, List.length_append, ud_len_wNum, List.length_cons]
      have := ud_bitCode_le b
      omega

theorem ud_len_decode (o : List ℕ) : (decodeBits o).length = o.length := by simp [decodeBits]

theorem ud_len_zy (o : List ℕ) : (ud_zy o).length ≤ 4 * o.length := by
  have h := ud_len_zy' (decodeBits o)
  rw [ud_len_decode] at h
  exact h

theorem ud_len_o (o : List ℕ) : o.length ≤ (ulist o).length := by
  induction o with
  | nil => simp
  | cons n o ih =>
      rw [ud_ulist_cons, List.length_append, ud_len_wNum, List.length_cons]
      omega

theorem ud_ulist_pair (x y : List Bool) :
    ulist (pairCode x y) = ud_zx x ++ ulist (y.map fun b => 2 + bitCode b) := by
  simp [pairCode, ud_zx, ud_ulist_append]

def ud_bits (f : Bool) : List Bool := if f then [true, true, true, false] else [true, true, false]

def ud_flag (f : Bool) : List Bool := if f then [true] else []

def ud_vres (b : Bool) : List Bool := if b then [false] else []

def ud_cv : List Bool → Bool → List Bool
  | [], _ => []
  | true :: r, _ => ud_cv r true
  | false :: r, f => ud_bits f ++ ud_cv r false

def ud_cf : List Bool → Bool → Bool
  | [], f => f
  | true :: r, _ => ud_cf r true
  | false :: r, _ => ud_cf r false

theorem ud_cv_num (r : List Bool) : ∀ (n : ℕ) (f : Bool),
    ud_cv (u n ++ false :: r) f =
      ud_bits (f || decide (n ≠ 0)) ++ ud_cv r false ∧
    ud_cf (u n ++ false :: r) f = ud_cf r false
  | 0, f => by simp [ud_cv, ud_cf]
  | n + 1, f => by
      simp only [List.replicate_succ, List.cons_append, ud_cv, ud_cf]
      rw [(ud_cv_num r n true).1, (ud_cv_num r n true).2]
      simp

theorem ud_cv_ulist : ∀ o : List ℕ, ud_cv (ulist o) false = ud_zy o ∧ ud_cf (ulist o) false = false
  | [] => by simp [ud_cv, ud_cf, ulist, ud_zy, decodeBits]
  | n :: o => by
      have e : ulist (n :: o) = u n ++ false :: ulist o := by simp [ulist, wNum]
      rw [e, (ud_cv_num (ulist o) n false).1, (ud_cv_num (ulist o) n false).2, (ud_cv_ulist o).1,
        (ud_cv_ulist o).2]
      refine ⟨?_, rfl⟩
      by_cases hn : n = 0 <;>
        simp [hn, ud_zy, decodeBits, ud_ulist_cons, bitCode, ud_wNum2, ud_wNum3, ud_bits]

def ud_encBody : TM2.Stmt (BΓ UK) Unit (Option Bool) :=
  .branch (fun v => v.getD false)
    (.push ud_W0 (fun _ => true) (.push ud_W1 (fun _ => true)
      (.push ud_W0 (fun _ => false) (.push ud_W1 (fun _ => false)
        (.push ud_W2 (fun _ => true) (.load (fun _ => none) .halt))))))
    (.push ud_W0 (fun _ => false) (.push ud_W1 (fun _ => false)
      (.push ud_W2 (fun _ => true) (.load (fun _ => none) .halt))))

def ud_enc : Frag UK (Option Bool) := loop (popTest UK.inp) (blk ud_encBody)

def ud_budget (Cf K : ℕ) : Frag UK (Option Bool) :=
  seq (blk (pushU ud_W2 1)) (seq (blk (pushU ud_W5 1))
    (seq (ud_powK ud_W5 ud_W2 ud_W6 ud_W7 K)
      (seq (B0001.Search.SC.scale ud_W5 UK.budget Cf) (clr ud_W2))))

def ud_popRes : TM2.Stmt (BΓ UK) Unit (Option Bool) := .pop UK.res (fun _ o => o) .halt

def ud_convBody : TM2.Stmt (BΓ UK) Unit (Option Bool) :=
  .branch (fun v => v.getD false)
    (.pop ud_W4 (fun _ _ => none) (.push ud_W4 (fun _ => true) (.load (fun _ => none) .halt)))
    (.pop ud_W4 (fun _ o => o) (.branch (fun v => v.isSome)
      (pushBits ud_W3 [true, true, true, false]) (pushBits ud_W3 [true, true, false])))

def ud_conv : Frag UK (Option Bool) := loop (popTest UK.res) (blk ud_convBody)

def ud_verdictS : TM2.Stmt (BΓ UK) Unit (Option Bool) :=
  .pop UK.res (fun _ _ => none) (.pop UK.res (fun _ o => o)
    (.push UK.out (fun v => v.getD false) (.load (fun _ => none) .halt)))

def ud_halted (I : Interp) : Frag UK (Option Bool) :=
  seq ud_conv (seq (ud_mvb ud_W3 UK.ext) (seq (ud_mvb ud_W1 UK.ext) (seq I.H
    (seq (blk ud_verdictS) (seq (clr UK.res) (clr UK.desc))))))

def ud_noHalt : Frag UK (Option Bool) :=
  seq (clr ud_W1) (seq (blk (pushBits UK.out [false])) (clr UK.desc))

def ud_tail (I : Interp) : Frag UK (Option Bool) :=
  seq (blk ud_popRes) (br ud_noHalt (ud_halted I))

def ud_dec (I : Interp) (pw vcode : List Bool) (Cf K : ℕ) : Frag UK (Option Bool) :=
  seq ud_enc (seq (ud_mvb ud_W0 UK.ext) (seq (ud_budget Cf K)
    (seq (blk (pushBits UK.desc pw.reverse)) (seq I.F (seq (clr UK.desc)
      (seq (blk (pushBits UK.desc vcode.reverse)) (ud_tail I)))))))

def ud_bit (V : List Bool × List Bool → Bool) (x : List Bool) (c : Cfg) : Bool :=
  match c.pc with
  | none => V (x, decodeBits (c.stk 1))
  | some _ => false

theorem ud_encBody_true (s : ud_St) : TM2.stepAux ud_encBody (some true) s.toS =
    ⟨none, none, { s with
      w0 := false :: true :: s.w0, w1 := false :: true :: s.w1, w2 := true :: s.w2 }.toS⟩ := by
  simp [ud_encBody, TM2.stepAux]

theorem ud_encBody_false (s : ud_St) : TM2.stepAux ud_encBody (some false) s.toS =
    ⟨none, none, { s with w0 := false :: s.w0, w1 := false :: s.w1, w2 := true :: s.w2 }.toS⟩ := by
  simp [ud_encBody, TM2.stepAux]

theorem ud_enc_run : ∀ (x : List Bool) (v : Option Bool) (s : ud_St), s.inp = x →
    RunsLe ud_enc v s.toS none
      { s with
        inp := [], w0 := ud_rz x ++ s.w0, w1 := ud_rz x ++ s.w1,
        w2 := u x.length ++ s.w2 }.toS (2 * x.length + 1)
  | [], v, s, h => by
      refine (RunsLe.exit (popTest_none UK.inp v s.toS (by simp [h]))).stk ?_
      congr 1
      cases s
      simp_all [ud_rz, ud_zx, ulist]
  | b :: x, v, s, h => by
      have h1 := popTest_some UK.inp v s.toS b x (by simp [h])
      rw [ud_s_inp] at h1
      cases b with
      | false =>
          have ih := ud_enc_run x none
            { s with inp := x, w0 := false :: s.w0, w1 := false :: s.w1, w2 := true :: s.w2 } rfl
          refine ((RunsLe.iter h1 (RunsLe.blk (ud_encBody_false _)) ih).stk ?_).mono
            (by simp only [List.length_cons]; omega)
          congr 1
          all_goals simp [ud_rz_cons, bitCode, ud_wNum0, List.replicate_succ']
      | true =>
          have ih := ud_enc_run x none
            { s with
              inp := x, w0 := false :: true :: s.w0, w1 := false :: true :: s.w1,
              w2 := true :: s.w2 } rfl
          refine ((RunsLe.iter h1 (RunsLe.blk (ud_encBody_true _)) ih).stk ?_).mono
            (by simp only [List.length_cons]; omega)
          congr 1
          all_goals simp [ud_rz_cons, bitCode, ud_wNum1, List.replicate_succ']

theorem ud_budget_run (Cf K n : ℕ) (v : Option Bool) (s : ud_St) (h2 : s.w2 = u n) (h5 : s.w5 = [])
    (h6 : s.w6 = []) (h7 : s.w7 = []) (hf : s.budget = []) :
    RunsLe (ud_budget Cf K) v s.toS none { s with w2 := [], budget := u (Cf * (n + 1) ^ K) }.toS
      (1 + (1 + (ud_powCost (n + 1) 1 K + ((2 * (n + 1) ^ K + 1) + (2 * (n + 1) + 1))))) := by
  have r1 : RunsLe (blk (pushU ud_W2 1)) v s.toS none { s with w2 := u (n + 1) }.toS 1 := by
    refine (RunsLe.blk (stepAux_pushU ud_W2 1 v s.toS)).stk ?_
    simp [h2, List.replicate_succ]
  have r2 : RunsLe (blk (pushU ud_W5 1)) none { s with w2 := u (n + 1) }.toS none
      { s with w2 := u (n + 1), w5 := u 1 }.toS 1 := by
    refine (RunsLe.blk (stepAux_pushU ud_W5 1 none _)).stk ?_
    simp [h5]
  have r3 : RunsLe (ud_powK ud_W5 ud_W2 ud_W6 ud_W7 K) none
      { s with w2 := u (n + 1), w5 := u 1 }.toS none
      { s with w2 := u (n + 1), w5 := u ((n + 1) ^ K) }.toS (ud_powCost (n + 1) 1 K) := by
    refine (ud_powK_run (a := ud_W5) (b := ud_W2) (c := ud_W6) (t := ud_W7) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (n + 1) K 1 none _
      (by simp) (by simp) (by simp [h6]) (by simp [h7])).stk ?_
    simp
  have r4 : RunsLe (B0001.Search.SC.scale ud_W5 UK.budget Cf) none
      { s with w2 := u (n + 1), w5 := u ((n + 1) ^ K) }.toS none
      { s with w2 := u (n + 1), w5 := [], budget := u (Cf * (n + 1) ^ K) }.toS
      (2 * (n + 1) ^ K + 1) := by
    refine (B0001.Search.SC.runs_scale (a := ud_W5) (b := UK.budget) (by decide) Cf
      ((n + 1) ^ K) none _ (by simp)).stk ?_
    simp [hf, mul_comm]
  have r5 : RunsLe (clr ud_W2) none
      { s with w2 := u (n + 1), w5 := [], budget := u (Cf * (n + 1) ^ K) }.toS none
      { s with w2 := [], budget := u (Cf * (n + 1) ^ K) }.toS (2 * (n + 1) + 1) := by
    refine ((runs_clr ud_W2 (u (n + 1)) none _ (by simp)).stk ?_).mono (by simp)
    simp [h5]
  exact r1.seq (r2.seq (r3.seq (r4.seq r5)))

theorem ud_convBody_true (s : ud_St) (f : Bool) (h4 : s.w4 = ud_flag f) :
    TM2.stepAux ud_convBody (some true) s.toS = ⟨none, none, { s with w4 := [true] }.toS⟩ := by
  cases f <;> simp [ud_convBody, TM2.stepAux, h4, ud_flag]

theorem ud_convBody_false (s : ud_St) (f : Bool) (h4 : s.w4 = ud_flag f) :
    TM2.stepAux ud_convBody (some false) s.toS =
      ⟨none, none, { s with
        w4 := [],
        w3 := (ud_bits f).reverse ++ s.w3 }.toS⟩ := by
  cases f <;> simp [ud_convBody, TM2.stepAux, h4, stepAux_pushBits, ud_flag, ud_bits]

theorem ud_conv_run : ∀ (l : List Bool) (f : Bool) (v : Option Bool) (s : ud_St), s.res = l →
    s.w4 = ud_flag f →
    RunsLe ud_conv v s.toS none
      { s with
        res := [], w4 := ud_flag (ud_cf l f),
        w3 := (ud_cv l f).reverse ++ s.w3 }.toS (2 * l.length + 1)
  | [], f, v, s, hl, h4 => by
      refine (RunsLe.exit (popTest_none UK.res v s.toS (by simp [hl]))).stk ?_
      congr 1
      cases s
      simp_all [ud_cv, ud_cf]
  | b :: l, f, v, s, hl, h4 => by
      have h1 := popTest_some UK.res v s.toS b l (by simp [hl])
      rw [ud_s_res] at h1
      cases b with
      | false =>
          have ih := ud_conv_run l false none
            { s with
              res := l, w4 := [],
              w3 := (ud_bits f).reverse ++ s.w3 } rfl rfl
          refine ((RunsLe.iter h1 (RunsLe.blk (ud_convBody_false _ f h4)) ih).stk ?_).mono
            (by simp only [List.length_cons]; omega)
          congr 1
          all_goals simp [ud_cv, ud_cf]
      | true =>
          have ih := ud_conv_run l true none { s with res := l, w4 := [true] } rfl rfl
          exact ((RunsLe.iter h1 (RunsLe.blk (ud_convBody_true _ f h4)) ih).stk rfl).mono
            (by simp only [List.length_cons]; omega)

theorem ud_verdict_step (b : Bool) (s : ud_St) (hr : s.res = true :: wNum (bitCode b)) :
    TM2.stepAux ud_verdictS none s.toS =
      ⟨none, none, { s with res := ud_vres b, out := b :: s.out }.toS⟩ := by
  cases b <;> simp [ud_verdictS, TM2.stepAux, hr, bitCode, ud_wNum0, ud_wNum1, ud_vres]

theorem ud_halted_run (I : Interp) (V : List Bool × List Bool → Bool) (vcode : List Bool)
    (cV qV : ℕ) (hV : ∀ x y : List Bool, HaltsWithin (ofWord vcode) (pairCode x y)
      (cV * (x.length + y.length + 1) ^ qV) [bitCode (V (x, y))])
    (x : List Bool) (o : List ℕ) :
    RunsLe (ud_halted I) (some true)
      (⟨[], [], vcode, [], [], ulist o, [], ud_rz x, [], [], [], [], [], []⟩ : ud_St).toS none
      (⟨[], [V (x, decodeBits o)], [], [], [], [], [], [], [], [], [], [], [], []⟩ : ud_St).toS
      ((2 * (ulist o).length + 1) + ((2 * (ud_zy o).length + 1) + ((2 * (ud_rz x).length + 1) +
        (I.a * (vcode.length + (ulist (pairCode x (decodeBits o))).length +
          cV * (x.length + (decodeBits o).length + 1) ^ qV + 1) ^ I.d +
        (1 + (3 + (2 * vcode.length + 1))))))) := by
  have hcv := ud_cv_ulist o
  have r1 : RunsLe ud_conv (some true)
      (⟨[], [], vcode, [], [], ulist o, [], ud_rz x, [], [], [], [], [], []⟩ : ud_St).toS none
      (⟨[], [], vcode, [], [], [], [], ud_rz x, [], (ud_zy o).reverse, [], [], [], []⟩ : ud_St).toS
      (2 * (ulist o).length + 1) := by
    refine (ud_conv_run (ulist o) false (some true) _ rfl rfl).stk ?_
    simp [hcv.1, hcv.2, ud_flag]
  have r2 : RunsLe (ud_mvb ud_W3 UK.ext) none
      (⟨[], [], vcode, [], [], [], [], ud_rz x, [], (ud_zy o).reverse, [], [], [], []⟩ : ud_St).toS
      none (⟨[], [], vcode, ud_zy o, [], [], [], ud_rz x, [], [], [], [], [], []⟩ : ud_St).toS
      (2 * (ud_zy o).length + 1) := by
    refine ((ud_mvb_run (by decide) (ud_zy o).reverse none _ (by simp)).stk ?_).mono (by simp)
    simp
  have r3 : RunsLe (ud_mvb ud_W1 UK.ext) none
      (⟨[], [], vcode, ud_zy o, [], [], [], ud_rz x, [], [], [], [], [], []⟩ : ud_St).toS none
      (⟨[], [], vcode, ulist (pairCode x (decodeBits o)), [], [], [], [], [], [], [], [], [], []⟩ :
        ud_St).toS (2 * (ud_rz x).length + 1) := by
    refine (ud_mvb_run (by decide) (ud_rz x) none _ (by simp)).stk ?_
    simp [ud_rz, ud_ulist_pair, ud_zy]
  have hh := hV x (decodeBits o)
  have r4 : RunsLe I.H none
      (⟨[], [], vcode, ulist (pairCode x (decodeBits o)), [], [], [], [], [], [], [], [], [], []⟩ :
        ud_St).toS none
      (⟨[], [], vcode, [], [], true :: wNum (bitCode (V (x, decodeBits o))), [], [], [], [], [], [],
        [], []⟩ : ud_St).toS
      (I.a * (vcode.length + (ulist (pairCode x (decodeBits o))).length +
          cV * (x.length + (decodeBits o).length + 1) ^ qV + 1) ^ I.d) := by
    refine (I.H_spec _ vcode (pairCode x (decodeBits o)) _ (by simp) (by simp) (by simp) (by simp)
      (ud_priv _) hh.1).stk ?_
    rw [ud_interpOut]
    simp [resBits, hh.1, hh.2, ulist]
  have r5 : RunsLe (blk ud_verdictS) none
      (⟨[], [], vcode, [], [], true :: wNum (bitCode (V (x, decodeBits o))), [], [], [], [], [], [],
        [], []⟩ : ud_St).toS none
      (⟨[], [V (x, decodeBits o)], vcode, [], [], ud_vres (V (x, decodeBits o)), [], [], [], [], [],
        [], [], []⟩ : ud_St).toS 1 :=
    RunsLe.blk (ud_verdict_step _ _ rfl)
  have r6 : RunsLe (clr UK.res) none
      (⟨[], [V (x, decodeBits o)], vcode, [], [], ud_vres (V (x, decodeBits o)), [], [], [], [], [],
        [], [], []⟩ : ud_St).toS none
      (⟨[], [V (x, decodeBits o)], vcode, [], [], [], [], [], [], [], [], [], [],
        []⟩ : ud_St).toS 3 := by
    refine ((runs_clr UK.res (ud_vres (V (x, decodeBits o))) none _ (by simp)).stk ?_).mono
      (by cases V (x, decodeBits o) <;> simp [ud_vres])
    simp
  have r7 : RunsLe (clr UK.desc) none
      (⟨[], [V (x, decodeBits o)], vcode, [], [], [], [], [], [], [], [], [], [], []⟩ : ud_St).toS
      none (⟨[], [V (x, decodeBits o)], [], [], [], [], [], [], [], [], [], [], [], []⟩ : ud_St).toS
      (2 * vcode.length + 1) := by
    refine (runs_clr UK.desc vcode none _ (by simp)).stk ?_
    simp
  exact r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq r7)))))

def ud_tailB (a d lv cV qV n R : ℕ) : ℕ :=
  2 + (2 * R + 1) + (8 * R + 1) + (4 * n + 1) +
    a * (lv + (2 * n + 4 * R) + cV * (n + R + 1) ^ qV + 1) ^ d + 4 + (2 * lv + 1) +
    ((4 * n + 1) + 1 + (2 * lv + 1))

theorem ud_tailB_mono (a d lv cV qV n : ℕ) {R R' : ℕ} (h : R ≤ R') :
    ud_tailB a d lv cV qV n R ≤ ud_tailB a d lv cV qV n R' := by
  unfold ud_tailB
  gcongr

theorem ud_tail_run (I : Interp) (V : List Bool × List Bool → Bool) (vcode : List Bool)
    (cV qV : ℕ) (hV : ∀ x y : List Bool, HaltsWithin (ofWord vcode) (pairCode x y)
      (cV * (x.length + y.length + 1) ^ qV) [bitCode (V (x, y))])
    (x : List Bool) (c : Cfg) :
    RunsLe (ud_tail I) none
      (⟨[], [], vcode, [], [], resBits c, [], ud_rz x, [], [], [], [], [], []⟩ : ud_St).toS none
      (⟨[], [ud_bit V x c], [], [], [], [], [], [], [], [], [], [], [], []⟩ : ud_St).toS
      (ud_tailB I.a I.d vcode.length cV qV x.length (resBits c).length) := by
  have hx := ud_len_rz x
  cases hc : c.pc with
  | none =>
      have hr : resBits c = true :: ulist (c.stk 1) := by simp [resBits, hc]
      have hb : ud_bit V x c = V (x, decodeBits (c.stk 1)) := by simp [ud_bit, hc]
      rw [hr, hb]
      have r1 : RunsLe (blk ud_popRes) none
          (⟨[], [], vcode, [], [], true :: ulist (c.stk 1), [], ud_rz x, [], [], [], [], [], []⟩ :
            ud_St).toS (some true)
          (⟨[], [], vcode, [], [], ulist (c.stk 1), [], ud_rz x, [], [], [], [], [], []⟩ :
            ud_St).toS 1 :=
        RunsLe.blk (by simp [ud_popRes, TM2.stepAux])
      have r2 := ud_halted_run I V vcode cV qV hV x (c.stk 1)
      refine (r1.seq (RunsLe.brT (F₀ := ud_noHalt) r2)).mono ?_
      have hL := ud_len_o (c.stk 1)
      have hy := ud_len_zy (c.stk 1)
      have hd := ud_len_decode (c.stk 1)
      have hzx := ud_len_zx x
      have hpair : (ulist (pairCode x (decodeBits (c.stk 1)))).length ≤
          2 * x.length + 4 * ((ulist (c.stk 1)).length + 1) := by
        rw [ud_ulist_pair, List.length_append]
        have : (ulist ((decodeBits (c.stk 1)).map fun b => 2 + bitCode b)).length =
            (ud_zy (c.stk 1)).length := rfl
        omega
      have hBH : I.a * (vcode.length + (ulist (pairCode x (decodeBits (c.stk 1)))).length +
            cV * (x.length + (decodeBits (c.stk 1)).length + 1) ^ qV + 1) ^ I.d ≤
          I.a * (vcode.length + (2 * x.length + 4 * ((ulist (c.stk 1)).length + 1)) +
            cV * (x.length + ((ulist (c.stk 1)).length + 1) + 1) ^ qV + 1) ^ I.d := by
        gcongr
        omega
      simp only [List.length_cons, ud_tailB]
      omega
  | some k =>
      have hr : resBits c = [false] := by simp [resBits, hc]
      have hb : ud_bit V x c = false := by simp [ud_bit, hc]
      rw [hr, hb]
      have r1 : RunsLe (blk ud_popRes) none
          (⟨[], [], vcode, [], [], [false], [], ud_rz x, [], [], [], [], [], []⟩ : ud_St).toS
          (some false)
          (⟨[], [], vcode, [], [], [], [], ud_rz x, [], [], [], [], [], []⟩ : ud_St).toS 1 :=
        RunsLe.blk (by simp [ud_popRes, TM2.stepAux])
      have a1 : RunsLe (clr ud_W1) (some false)
          (⟨[], [], vcode, [], [], [], [], ud_rz x, [], [], [], [], [], []⟩ : ud_St).toS none
          (⟨[], [], vcode, [], [], [], [], [], [], [], [], [], [], []⟩ : ud_St).toS
          (2 * (ud_rz x).length + 1) := by
        refine (runs_clr ud_W1 (ud_rz x) (some false) _ (by simp)).stk ?_
        simp
      have a2 : RunsLe (blk (pushBits UK.out [false])) none
          (⟨[], [], vcode, [], [], [], [], [], [], [], [], [], [], []⟩ : ud_St).toS none
          (⟨[], [false], vcode, [], [], [], [], [], [], [], [], [], [], []⟩ : ud_St).toS 1 := by
        refine (RunsLe.blk (stepAux_pushBits UK.out [false] none _)).stk ?_
        simp
      have a3 : RunsLe (clr UK.desc) none
          (⟨[], [false], vcode, [], [], [], [], [], [], [], [], [], [], []⟩ : ud_St).toS none
          (⟨[], [false], [], [], [], [], [], [], [], [], [], [], [], []⟩ : ud_St).toS
          (2 * vcode.length + 1) := by
        refine (runs_clr UK.desc vcode none _ (by simp)).stk ?_
        simp
      have r2 : RunsLe ud_noHalt (some false)
          (⟨[], [], vcode, [], [], [], [], ud_rz x, [], [], [], [], [], []⟩ : ud_St).toS none
          (⟨[], [false], [], [], [], [], [], [], [], [], [], [], [], []⟩ : ud_St).toS
          ((2 * (ud_rz x).length + 1) + (1 + (2 * vcode.length + 1))) :=
        a1.seq (a2.seq a3)
      refine (r1.seq (RunsLe.brF (F₁ := ud_halted I) r2)).mono ?_
      simp only [List.length_cons, List.length_nil, ud_tailB]
      omega

def ud_bF (a d lp Cf K n : ℕ) : ℕ := a * (lp + 2 * n + Cf * (n + 1) ^ K + 1) ^ d

def ud_budgetB (K n : ℕ) : ℕ :=
  1 + (1 + ((K + 1) * (9 * (1 * (n + 1) ^ (K + 1)) + 2) + ((2 * (n + 1) ^ K + 1) +
    (2 * (n + 1) + 1))))

def ud_headB (a d lp Cf K n : ℕ) : ℕ :=
  (2 * n + 1) + ((4 * n + 1) + (ud_budgetB K n + (1 + (ud_bF a d lp Cf K n +
    ((2 * lp + 1) + 1)))))

theorem ud_run (I : Interp) (pw vcode : List Bool) (V : List Bool × List Bool → Bool) (cV qV : ℕ)
    (hV : ∀ x y : List Bool, HaltsWithin (ofWord vcode) (pairCode x y)
      (cV * (x.length + y.length + 1) ^ qV) [bitCode (V (x, y))])
    (Cf K : ℕ) (x : List Bool) :
    RunsLe (ud_dec I pw vcode Cf K) none (fun k => if k = UK.inp then x else []) none
      (fun k => if k = UK.out then
        [ud_bit V x (runFor (ofWord pw) (x.map bitCode) (Cf * (x.length + 1) ^ K))] else [])
      (ud_headB I.a I.d pw.length Cf K x.length +
        ud_tailB I.a I.d vcode.length cV qV x.length
          (ud_mp I.F * ud_bF I.a I.d pw.length Cf K x.length)) := by
  rw [ud_init]
  have r1 : RunsLe ud_enc none ({ ud_St.nil with inp := x }).toS none
      (⟨[], [], [], [], [], [], ud_rz x, ud_rz x, u x.length, [], [], [], [], []⟩ : ud_St).toS
      (2 * x.length + 1) := by
    refine (ud_enc_run x none _ rfl).stk ?_
    simp [ud_St.nil]
  have r2 : RunsLe (ud_mvb ud_W0 UK.ext) none
      (⟨[], [], [], [], [], [], ud_rz x, ud_rz x, u x.length, [], [], [], [], []⟩ : ud_St).toS none
      (⟨[], [], [], ud_zx x, [], [], [], ud_rz x, u x.length, [], [], [], [], []⟩ : ud_St).toS
      (2 * (ud_rz x).length + 1) := by
    refine (ud_mvb_run (by decide) (ud_rz x) none _ (by simp)).stk ?_
    simp [ud_rz]
  have r3 : RunsLe (ud_budget Cf K) none
      (⟨[], [], [], ud_zx x, [], [], [], ud_rz x, u x.length, [], [], [], [], []⟩ : ud_St).toS none
      (⟨[], [], [], ud_zx x, u (Cf * (x.length + 1) ^ K), [], [], ud_rz x, [], [], [], [], [], []⟩ :
        ud_St).toS
      (1 + (1 + (ud_powCost (x.length + 1) 1 K + ((2 * (x.length + 1) ^ K + 1) +
        (2 * (x.length + 1) + 1))))) :=
    ud_budget_run Cf K x.length none _ rfl rfl rfl rfl rfl
  have r4 : RunsLe (blk (pushBits UK.desc pw.reverse)) none
      (⟨[], [], [], ud_zx x, u (Cf * (x.length + 1) ^ K), [], [], ud_rz x, [], [], [], [], [], []⟩ :
        ud_St).toS none
      (⟨[], [], pw, ud_zx x, u (Cf * (x.length + 1) ^ K), [], [], ud_rz x, [], [], [], [], [], []⟩ :
        ud_St).toS 1 := by
    refine (RunsLe.blk (stepAux_pushBits UK.desc pw.reverse none _)).stk ?_
    simp
  have r5 : RunsLe I.F none
      (⟨[], [], pw, ud_zx x, u (Cf * (x.length + 1) ^ K), [], [], ud_rz x, [], [], [], [], [], []⟩ :
        ud_St).toS none
      (⟨[], [], pw, [], [], resBits (runFor (ofWord pw) (x.map bitCode) (Cf * (x.length + 1) ^ K)),
        [], ud_rz x, [], [], [], [], [], []⟩ : ud_St).toS
      (I.a * (pw.length + (ulist (x.map bitCode)).length + Cf * (x.length + 1) ^ K + 1) ^ I.d) := by
    have h := I.F_spec (⟨[], [], pw, ud_zx x, u (Cf * (x.length + 1) ^ K), [], [], ud_rz x, [], [],
      [], [], [], []⟩ : ud_St).toS pw (x.map bitCode) (Cf * (x.length + 1) ^ K) (by simp)
      (by simp [ud_zx]) (by simp) (by simp) (ud_priv _)
    rw [ud_interpOut] at h
    exact h
  have r6 : RunsLe (clr UK.desc) none
      (⟨[], [], pw, [], [], resBits (runFor (ofWord pw) (x.map bitCode) (Cf * (x.length + 1) ^ K)),
        [], ud_rz x, [], [], [], [], [], []⟩ : ud_St).toS none
      (⟨[], [], [], [], [], resBits (runFor (ofWord pw) (x.map bitCode) (Cf * (x.length + 1) ^ K)),
        [], ud_rz x, [], [], [], [], [], []⟩ : ud_St).toS (2 * pw.length + 1) := by
    refine (runs_clr UK.desc pw none _ (by simp)).stk ?_
    simp
  have r7 : RunsLe (blk (pushBits UK.desc vcode.reverse)) none
      (⟨[], [], [], [], [], resBits (runFor (ofWord pw) (x.map bitCode) (Cf * (x.length + 1) ^ K)),
        [], ud_rz x, [], [], [], [], [], []⟩ : ud_St).toS none
      (⟨[], [], vcode, [], [], resBits (runFor (ofWord pw) (x.map bitCode)
        (Cf * (x.length + 1) ^ K)), [], ud_rz x, [], [], [], [], [], []⟩ : ud_St).toS 1 := by
    refine (RunsLe.blk (stepAux_pushBits UK.desc vcode.reverse none _)).stk ?_
    simp
  have r8 := ud_tail_run I V vcode cV qV hV x
    (runFor (ofWord pw) (x.map bitCode) (Cf * (x.length + 1) ^ K))
  have hall := r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq (r7.seq r8))))))
  refine (hall.stk ?_).mono ?_
  · exact (ud_fin _).symm
  · have hres := ud_runsLe_len r5 UK.res
    simp only [ud_g_res, List.length_nil, zero_add] at hres
    have hz := ud_len_rz x
    have hzx : (ulist (x.map bitCode)).length ≤ 2 * x.length := ud_len_zx x
    have hBF : I.a * (pw.length + (ulist (x.map bitCode)).length + Cf * (x.length + 1) ^ K + 1) ^
        I.d ≤ ud_bF I.a I.d pw.length Cf K x.length := by
      unfold ud_bF
      gcongr
    have hR : (resBits (runFor (ofWord pw) (x.map bitCode) (Cf * (x.length + 1) ^ K))).length ≤
        ud_mp I.F * ud_bF I.a I.d pw.length Cf K x.length :=
      hres.trans (Nat.mul_le_mul_left _ hBF)
    have hT := ud_tailB_mono I.a I.d vcode.length cV qV x.length hR
    have hpow := ud_powCost_le (x.length + 1) (by omega) K 1
    simp only [ud_headB, ud_budgetB]
    omega

open Polynomial in
def ud_P (a d mp lp lv cV qV Cf K : ℕ) : Polynomial ℕ :=
  ((2 * X + 1) + ((4 * X + 1) + ((1 + (1 + (Polynomial.C (K + 1) *
      (9 * (1 * (X + 1) ^ (K + 1)) + 2) + ((2 * (X + 1) ^ K + 1) + (2 * (X + 1) + 1))))) +
    (1 + (Polynomial.C a * (Polynomial.C lp + 2 * X + Polynomial.C Cf * (X + 1) ^ K + 1) ^ d +
      ((2 * Polynomial.C lp + 1) + 1)))))) +
  (2 + (2 * (Polynomial.C mp * (Polynomial.C a * (Polynomial.C lp + 2 * X +
      Polynomial.C Cf * (X + 1) ^ K + 1) ^ d)) + 1) +
    (8 * (Polynomial.C mp * (Polynomial.C a * (Polynomial.C lp + 2 * X +
      Polynomial.C Cf * (X + 1) ^ K + 1) ^ d)) + 1) + (4 * X + 1) +
    Polynomial.C a * (Polynomial.C lv + (2 * X + 4 * (Polynomial.C mp * (Polynomial.C a *
      (Polynomial.C lp + 2 * X + Polynomial.C Cf * (X + 1) ^ K + 1) ^ d))) +
      Polynomial.C cV * (X + Polynomial.C mp * (Polynomial.C a * (Polynomial.C lp + 2 * X +
        Polynomial.C Cf * (X + 1) ^ K + 1) ^ d) + 1) ^ qV + 1) ^ d + 4 +
    (2 * Polynomial.C lv + 1) + ((4 * X + 1) + 1 + (2 * Polynomial.C lv + 1)))

theorem ud_P_eval (a d mp lp lv cV qV Cf K n : ℕ) :
    (ud_P a d mp lp lv cV qV Cf K).eval n =
      ud_headB a d lp Cf K n + ud_tailB a d lv cV qV n (mp * ud_bF a d lp Cf K n) := by
  simp only [ud_P, ud_headB, ud_budgetB, ud_tailB, ud_bF, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_ofNat]

theorem ud_machine (I : Interp) (pw vcode : List Bool) (V : List Bool × List Bool → Bool)
    (cV qV : ℕ) (hV : ∀ x y : List Bool, HaltsWithin (ofWord vcode) (pairCode x y)
      (cV * (x.length + y.length + 1) ^ qV) [bitCode (V (x, y))])
    (Cf K : ℕ) : ∃ P : Polynomial ℕ, ∀ x : List Bool,
    RunsLe (ud_dec I pw vcode Cf K) none (fun k => if k = UK.inp then x else []) none
      (fun k => if k = UK.out then
        [ud_bit V x (runFor (ofWord pw) (x.map bitCode) (Cf * (x.length + 1) ^ K))] else [])
      (P.eval x.length) := by
  refine ⟨ud_P I.a I.d (ud_mp I.F) pw.length vcode.length cV qV Cf K, fun x => ?_⟩
  rw [ud_P_eval]
  exact ud_run I pw vcode V cV qV hV Cf K x

def ud_polyTM (D : Frag UK (Option Bool)) (g : List Bool → Bool) (P : Polynomial ℕ)
    (h : ∀ x : List Bool, RunsLe D none (fun k => if k = UK.inp then x else []) none
      (fun k => if k = UK.out then [g x] else []) (P.eval x.length)) :
    TM2ComputableInPolyTime (Computability.encodingList Bool).encode
      Computability.encodingBoolBool.encode g where
  tm := toTM D UK.inp UK.out none
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := P
  outputsFun := fun x => by
    have ho := toTM_outputs D UK.inp UK.out none x [g x] _ (h x)
    have e1 : ((Computability.encodingList Bool).encode x).map (Equiv.refl Bool).invFun = x := by
      aesop
    have e2 : List.map (Equiv.refl Bool).invFun (Computability.encodingBoolBool.encode (g x)) =
        [g x] := by rfl
    refine ⟨⟨ho.choose, ?_⟩, ?_⟩
    · show (flip bind (TM2.step D.code))^[ho.choose]
          (some (initList (toTM D UK.inp UK.out none) (List.map (Equiv.refl Bool).invFun
            ((Computability.encodingList Bool).encode x)))) =
        some (haltList (toTM D UK.inp UK.out none) (List.map (Equiv.refl Bool).invFun
            (Computability.encodingBoolBool.encode (g x))))
      grind
    grind

theorem ud_eq_of_poly (I : Interp) (hC : CompileSpec) (U : B0001.Statements.Levin.BinTM)
    (hU : B0001.Statements.Levin.Sound B0001.Statements.Levin.satVerify U)
    (hP : B0001.Statements.Levin.PolyOnSat U) : B0001.Statements.PNP.PEqNP := by
  obtain ⟨PU, cU, -, hPU⟩ := hC U.tm Bool Bool bitCode bitCode bitCode_injective bitCode_injective
    U.eIn U.eOut
  obtain ⟨q, hq⟩ := hP
  obtain ⟨vcode, cV, qV, hV⟩ := vcode_exists hC satVerify_poly
  obtain ⟨P, hrun⟩ := ud_machine I (toWord PU) vcode B0001.Statements.Levin.satVerify cV qV hV
    (cU * (q.eval 1 + 1)) (q.natDegree + 1)
  refine B0001.satPIffPEqNP.1 ⟨_, ⟨ud_polyTM _ _ P hrun⟩, fun x => ?_⟩
  rw [ofWord_toWord]
  constructor
  · intro h
    unfold ud_bit at h
    split at h
    · exact ud_sat_of_verify h
    · exact absurd h (by simp)
  · intro hx
    obtain ⟨y, T, hT, hy⟩ := hq x hx
    have hs := hU x y T hy
    have hh := hPU x y T hy
    have hle : cU * (T + x.length + 1) ≤
        cU * (q.eval 1 + 1) * (x.length + 1) ^ (q.natDegree + 1) :=
      le_trans (Nat.mul_le_mul_left cU (by omega)) (ud_time_bound q cU x.length)
    obtain ⟨hpc, hstk⟩ := hh.mono hle
    simp [ud_bit, hpc, hstk, decodeBits_bitCode, hs]

theorem universalPolyIff_of (I : Interp) (hC : CompileSpec) :
    B0001.Statements.Levin.UniversalPolyIff :=
  fun U hU => ⟨ud_eq_of_poly I hC U hU.1, ud_poly_of_eq U hU⟩

theorem iff_of (I : Interp) (hC : CompileSpec)
    (hE : B0001.Statements.Levin.UniversalExists) :
    B0001.Statements.Levin.SoundPolySearcherIff := by
  constructor
  · intro hEq
    obtain ⟨U, hU⟩ := hE _ satVerify_poly
    exact ⟨U, hU.1, ud_poly_of_eq U hU hEq⟩
  · rintro ⟨U, hS, hP⟩
    exact ud_eq_of_poly I hC U hS hP

end B0001.Univ
