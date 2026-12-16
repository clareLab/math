import Mathlib
import B0001.Statements.LevinReduction
import B0001.Reductions.LinkSpec
import B0001.Machine.Theorems
import B0001.TM2.Proj

noncomputable section

namespace B0001.Link

open Turing Computability B0001.FragLib B0001.Univ

theorem lh_runs1_of_poly {f : List Bool → List Bool}
    (M : TM2ComputableInPolyTime (encodingList Bool).encode (encodingList Bool).encode f) :
    ∃ (c : List Bool) (q : Polynomial ℕ), B0001.Statements.LevinReduction.Runs1 c q f := by
  obtain ⟨P, cF, -, hP⟩ := compileSpec M.tm Bool Bool bitCode bitCode bitCode_injective
    bitCode_injective M.inputAlphabet M.outputAlphabet
  refine ⟨toWord P, Polynomial.C cF * (M.time + Polynomial.X + 1), fun x => ?_⟩
  have h1 := hP x (f x) (M.time.eval x.length) ⟨M.outputsFun x⟩
  have h2 : HaltsWithin (ofWord (toWord P)) (x.map bitCode)
      ((Polynomial.C cF * (M.time + Polynomial.X + 1)).eval x.length) ((f x).map bitCode) := by
    rw [ofWord_toWord]
    simp_all
  exact (stackBridge _ _ _ _).2 h2

theorem lh_runs2_of_poly {g : List Bool × List Bool → List Bool}
    (M : TM2ComputableInPolyTime (encodingProd (encodingList Bool) (encodingList Bool)).encode
      (encodingList Bool).encode g) :
    ∃ (c : List Bool) (q : Polynomial ℕ), B0001.Statements.LevinReduction.Runs2 c q g := by
  obtain ⟨P, cF, -, hP⟩ := compileSpec M.tm (Bool ⊕ Bool) Bool ud_ei bitCode ud_ei_inj
    bitCode_injective M.inputAlphabet M.outputAlphabet
  refine ⟨toWord P, Polynomial.C cF * (M.time + Polynomial.X + 1), fun x y => ?_⟩
  have h1 := hP (x.map Sum.inl ++ y.map Sum.inr) (g (x, y)) _ ⟨M.outputsFun (x, y)⟩
  rw [ud_pair_map] at h1
  have h2 : HaltsWithin (ofWord (toWord P)) (pairCode x y)
      ((Polynomial.C cF * (M.time + Polynomial.X + 1)).eval (x.length + y.length))
      ((g (x, y)).map bitCode) := by
    rw [ofWord_toWord]
    refine h1.mono (le_of_eq ?_)
    simp [encodingProd, encodingList, add_assoc]
  exact (stackBridge _ _ _ _).2 h2

def lh_poly (D : Frag UK (Option Bool)) (f : List Bool → List Bool) (P : Polynomial ℕ)
    (h : ∀ x : List Bool, RunsLe D none (fun k => if k = UK.inp then x else []) none
      (fun k => if k = UK.out then f x else []) (P.eval x.length)) :
    TM2ComputableInPolyTime (encodingList Bool).encode (encodingList Bool).encode f where
  tm := toTM D UK.inp UK.out none
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := P
  outputsFun := fun x => by
    have ho := toTM_outputs D UK.inp UK.out none x (f x) _ (h x)
    have e1 : List.map (Equiv.refl Bool).invFun ((encodingList Bool).encode x) = x := by aesop
    have e2 : List.map (Equiv.refl Bool).invFun ((encodingList Bool).encode (f x)) = f x := by aesop
    refine ⟨⟨ho.choose, ?_⟩, ?_⟩
    · show (flip bind (TM2.step D.code))^[ho.choose]
          (some (initList (toTM D UK.inp UK.out none) (List.map (Equiv.refl Bool).invFun
            ((encodingList Bool).encode x)))) =
        some (haltList (toTM D UK.inp UK.out none) (List.map (Equiv.refl Bool).invFun
            ((encodingList Bool).encode (f x))))
      grind
    grind

section ProjR

open B0001.Proj

def lh_isRight (s : Pσ) : Bool :=
  match s with
  | some (.inr _) => true
  | _ => false

def lh_rightOr (s : Pσ) : Bool :=
  match s with
  | some (.inr b) => b
  | _ => false

def lh_projRProg : Bool → TM2.Stmt PΓ Bool Pσ
  | false => .pop .inp (fun _ o => o)
      (.branch (fun s => s.isSome)
        (.branch lh_isRight
          (.push .aux lh_rightOr (.load (fun _ => none) (.goto fun _ => false)))
          (.load (fun _ => none) (.goto fun _ => false)))
        (.goto fun _ => true))
  | true => .pop .aux (fun _ o => o.map Sum.inl)
      (.branch (fun s => s.isSome)
        (.push .out leftOr (.load (fun _ => none) (.goto fun _ => true)))
        .halt)

abbrev lh_projRTM : FinTM2 where
  K := PK
  k₀ := .inp
  k₁ := .out
  Γ := PΓ
  Λ := Bool
  main := false
  σ := Pσ
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ Bool))
  m := lh_projRProg

theorem lh_scanR_inl (s : Pσ) (b : Bool) (i : List (Bool ⊕ Bool)) (a o : List Bool) :
    flip bind (TM2.step lh_projRProg) (some ⟨some false, s, pstk (.inl b :: i) a o⟩) =
      some ⟨some false, none, pstk i a o⟩ :=
  congrArg some (cfg_ext rfl rfl (fun k => by cases k <;> rfl))

theorem lh_scanR_inr (s : Pσ) (b : Bool) (i : List (Bool ⊕ Bool)) (a o : List Bool) :
    flip bind (TM2.step lh_projRProg) (some ⟨some false, s, pstk (.inr b :: i) a o⟩) =
      some ⟨some false, none, pstk i (b :: a) o⟩ :=
  congrArg some (cfg_ext rfl rfl (fun k => by cases k <;> rfl))

theorem lh_scanR_nil (s : Pσ) (a o : List Bool) :
    flip bind (TM2.step lh_projRProg) (some ⟨some false, s, pstk [] a o⟩) =
      some ⟨some true, none, pstk [] a o⟩ :=
  congrArg some (cfg_ext rfl rfl (fun k => by cases k <;> rfl))

theorem lh_flushR_cons (s : Pσ) (b : Bool) (a o : List Bool) :
    flip bind (TM2.step lh_projRProg) (some ⟨some true, s, pstk [] (b :: a) o⟩) =
      some ⟨some true, none, pstk [] a (b :: o)⟩ :=
  congrArg some (cfg_ext rfl rfl (fun k => by cases k <;> rfl))

theorem lh_flushR_nil (s : Pσ) (o : List Bool) :
    flip bind (TM2.step lh_projRProg) (some ⟨some true, s, pstk [] [] o⟩) =
      some ⟨none, none, pstk [] [] o⟩ :=
  congrArg some (cfg_ext rfl rfl (fun k => by cases k <;> rfl))

theorem lh_scanR_loop : ∀ (L : List (Bool ⊕ Bool)) (s : Pσ) (a o : List Bool),
    (flip bind (TM2.step lh_projRProg))^[L.length + 1] (some ⟨some false, s, pstk L a o⟩) =
      some ⟨some true, none, pstk [] ((L.filterMap Sum.getRight?).reverse ++ a) o⟩
  | [], s, a, o => by
      rw [List.length_nil, Function.iterate_one, lh_scanR_nil]; rfl
  | .inl b :: L, s, a, o => by
      rw [List.length_cons, Function.iterate_succ_apply, lh_scanR_inl, lh_scanR_loop L none a o]
      rfl
  | .inr b :: L, s, a, o => by
      rw [List.length_cons, Function.iterate_succ_apply, lh_scanR_inr,
        lh_scanR_loop L none (b :: a) o]
      simp

theorem lh_flushR_loop : ∀ (a : List Bool) (s : Pσ) (o : List Bool),
    (flip bind (TM2.step lh_projRProg))^[a.length + 1] (some ⟨some true, s, pstk [] a o⟩) =
      some ⟨none, none, pstk [] [] (a.reverse ++ o)⟩
  | [], s, o => by
      rw [List.length_nil, Function.iterate_one, lh_flushR_nil]; rfl
  | b :: a, s, o => by
      rw [List.length_cons, Function.iterate_succ_apply, lh_flushR_cons,
        lh_flushR_loop a none (b :: o)]
      simp

theorem lh_projR_run (x w : List Bool) :
    (flip bind (TM2.step lh_projRProg))^[(w.reverse.length + 1) +
        ((x.map Sum.inl ++ w.map Sum.inr).length + 1)]
      (some ⟨some false, none, pstk (x.map Sum.inl ++ w.map Sum.inr) [] []⟩) =
      some ⟨none, none, pstk [] [] w⟩ := by
  rw [Function.iterate_add_apply, lh_scanR_loop]
  have hf : ((x.map Sum.inl ++ w.map Sum.inr).filterMap Sum.getRight?).reverse ++ [] =
      w.reverse := by
    simp [List.filterMap_append, List.filterMap_map, Function.comp_def]
  rw [hf, lh_flushR_loop]
  simp

def lh_projRPoly :
    TM2ComputableInPolyTime (encodingProd (encodingList Bool) (encodingList Bool)).encode
      (encodingList Bool).encode (Prod.snd : List Bool × List Bool → List Bool) where
  tm := lh_projRTM
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := 2 * Polynomial.X + 2
  outputsFun := fun ⟨x, w⟩ => by
    have hin : List.map (Equiv.refl (Bool ⊕ Bool)).invFun
        ((encodingProd (encodingList Bool) (encodingList Bool)).encode (x, w)) =
        x.map Sum.inl ++ w.map Sum.inr := by aesop
    have hout : List.map (Equiv.refl Bool).invFun ((encodingList Bool).encode w) = w := by aesop
    have hi : initList lh_projRTM (x.map Sum.inl ++ w.map Sum.inr) =
        ⟨some false, none, pstk (x.map Sum.inl ++ w.map Sum.inr) [] []⟩ :=
      cfg_ext rfl rfl (fun k => by cases k <;> rfl)
    have hh : haltList lh_projRTM w = ⟨none, none, pstk [] [] w⟩ :=
      cfg_ext rfl rfl (fun k => by cases k <;> rfl)
    refine ⟨⟨(w.reverse.length + 1) + ((x.map Sum.inl ++ w.map Sum.inr).length + 1), ?_⟩, ?_⟩
    · show (flip bind (TM2.step lh_projRProg))^[_]
        (some (initList lh_projRTM (List.map (Equiv.refl (Bool ⊕ Bool)).invFun
          ((encodingProd (encodingList Bool) (encodingList Bool)).encode (x, w))))) =
        some (haltList lh_projRTM (List.map (Equiv.refl Bool).invFun
          ((encodingList Bool).encode w)))
      rw [hin, hout, hi, hh]
      exact lh_projR_run x w
    · simp [encodingProd, encodingList]
      omega

end ProjR

theorem lh_eval_mono (p : Polynomial ℕ) {m n : ℕ} (h : m ≤ n) : p.eval m ≤ p.eval n := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

theorem lh_out_le {p : List Bool} {e : List ℕ} {t : ℕ} {o : List ℕ}
    (h : HaltsWithin (ofWord p) e t o) : o.length ≤ t := by
  rw [← h.2]
  exact ls_runFor_len _ e t

theorem lh_nil_halts (e : List ℕ) : HaltsWithin (ofWord []) e 1 [] := by
  have h : ofWord ([] : List Bool) = [] := ofWord_toWord []
  rw [h]
  exact ⟨rfl, rfl⟩

theorem lh_len_bits (y : List Bool) : (ulist (y.map bitCode)).length ≤ 2 * y.length :=
  ud_len_zx y

theorem lh_len_pair (x y : List Bool) :
    (ulist (pairCode x y)).length ≤ 2 * x.length + 4 * y.length := by
  rw [ud_ulist_pair, List.length_append]
  have h1 := ud_len_zx x
  have h2 := ud_len_zy' y
  omega

def lh_popRes : TM2.Stmt (BΓ UK) Unit (Option Bool) := .pop UK.res (fun _ _ => none) .halt

theorem lh_popRes_run (s : ud_St) (v : Option Bool) (b : Bool) (r : List Bool)
    (h : s.res = b :: r) :
    RunsLe (blk lh_popRes) v s.toS none { s with res := r }.toS 1 :=
  RunsLe.blk (by simp [lh_popRes, TM2.stepAux, h])

def lh_load : Frag UK (Option Bool) := seq ud_enc (seq (clr ud_W2) (ud_mvb ud_W0 UK.ext))

theorem lh_load_run (x : List Bool) :
    RunsLe lh_load none ({ ud_St.nil with inp := x }).toS none
      (⟨[], [], [], ud_zx x, [], [], [], ud_rz x, [], [], [], [], [], []⟩ : ud_St).toS
      (8 * x.length + 3) := by
  have r1 : RunsLe ud_enc none ({ ud_St.nil with inp := x }).toS none
      (⟨[], [], [], [], [], [], ud_rz x, ud_rz x, u x.length, [], [], [], [], []⟩ : ud_St).toS
      (2 * x.length + 1) := by
    refine (ud_enc_run x none _ rfl).stk ?_
    simp [ud_St.nil]
  have r2 : RunsLe (clr ud_W2) none
      (⟨[], [], [], [], [], [], ud_rz x, ud_rz x, u x.length, [], [], [], [], []⟩ : ud_St).toS none
      (⟨[], [], [], [], [], [], ud_rz x, ud_rz x, [], [], [], [], [], []⟩ : ud_St).toS
      (2 * x.length + 1) := by
    refine ((runs_clr ud_W2 (u x.length) none _ (by simp)).stk ?_).mono (by simp)
    simp
  have r3 : RunsLe (ud_mvb ud_W0 UK.ext) none
      (⟨[], [], [], [], [], [], ud_rz x, ud_rz x, [], [], [], [], [], []⟩ : ud_St).toS none
      (⟨[], [], [], ud_zx x, [], [], [], ud_rz x, [], [], [], [], [], []⟩ : ud_St).toS
      (2 * (ud_rz x).length + 1) := by
    refine (ud_mvb_run (by decide) (ud_rz x) none _ (by simp)).stk ?_
    simp [ud_rz]
  have hz := ud_len_rz x
  exact (r1.seq (r2.seq r3)).mono (by omega)

def lh_runD (I : Interp) : Frag UK (Option Bool) := seq I.H (clr UK.desc)

theorem lh_runD_run (I : Interp) (p : List Bool) (e : List ℕ) (t : ℕ) (o : List ℕ)
    (hp : HaltsWithin (ofWord p) e t o) (s : ud_St) (hd : s.desc = p) (he : s.ext = ulist e)
    (hf : s.budget = []) (hr : s.res = []) :
    RunsLe (lh_runD I) none s.toS none
      { s with desc := [], ext := [], budget := [], res := true :: ulist o }.toS
      (I.a * (p.length + (ulist e).length + t + 1) ^ I.d + (2 * p.length + 1)) := by
  have r1 := I.H_spec s.toS p e t (by simp [hd]) (by simp [he]) (by simp [hf]) (by simp [hr])
    (ud_priv s) hp.1
  rw [ud_interpOut] at r1
  have hres : resBits (runFor (ofWord p) e t) = true :: ulist o := by
    simp [resBits, hp.1, hp.2]
  rw [hres] at r1
  have r2 := runs_clr UK.desc p none
    ({ s with ext := [], budget := [], res := true :: ulist o }).toS (by simp [hd])
  refine (r1.seq r2).stk ?_
  simp

def lh_run (I : Interp) (p : List Bool) : Frag UK (Option Bool) :=
  seq (blk (pushBits UK.desc p.reverse)) (lh_runD I)

theorem lh_run_run (I : Interp) (p : List Bool) (e : List ℕ) (t : ℕ) (o : List ℕ)
    (hp : HaltsWithin (ofWord p) e t o) (s : ud_St) (hd : s.desc = []) (he : s.ext = ulist e)
    (hf : s.budget = []) (hr : s.res = []) :
    RunsLe (lh_run I p) none s.toS none
      { s with desc := [], ext := [], budget := [], res := true :: ulist o }.toS
      (1 + (I.a * (p.length + (ulist e).length + t + 1) ^ I.d + (2 * p.length + 1))) := by
  have r1 : RunsLe (blk (pushBits UK.desc p.reverse)) none s.toS none
      { s with desc := p }.toS 1 := by
    refine (RunsLe.blk (stepAux_pushBits UK.desc p.reverse none _)).stk ?_
    simp [hd]
  have r2 := lh_runD_run I p e t o hp { s with desc := p } rfl he hf hr
  refine (r1.seq r2).stk ?_
  simp

def lh_mv2 : Frag UK (Option Bool) := seq (ud_mvb UK.res ud_W5) (ud_mvb ud_W5 UK.ext)

theorem lh_mv2_run (s : ud_St) (l : List Bool) (hr : s.res = l) (he : s.ext = [])
    (h5 : s.w5 = []) :
    RunsLe lh_mv2 none s.toS none { s with res := [], ext := l }.toS (4 * l.length + 2) := by
  have r1 : RunsLe (ud_mvb UK.res ud_W5) none s.toS none
      { s with res := [], w5 := l.reverse }.toS (2 * l.length + 1) := by
    refine (ud_mvb_run (by decide) l none _ (by simp [hr])).stk ?_
    simp [h5]
  have r2 : RunsLe (ud_mvb ud_W5 UK.ext) none { s with res := [], w5 := l.reverse }.toS none
      { s with res := [], ext := l }.toS (2 * l.length + 1) := by
    refine ((ud_mvb_run (by decide) l.reverse none _ (by simp)).stk ?_).mono (by simp)
    simp [he, h5]
  exact (r1.seq r2).mono (by omega)

def lh_pair : Frag UK (Option Bool) :=
  seq (blk lh_popRes) (seq ud_conv (seq (ud_mvb ud_W3 UK.ext) (ud_mvb ud_W1 UK.ext)))

theorem lh_pair_run (s : ud_St) (x : List Bool) (o : List ℕ) (hr : s.res = true :: ulist o)
    (he : s.ext = []) (h1 : s.w1 = ud_rz x) (h3 : s.w3 = []) (h4 : s.w4 = []) :
    RunsLe lh_pair none s.toS none
      { s with res := [], ext := ulist (pairCode x (decodeBits o)), w1 := [] }.toS
      (1 + ((2 * (ulist o).length + 1) + ((2 * (ud_zy o).length + 1) +
        (2 * (ud_rz x).length + 1)))) := by
  have hcv := ud_cv_ulist o
  have r0 := lh_popRes_run s none true (ulist o) hr
  have r1 : RunsLe ud_conv none { s with res := ulist o }.toS none
      { s with res := [], w3 := (ud_zy o).reverse }.toS (2 * (ulist o).length + 1) := by
    refine (ud_conv_run (ulist o) false none { s with res := ulist o } rfl
      (by simp [h4, ud_flag])).stk ?_
    simp [hcv.1, hcv.2, ud_flag, h3, h4]
  have r2 : RunsLe (ud_mvb ud_W3 UK.ext) none { s with res := [], w3 := (ud_zy o).reverse }.toS
      none { s with res := [], ext := ud_zy o }.toS (2 * (ud_zy o).length + 1) := by
    refine ((ud_mvb_run (by decide) (ud_zy o).reverse none _ (by simp)).stk ?_).mono (by simp)
    simp [he, h3]
  have r3 : RunsLe (ud_mvb ud_W1 UK.ext) none { s with res := [], ext := ud_zy o }.toS none
      { s with res := [], ext := ulist (pairCode x (decodeBits o)), w1 := [] }.toS
      (2 * (ud_rz x).length + 1) := by
    refine (ud_mvb_run (by decide) (ud_rz x) none _ (by simp [h1])).stk ?_
    simp [ud_rz, ud_ulist_pair, ud_zy]
  exact r0.seq (r1.seq (r2.seq r3))

def lh_out : Frag UK (Option Bool) :=
  seq (blk lh_popRes) (seq (ls_dec UK.res ud_W6) (ud_mvb ud_W6 UK.out))

theorem lh_out_run (s : ud_St) (o : List ℕ) (hr : s.res = true :: ulist o) (h6 : s.w6 = [])
    (ho : s.out = []) :
    RunsLe lh_out none s.toS none { s with res := [], out := decodeBits o }.toS
      (1 + ((3 * (ulist o).length + 1) + (2 * o.length + 1))) := by
  have r0 := lh_popRes_run s none true (ulist o) hr
  have r1 : RunsLe (ls_dec UK.res ud_W6) none { s with res := ulist o }.toS none
      { s with res := [], w6 := (decodeBits o).reverse }.toS (3 * (ulist o).length + 1) := by
    refine (ls_runs_dec (by decide) o none _ (by simp)).stk ?_
    simp [h6]
  have r2 : RunsLe (ud_mvb ud_W6 UK.out) none { s with res := [], w6 := (decodeBits o).reverse }.toS
      none { s with res := [], out := decodeBits o }.toS (2 * o.length + 1) := by
    refine ((ud_mvb_run (by decide) (decodeBits o).reverse none _ (by simp)).stk ?_).mono
      (by simp [decodeBits])
    simp [ho, h6]
  exact r0.seq (r1.seq r2)

open Polynomial in
def lh_M (q : Polynomial ℕ) : Polynomial ℕ := X + q + q.comp q + q.comp (X + q.comp q + 1) + 2

theorem lh_M_eval (q : Polynomial ℕ) (n : ℕ) :
    (lh_M q).eval n =
      n + q.eval n + q.eval (q.eval n) + q.eval (n + q.eval (q.eval n) + 1) + 2 := by
  simp [lh_M, Polynomial.eval_comp]

theorem lh_M_bounds (q : Polynomial ℕ) (n a b : ℕ) (ha : a ≤ q.eval n)
    (hb : b ≤ q.eval a + 1) :
    n ≤ (lh_M q).eval n ∧ q.eval n ≤ (lh_M q).eval n ∧ q.eval a + 1 ≤ (lh_M q).eval n ∧
      q.eval (n + b) + 1 ≤ (lh_M q).eval n := by
  rw [lh_M_eval]
  have e1 : q.eval a ≤ q.eval (q.eval n) := lh_eval_mono q ha
  have e2 : q.eval (n + b) ≤ q.eval (n + q.eval (q.eval n) + 1) := lh_eval_mono q (by omega)
  omega

def lh_Q (a d L m : ℕ) : ℕ := a * (L + 8 * m + 1) ^ d

def lh_T (a d L m : ℕ) : ℕ := 3 * lh_Q a d L m + 100 * m + 6 * L + 50

theorem lh_Q_le (a d p e t L m : ℕ) (h : p + e + t ≤ L + 8 * m) :
    a * (p + e + t + 1) ^ d ≤ lh_Q a d L m := by
  unfold lh_Q
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

open Polynomial in
def lh_P (a d L : ℕ) (M : Polynomial ℕ) : Polynomial ℕ :=
  C 3 * (C a * (C L + C 8 * M + 1) ^ d) + C 100 * M + C (6 * L + 50)

theorem lh_P_eval (a d L : ℕ) (M : Polynomial ℕ) (n : ℕ) :
    (lh_P a d L M).eval n = lh_T a d L (M.eval n) := by
  simp only [lh_P, lh_T, lh_Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_one]
  omega

end B0001.Link
