import Mathlib
import B0001.Statements.Diagonal
import B0001.Machine.BoundedHaltingDecider

noncomputable section

namespace B0001.Diagonal

open Turing Computability B0001.TM2Block B0001.Univ

section Comp

variable {α β γ αΓ βΓ γΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
  {f : α → β} {g : β → γ}

def dx_comp (M₁ : TM2ComputableInTime ea eb f) (M₂ : TM2ComputableInPolyTime eb ec g) (d : βΓ)
    (L : ℕ → ℕ) (hL : ∀ a, (eb (f a)).length ≤ L (ea a).length) :
    TM2ComputableInTime ea ec (g ∘ f) where
  tm := TMComp.compTM M₁.tm M₂.tm (fun x => M₂.inputAlphabet.symm (M₁.outputAlphabet x))
    (M₂.inputAlphabet.symm d)
  inputAlphabet := M₁.inputAlphabet
  outputAlphabet := M₂.outputAlphabet
  time := fun n => M₁.time n + 2 * (L n + 1) + M₂.time.eval (L n)
  outputsFun := fun a =>
    let h₁ := M₁.outputsFun a
    let h₂ := M₂.outputsFun (f a)
    { steps := h₂.steps + (((eb (f a)).length + 1) + (((eb (f a)).length + 1) + h₁.steps))
      evals_in_steps := by
        have e := TMComp.comp_run M₁.tm M₂.tm
          (fun x => M₂.inputAlphabet.symm (M₁.outputAlphabet x)) (M₂.inputAlphabet.symm d)
          (List.map M₁.inputAlphabet.invFun (ea a)) (List.map M₁.outputAlphabet.invFun (eb (f a)))
          (List.map M₂.inputAlphabet.invFun (eb (f a)))
          (List.map M₂.outputAlphabet.invFun (ec (g (f a))))
          (by simp [List.map_map, Function.comp_def]) h₁.steps h₂.steps
          h₁.evals_in_steps h₂.evals_in_steps
        aesop
      steps_le_m := by
        have s1 : h₁.steps ≤ M₁.time (ea a).length := h₁.steps_le_m
        have s2 : h₂.steps ≤ M₂.time.eval (eb (f a)).length := h₂.steps_le_m
        have hl := hL a
        have hm := TMComp.eval_mono_nat M₂.time hl
        omega }

end Comp

def dx_timeTM (D : Block UK (Option Bool)) (f : List Bool → List Bool) (T : ℕ → ℕ)
    (h : ∀ x : List Bool, RunsLe D none (fun k => if k = UK.inp then x else []) none
      (fun k => if k = UK.out then f x else []) (T x.length)) :
    TM2ComputableInTime (encodingList Bool).encode (encodingList Bool).encode f where
  tm := toTM D UK.inp UK.out none
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := T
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

def dx_readB : TM2.Stmt (BΓ UK) Unit (Option Bool) :=
  .push ud_W0 (fun v => v.getD false) (.push ud_W1 (fun v => v.getD false)
    (.push ud_W2 (fun _ => true) (.push ud_W3 (fun _ => true) (.load (fun _ => none) .halt))))

def dx_read : Block UK (Option Bool) := loop (popTest UK.inp) (blk dx_readB)

theorem dx_readB_step (b : Bool) (s : ud_St) : TM2.stepAux dx_readB (some b) s.toS =
    ⟨none, none, { s with
      w0 := b :: s.w0, w1 := b :: s.w1, w2 := true :: s.w2, w3 := true :: s.w3 }.toS⟩ := by
  simp [dx_readB, TM2.stepAux]

theorem dx_read_run : ∀ (x : List Bool) (v : Option Bool) (s : ud_St), s.inp = x →
    RunsLe dx_read v s.toS none
      { s with
        inp := [], w0 := x.reverse ++ s.w0, w1 := x.reverse ++ s.w1,
        w2 := u x.length ++ s.w2, w3 := u x.length ++ s.w3 }.toS (2 * x.length + 1)
  | [], v, s, h => by
      refine (RunsLe.exit (popTest_none UK.inp v s.toS (by simp [h]))).stk ?_
      congr 1
      cases s
      simp_all
  | b :: x, v, s, h => by
      have h1 := popTest_some UK.inp v s.toS b x (by simp [h])
      rw [ud_s_inp] at h1
      have ih := dx_read_run x none
        { s with
          inp := x, w0 := b :: s.w0, w1 := b :: s.w1, w2 := true :: s.w2, w3 := true :: s.w3 } rfl
      refine ((RunsLe.iter h1 (RunsLe.blk (dx_readB_step b _)) ih).stk ?_).mono
        (by simp only [List.length_cons]; omega)
      congr 1
      all_goals simp [List.replicate_succ']

def dx_dbl : Block UK (Option Bool) := seq (Search.SC.scale ud_W5 ud_W6 2) (mv ud_W6 ud_W5)

theorem dx_dbl_run (m : ℕ) (v : Option Bool) (s : ud_St) (h5 : s.w5 = u m) (h6 : s.w6 = []) :
    RunsLe dx_dbl v s.toS none { s with w5 := u (m * 2) }.toS (6 * m + 2) := by
  have r1 : RunsLe (Search.SC.scale ud_W5 ud_W6 2) v s.toS none
      { s with w5 := [], w6 := u (m * 2) }.toS (2 * m + 1) := by
    refine (Search.SC.runs_scale (a := ud_W5) (b := ud_W6) (by decide) 2 m v _
      (by simp [h5])).stk ?_
    simp [h6]
  have r2 : RunsLe (mv ud_W6 ud_W5) none { s with w5 := [], w6 := u (m * 2) }.toS none
      { s with w5 := u (m * 2) }.toS (2 * (m * 2) + 1) := by
    refine (runs_mv (a := ud_W6) (b := ud_W5) (by decide) (m * 2) none _ (by simp)).stk ?_
    simp [h6]
  exact (r1.seq r2).mono (by omega)

def dx_cost : ℕ → ℕ → ℕ
  | _, 0 => 1
  | m, k + 1 => dx_cost (m * 2) k + (6 * m + 2) + 1

def dx_pow : Block UK (Option Bool) := loop (popTest ud_W3) dx_dbl

theorem dx_pow_run : ∀ (k m : ℕ) (v : Option Bool) (s : ud_St), s.w3 = u k → s.w5 = u m →
    s.w6 = [] →
    RunsLe dx_pow v s.toS none { s with w3 := [], w5 := u (m * 2 ^ k) }.toS (dx_cost m k)
  | 0, m, v, s, h3, h5, h6 => by
      refine (RunsLe.exit (popTest_none ud_W3 v s.toS (by simp [h3]))).stk ?_
      congr 1
      cases s
      simp_all
  | k + 1, m, v, s, h3, h5, h6 => by
      have h1 := popTest_some ud_W3 v s.toS true (u k) (by simp [h3, List.replicate_succ])
      rw [ud_s_w3] at h1
      have hb := dx_dbl_run m (some true) { s with w3 := u k } h5 h6
      have ih := dx_pow_run k (m * 2) none { s with w3 := u k, w5 := u (m * 2) } rfl rfl h6
      refine (RunsLe.iter h1 hb ih).stk ?_
      rw [pow_succ', ← mul_assoc]

theorem dx_cost_le : ∀ k m : ℕ, dx_cost m k + 6 * m ≤ 6 * (m * 2 ^ k) + 3 * k + 1
  | 0, m => by
      simp only [dx_cost, pow_zero, mul_one]
      omega
  | k + 1, m => by
      have ih := dx_cost_le k (m * 2)
      have e : m * 2 * 2 ^ k = m * 2 ^ (k + 1) := by rw [pow_succ', mul_assoc]
      rw [e] at ih
      simp only [dx_cost]
      omega

def dx_M : Block UK (Option Bool) :=
  seq dx_read
  (seq (ud_mvb ud_W0 UK.out)
  (seq (ud_mvb ud_W1 UK.out)
  (seq (blk (pushBits UK.out [false]))
  (seq (mv ud_W2 UK.out)
  (seq (blk (pushBits UK.out [false]))
  (seq (blk (pushU ud_W5 1))
  (seq dx_pow (mv ud_W5 UK.out))))))))

def dx_B (n : ℕ) : ℕ :=
  (2 * n + 1) + ((2 * n + 1) + ((2 * n + 1) + (1 + ((2 * n + 1) + (1 + (1 + (dx_cost 1 n +
    (2 * 2 ^ n + 1))))))))

theorem dx_M_run (p : List Bool) :
    RunsLe dx_M none (fun k => if k = UK.inp then p else []) none
      (fun k => if k = UK.out then B0001.BoundedHalting.bhInst p p (2 ^ p.length) else [])
      (dx_B p.length) := by
  rw [ud_init]
  have b1 : RunsLe dx_read none ({ ud_St.nil with inp := p }).toS none
      (⟨[], [], [], [], [], [], p.reverse, p.reverse, u p.length, u p.length, [], [], [], []⟩ :
        ud_St).toS (2 * p.length + 1) := by
    refine (dx_read_run p none _ rfl).stk ?_
    simp [ud_St.nil]
  have b2 : RunsLe (ud_mvb ud_W0 UK.out) none
      (⟨[], [], [], [], [], [], p.reverse, p.reverse, u p.length, u p.length, [], [], [], []⟩ :
        ud_St).toS none
      (⟨[], p, [], [], [], [], [], p.reverse, u p.length, u p.length, [], [], [], []⟩ :
        ud_St).toS (2 * p.length + 1) := by
    refine ((ud_mvb_run (a := ud_W0) (b := UK.out) (by decide) p.reverse none _
      (by simp)).stk ?_).mono (by simp)
    simp
  have b3 : RunsLe (ud_mvb ud_W1 UK.out) none
      (⟨[], p, [], [], [], [], [], p.reverse, u p.length, u p.length, [], [], [], []⟩ :
        ud_St).toS none
      (⟨[], p ++ p, [], [], [], [], [], [], u p.length, u p.length, [], [], [], []⟩ :
        ud_St).toS (2 * p.length + 1) := by
    refine ((ud_mvb_run (a := ud_W1) (b := UK.out) (by decide) p.reverse none _
      (by simp)).stk ?_).mono (by simp)
    simp
  have b4 : RunsLe (blk (pushBits UK.out [false])) none
      (⟨[], p ++ p, [], [], [], [], [], [], u p.length, u p.length, [], [], [], []⟩ :
        ud_St).toS none
      (⟨[], false :: (p ++ p), [], [], [], [], [], [], u p.length, u p.length, [], [], [], []⟩ :
        ud_St).toS 1 := by
    refine (RunsLe.blk (stepAux_pushBits UK.out [false] none _)).stk ?_
    simp
  have b5 : RunsLe (mv ud_W2 UK.out) none
      (⟨[], false :: (p ++ p), [], [], [], [], [], [], u p.length, u p.length, [], [], [], []⟩ :
        ud_St).toS none
      (⟨[], u p.length ++ false :: (p ++ p), [], [], [], [], [], [], [], u p.length, [], [], [],
        []⟩ : ud_St).toS (2 * p.length + 1) := by
    refine (runs_mv (a := ud_W2) (b := UK.out) (by decide) p.length none _ (by simp)).stk ?_
    simp
  have b6 : RunsLe (blk (pushBits UK.out [false])) none
      (⟨[], u p.length ++ false :: (p ++ p), [], [], [], [], [], [], [], u p.length, [], [], [],
        []⟩ : ud_St).toS none
      (⟨[], false :: (u p.length ++ false :: (p ++ p)), [], [], [], [], [], [], [], u p.length,
        [], [], [], []⟩ : ud_St).toS 1 := by
    refine (RunsLe.blk (stepAux_pushBits UK.out [false] none _)).stk ?_
    simp
  have b7 : RunsLe (blk (pushU ud_W5 1)) none
      (⟨[], false :: (u p.length ++ false :: (p ++ p)), [], [], [], [], [], [], [], u p.length,
        [], [], [], []⟩ : ud_St).toS none
      (⟨[], false :: (u p.length ++ false :: (p ++ p)), [], [], [], [], [], [], [], u p.length,
        [], u 1, [], []⟩ : ud_St).toS 1 := by
    refine (RunsLe.blk (stepAux_pushU ud_W5 1 none _)).stk ?_
    simp
  have b8 : RunsLe dx_pow none
      (⟨[], false :: (u p.length ++ false :: (p ++ p)), [], [], [], [], [], [], [], u p.length,
        [], u 1, [], []⟩ : ud_St).toS none
      (⟨[], false :: (u p.length ++ false :: (p ++ p)), [], [], [], [], [], [], [], [], [],
        u (2 ^ p.length), [], []⟩ : ud_St).toS (dx_cost 1 p.length) := by
    refine (dx_pow_run p.length 1 none _ rfl rfl rfl).stk ?_
    simp
  have b9 : RunsLe (mv ud_W5 UK.out) none
      (⟨[], false :: (u p.length ++ false :: (p ++ p)), [], [], [], [], [], [], [], [], [],
        u (2 ^ p.length), [], []⟩ : ud_St).toS none
      (⟨[], u (2 ^ p.length) ++ false :: (u p.length ++ false :: (p ++ p)), [], [], [], [], [],
        [], [], [], [], [], [], []⟩ : ud_St).toS (2 * 2 ^ p.length + 1) := by
    refine (runs_mv (a := ud_W5) (b := UK.out) (by decide) (2 ^ p.length) none _ (by simp)).stk ?_
    simp
  exact (b1.seq (b2.seq (b3.seq (b4.seq (b5.seq (b6.seq (b7.seq (b8.seq b9)))))))).stk
    (ud_fin _).symm

def dx_instTM : TM2ComputableInTime (encodingList Bool).encode (encodingList Bool).encode
    (fun p : List Bool => B0001.BoundedHalting.bhInst p p (2 ^ p.length)) :=
  dx_timeTM dx_M _ dx_B dx_M_run

theorem dx_inst_length (p : List Bool) :
    (B0001.BoundedHalting.bhInst p p (2 ^ p.length)).length = 2 ^ p.length + 3 * p.length + 2 := by
  rw [BoundedHalting.bh_progInst_length]
  omega

theorem dx_two_pow_add (a b : ℕ) : 2 ^ a + 2 ^ b ≤ 2 ^ (a + b + 1) := by
  have h1 : 2 ^ a ≤ 2 ^ (a + b) := Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right a b)
  have h2 : 2 ^ b ≤ 2 ^ (a + b) := Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left b a)
  omega

theorem dx_exp_le (c d n : ℕ) : n + 5 + (c + (n + 2) * d) + 1 ≤ (c + 2 * d + 7) * (n + 1) := by
  grind

theorem dx_B_le (n : ℕ) : dx_B n ≤ 8 * 2 ^ n + 11 * n + 3 := by
  have hc := dx_cost_le n 1
  rw [one_mul] at hc
  unfold dx_B
  omega

theorem dx_total_le (P : Polynomial ℕ) (n : ℕ) :
    dx_B n + 2 * (2 ^ n + 3 * n + 2 + 1) + P.eval (2 ^ n + 3 * n + 2) ≤
      2 ^ ((P.eval 1 + 2 * P.natDegree + 7) * (n + 1) ^ (P.eval 1 + 2 * P.natDegree + 7)) := by
  have hn : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have hB := dx_B_le n
  have h1 : dx_B n + 2 * (2 ^ n + 3 * n + 2 + 1) ≤ 2 ^ (n + 5) := by grind
  have h2 : P.eval (2 ^ n + 3 * n + 2) ≤ 2 ^ (P.eval 1 + (n + 2) * P.natDegree) := by
    have e1 := ud_poly_le P (2 ^ n + 3 * n + 2)
    have e2 : 2 ^ n + 3 * n + 2 + 1 ≤ 2 ^ (n + 2) := by grind
    have e3 : (2 ^ n + 3 * n + 2 + 1) ^ P.natDegree ≤ 2 ^ ((n + 2) * P.natDegree) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left e2 _
    have e4 : P.eval 1 ≤ 2 ^ P.eval 1 := Nat.lt_two_pow_self.le
    calc P.eval (2 ^ n + 3 * n + 2)
        ≤ P.eval 1 * (2 ^ n + 3 * n + 2 + 1) ^ P.natDegree := e1
      _ ≤ 2 ^ P.eval 1 * 2 ^ ((n + 2) * P.natDegree) := Nat.mul_le_mul e4 e3
      _ = 2 ^ (P.eval 1 + (n + 2) * P.natDegree) := (pow_add _ _ _).symm
  have h3 : n + 5 + (P.eval 1 + (n + 2) * P.natDegree) + 1 ≤
      (P.eval 1 + 2 * P.natDegree + 7) * (n + 1) ^ (P.eval 1 + 2 * P.natDegree + 7) :=
    (dx_exp_le _ _ n).trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) _))
  calc dx_B n + 2 * (2 ^ n + 3 * n + 2 + 1) + P.eval (2 ^ n + 3 * n + 2)
      ≤ 2 ^ (n + 5) + 2 ^ (P.eval 1 + (n + 2) * P.natDegree) := Nat.add_le_add h1 h2
    _ ≤ 2 ^ (n + 5 + (P.eval 1 + (n + 2) * P.natDegree) + 1) := dx_two_pow_add _ _
    _ ≤ 2 ^ ((P.eval 1 + 2 * P.natDegree + 7) *
          (n + 1) ^ (P.eval 1 + 2 * P.natDegree + 7)) :=
        Nat.pow_le_pow_right (by norm_num) h3

theorem dx_selfAccepts_iff (p : List Bool) :
    B0001.Statements.Diagonal.SelfAccepts p ↔
      BoundedHalting.bhVerify (BoundedHalting.bhInst p p (2 ^ p.length), []) = true := by
  have e : Statements.LevinReduction.pairCode p [] = p.map Statements.Stack.bitCode := by
    simp [B0001.Statements.LevinReduction.pairCode]
  rw [BoundedHalting.bh_progVerify_inst, e]
  exact ⟨fun h => ⟨Nat.zero_le _, h⟩, fun h => h.2⟩

theorem dx_dec_iff (p : List Bool) :
    (!B0001.BoundedHalting.bhVerify (B0001.BoundedHalting.bhInst p p (2 ^ p.length), [])) = true ↔
      B0001.Statements.Diagonal.diagLang p := by
  show _ ↔ ¬ B0001.Statements.Diagonal.SelfAccepts p
  rw [dx_selfAccepts_iff]
  cases B0001.BoundedHalting.bhVerify (B0001.BoundedHalting.bhInst p p (2 ^ p.length), []) <;> simp

def dx_notProg : Unit → TM2.Stmt (fun _ : Unit => Bool) Unit (Option Bool) := fun _ =>
  .pop () (fun _ o => o) (.push () (fun s => !(s.getD false)) (.load (fun _ => none) .halt))

abbrev dx_notTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ := fun _ => Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  m := dx_notProg

def dx_notComp :
    TM2ComputableInPolyTime encodingBoolBool.encode encodingBoolBool.encode not where
  tm := dx_notTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 1
  outputsFun := fun b => by
    have e1 : List.map (Equiv.refl Bool).invFun (encodingBoolBool.encode b) = [b] := by rfl
    have e2 : List.map (Equiv.refl Bool).invFun (encodingBoolBool.encode (not b)) = [!b] := by rfl
    rw [e1, e2]
    refine ⟨⟨1, ?_⟩, ?_⟩
    all_goals aesop

theorem dx_decPoly : Nonempty (TM2ComputableInPolyTime (encodingList Bool).encode
    encodingBoolBool.encode (fun z => !B0001.BoundedHalting.bhVerify (z, []))) := by
  have h : (not ∘ BoundedHalting.bh_decF) =
      fun z => !B0001.BoundedHalting.bhVerify (z, []) := by
    funext z
    exact congrArg not (BoundedHalting.bh_ans_eq z [])
  rw [← h]
  exact ⟨TMComp.compPoly (BoundedHalting.bh_decPoly universalSimulator) dx_notComp false⟩

def dx_decTM (M₂ : TM2ComputableInPolyTime (encodingList Bool).encode encodingBoolBool.encode
      (fun z => !B0001.BoundedHalting.bhVerify (z, []))) :
    TM2ComputableInTime (encodingList Bool).encode encodingBoolBool.encode
      (fun p : List Bool =>
        !B0001.BoundedHalting.bhVerify (B0001.BoundedHalting.bhInst p p (2 ^ p.length), [])) :=
  dx_comp dx_instTM M₂ false (fun n => 2 ^ n + 3 * n + 2) (fun p => (dx_inst_length p).le)

theorem diagLangInEXP : B0001.Statements.Diagonal.DiagLangInEXP := by
  obtain ⟨M₂⟩ := dx_decPoly
  unfold Statements.Diagonal.DiagLangInEXP Statements.Diagonal.InEXP Statements.Diagonal.InTime
  exact ⟨M₂.time.eval 1 + 2 * M₂.time.natDegree + 7, _, dx_decTM M₂,
    fun n => dx_total_le M₂.time n, dx_dec_iff⟩

end B0001.Diagonal

end
