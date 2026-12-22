import Mathlib
import B0001.Statements.LevinReduction
import B0001.Reductions.ConcatSpec
import B0001.Machine.StackEq
import B0001.Machine.Kt
import B0001.Machine.Theorems
import B0001.Search.ToDecision
import B0001.CookLevin.SatNP

namespace B0001.Reductions

open B0001.Statements.PNP B0001.Statements.LevinReduction

theorem lr_halts_mono {c : Word} {e : List ℕ} {f g : ℕ} {o : List ℕ}
    (h : B0001.Statements.Stack.HaltsWithin (B0001.Statements.Stack.ofWord c) e f o) (hfg : f ≤ g) :
    B0001.Statements.Stack.HaltsWithin (B0001.Statements.Stack.ofWord c) e g o :=
  (B0001.Univ.haltsWithin_iff c e g o).2 (((B0001.Univ.haltsWithin_iff c e f o).1 h).mono hfg)

theorem lr_runs1_mono {c : Word} {q q' : Polynomial ℕ} {f : Word → Word} (h : Runs1 c q f)
    (hq : ∀ n, q.eval n ≤ q'.eval n) : Runs1 c q' f :=
  fun x => lr_halts_mono (h x) (hq _)

theorem lr_runs2_mono {c : Word} {q q' : Polynomial ℕ} {g : Word × Word → Word}
    (h : Runs2 c q g) (hq : ∀ n, q.eval n ≤ q'.eval n) : Runs2 c q' g :=
  fun x y => lr_halts_mono (h x y) (hq _)

theorem lr_le_add_left (q q' : Polynomial ℕ) (n : ℕ) : q.eval n ≤ (q + q').eval n := by simp

theorem lr_le_add_right (q q' : Polynomial ℕ) (n : ℕ) : q'.eval n ≤ (q + q').eval n := by simp

theorem lr_decode : ∀ x : Word,
    B0001.Statements.Stack.decodeBits (x.map B0001.Statements.Stack.bitCode) = x
  | [] => rfl
  | b :: x => by
      have ih := lr_decode x
      unfold B0001.Statements.Stack.decodeBits at ih ⊢
      rw [List.map_cons, List.map_cons, ih]
      cases b <;> rfl

theorem lr_step_len (P : B0001.Statements.Stack.Prog) (c : B0001.Statements.Stack.Cfg) (k : ℕ) :
    ((B0001.Statements.Stack.step P c).stk k).length ≤ (c.stk k).length + 1 := by
  obtain ⟨pc, stk⟩ := c
  cases pc with
  | none => exact Nat.le_succ _
  | some n =>
      cases hI : P.getD n .halt with
      | halt =>
          simp only [B0001.Statements.Stack.step, hI]
          exact Nat.le_succ _
      | jump m =>
          simp only [B0001.Statements.Stack.step, hI]
          exact Nat.le_succ _
      | push k' s m =>
          simp only [B0001.Statements.Stack.step, hI, Function.update_apply]
          grind
      | pop k' e tbl =>
          cases hs : stk k' with
          | nil =>
              simp only [B0001.Statements.Stack.step, hI, hs]
              exact Nat.le_succ _
          | cons s r =>
              simp only [B0001.Statements.Stack.step, hI, hs, Function.update_apply]
              grind

theorem lr_run_len (P : B0001.Statements.Stack.Prog) (e : List ℕ) (k : ℕ) (hk : k ≠ 0) :
    ∀ t, ((B0001.Statements.Stack.runFor P e t).stk k).length ≤ t
  | 0 => by
      show ((B0001.Statements.Stack.init e).stk k).length ≤ 0
      simp [B0001.Statements.Stack.init, hk]
  | t + 1 => by
      rw [B0001.Univ.ub_runFor_succ]
      exact (lr_step_len P _ k).trans (Nat.succ_le_succ (lr_run_len P e k hk t))

theorem lr_out_len {c : Word} {e : List ℕ} {t : ℕ} {o : List ℕ}
    (h : Statements.Stack.HaltsWithin (Statements.Stack.ofWord c) e t o) : o.length ≤ t := by
  obtain ⟨-, h2⟩ := h
  rw [← h2]
  exact lr_run_len _ e 1 one_ne_zero t

theorem lr_runs1_len {c : Word} {q : Polynomial ℕ} {f : Word → Word} (h : Runs1 c q f)
    (x : Word) : (f x).length ≤ q.eval x.length := by
  have := lr_out_len (h x)
  rwa [List.length_map] at this

theorem lr_kt_of_runs {c : Word} {q : Polynomial ℕ} {F : Word → Word} (h : Runs1 c q F)
    (x : Word) : B0001.Statements.Levin.KtLe x (F x)
      ((c.length + (q.eval 1 + q.natDegree)) * (Nat.log 2 x.length + 1)) := by
  refine ⟨c, (q.eval 1 + q.natDegree) * (Nat.log 2 x.length + 1),
    (F x).map B0001.Statements.Stack.bitCode, B0001.Univ.uz_len_le _ _ _, ?_, lr_decode (F x)⟩
  exact lr_halts_mono (h x)
    ((B0001.Univ.ud_poly_le q x.length).trans (B0001.Univ.uz_poly_le_two_pow _ _ _))

theorem lr_yes_of_sat {x : Word} (hx : SATLang x) : Yes satProblem x := by
  obtain ⟨w, hwl, hw⟩ := (B0001.SatNP.sat_iff_chk x).1 hx
  refine ⟨w, ?_, ?_⟩
  · show w.length ≤ Polynomial.eval x.length Polynomial.X
    simp_all
  · show B0001.Statements.Levin.satVerify (x, w) = true
    rw [← B0001.Univ.ud_satVerify_eq]
    exact hw

theorem lr_eq_of_solvable (h : PolySolvable satProblem) : PEqNP := by
  obtain ⟨c, q, F, hF, hw⟩ := h
  refine Iff.mp B0001.compressionIff ⟨c.length + (q.eval 1 + q.natDegree), fun x hx => ?_⟩
  exact ⟨F x, (hw x (lr_yes_of_sat hx)).2, lr_kt_of_runs hF x⟩

theorem lr_solvable_of_eq (hEq : PEqNP) : PolySolvable satProblem := by
  obtain ⟨F, ⟨MF⟩, hF, -⟩ :=
    B0001.searchToDecision hEq B0001.Statements.Levin.satVerify Polynomial.X
      B0001.Univ.satVerify_poly
  obtain ⟨P, cF, -, hP⟩ := B0001.Univ.compileSpec MF.tm Bool Bool B0001.Univ.bitCode
    B0001.Univ.bitCode B0001.Univ.bitCode_injective B0001.Univ.bitCode_injective
    MF.inputAlphabet MF.outputAlphabet
  refine ⟨B0001.Univ.toWord P, Polynomial.C cF * (MF.time + Polynomial.X + 1), F,
    fun x => ?_, fun x hx => hF x hx⟩
  have h1 := hP x (F x) (MF.time.eval x.length) ⟨MF.outputsFun x⟩
  have h2 : B0001.Univ.HaltsWithin (B0001.Univ.ofWord (B0001.Univ.toWord P))
      (x.map B0001.Univ.bitCode)
      ((Polynomial.C cF * (MF.time + Polynomial.X + 1)).eval x.length)
      ((F x).map B0001.Univ.bitCode) := by
    rw [B0001.Univ.ofWord_toWord]
    simp_all
  exact (B0001.Univ.haltsWithin_iff _ _ _ _).2 h2

theorem satSolvableIff : B0001.Statements.LevinReduction.SatSolvableIff :=
  ⟨lr_eq_of_solvable, lr_solvable_of_eq⟩

theorem levinRedId_of (hB : B0001.Concat.BasicSpec) :
    B0001.Statements.LevinReduction.LevinRedId := by
  obtain ⟨⟨c₁, q₁, h₁⟩, ⟨c₂, q₂, h₂⟩⟩ := hB
  exact ⟨c₁.length + c₂.length, fun A => ⟨c₁, c₂, q₁ + q₂, id, fun p => p.2, le_refl _,
    lr_runs1_mono h₁ (lr_le_add_left q₁ q₂), lr_runs2_mono h₂ (lr_le_add_right q₁ q₂),
    fun _ hx => hx, fun _ _ hw => hw⟩⟩

theorem levinRedComp_of (hL : Concat.LevinRedCompSpec) :
    Statements.LevinReduction.LevinRedComp := by
  obtain ⟨C, hC⟩ := hL
  refine ⟨C, fun A B D k₁ k₂ h₁ h₂ => ?_⟩
  obtain ⟨cf₁, cg₁, q₁, f₁, g₁, hk₁, hf₁, hg₁, hy₁, hw₁⟩ := h₁
  obtain ⟨cf₂, cg₂, q₂, f₂, g₂, hk₂, hf₂, hg₂, hy₂, hw₂⟩ := h₂
  obtain ⟨cf, cg, q', hf, hg, hlen⟩ := hC cf₁ cg₁ cf₂ cg₂ (q₁ + q₂) f₁ f₂ g₁ g₂
    (lr_runs1_mono hf₁ (lr_le_add_left q₁ q₂)) (lr_runs2_mono hg₁ (lr_le_add_left q₁ q₂))
    (lr_runs1_mono hf₂ (lr_le_add_right q₁ q₂)) (lr_runs2_mono hg₂ (lr_le_add_right q₁ q₂))
  refine ⟨cf, cg, q', f₂ ∘ f₁, fun p => g₁ (p.1, g₂ (f₁ p.1, p.2)), ?_, hf, hg,
    fun x hx => hy₂ _ (hy₁ x hx), fun x w hw => hw₁ x _ (hw₂ (f₁ x) w hw)⟩
  refine hlen.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ 2))
  omega

theorem levinRedTransport_of (hT : B0001.Concat.TransportSpec) :
    B0001.Statements.LevinReduction.LevinRedTransport := by
  rintro A B ⟨k, cf, cg, q, f, g, -, hf, hg, hy, hw⟩ ⟨cs, qs, s, hs, hsw⟩
  obtain ⟨c, q', hc⟩ := hT cf cs cg (q + qs) f s g (lr_runs1_mono hf (lr_le_add_left q qs))
    (lr_runs1_mono hs (lr_le_add_right q qs)) (lr_runs2_mono hg (lr_le_add_left q qs))
  exact ⟨c, q', fun x => g (x, s (f x)), hc, fun x hx => hw x _ (hsw _ (hy x hx))⟩

end B0001.Reductions
