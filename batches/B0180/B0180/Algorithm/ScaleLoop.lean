module

public import B0180.Algorithm.CenterLoop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open B0041.Statements Finset

variable {d n Q base j K U : ℕ} [NeZero d] {s : Fin d → Equiv.Perm (Fin n)}
variable {body : Command}

def scaleRadius := mulPower 40 14 1 2 (.var 15 - .var 41)

def processScale (body : Command) :=
  Command.seq (.seq scaleRadius greedyCommand) (centerLoop body)

def processScales (body : Command) :=
  Command.loop 41 (.var 15 + 1) (processScale body)

def scaleFactor (d : ℕ) := 6000 + (aB d + 1) * (600 + d * 4000)

def greedyCost (d n r : ℕ) :=
  1000 + n * 3000 + n * n * 500 + (aB d + n) * r * (300 + n * (300 + d * 4000))

theorem triple_scaleRadius (hj : j ≤ K) (hk : K ≤ n) (hn : n ≤ Q) (hr : scl K j ≤ n) :
    Triple Q base scaleRadius
      (fun σ => ∃ τ, ScaleStart s K j τ ∧ σ = τ.write 1 41 j)
      (fun σ => ScaleStart s K j σ ∧ σ.arrays 1 40 = scl K j) (100 + n * 110) := by
  let G := fun σ => ScaleStart s K j σ ∧ σ.arrays 1 41 = j
  have gv : ∀ k, k = 40 ∨ k = 14 → VarStable G k := by
    intro k h σ v hg
    exact ⟨⟨fixed_var (by omega) σ v hg.1.1, hg.1.2.write _ _⟩,
      (write_var_ne (by omega) _).trans hg.2⟩
  have pow := triple_mulPower (Q := Q) (base := base) (u := 1) (v := 2)
    (e := .var 15 - .var 41) (show 40 ≠ 14 by decide)
    (gv 40 (by decide)) (gv 14 (by decide)) (fun _ _ => Term.val_ofNat 1)
    (fun _ _ => Term.val_ofNat 2) (fun σ h =>
      Term.val_sub_nat (Term.val_var_nat h.1.1.index) (Term.val_var_nat h.2) hj (hk.trans hn))
    (by decide) (by rw [one_mul]; exact hr.trans hn)
  rw [one_mul] at pow
  refine pow.mono (fun σ h => ?_) (fun _ h => ⟨h.1.1, h.2⟩) ?_
  · obtain ⟨τ, ⟨hf, hp⟩, rfl⟩ := h
    exact ⟨⟨fixed_var (by decide) τ _ hf, hp.write _ _⟩, write_var_self _ _ _⟩
  · simp only [Term.toExpression_sub, Term.toExpression_var, Term.toExpression_ofNat,
      Expression.length, length_wrapExpression]
    omega

theorem triple_greedyScale (hb : Sizes d n Q base) (hj : j ≤ K) (h4 : 4 ≤ Q)
    (hQ : aB d * scl K j ≤ Q) :
    Triple Q base greedyCommand
      (fun σ => ScaleStart s K j σ ∧ σ.arrays 1 40 = scl K j)
      (fun σ => ScaleData s K j σ ∧ PartialCover s K j 0 σ)
      (greedyCost d n (scl K j)) := by
  rintro σ ⟨⟨hf, hc⟩, hr⟩
  have hg : GreedyFrame s (· ∈ covS s K j) (scl K j) σ :=
    ⟨⟨hf.input, hf.defect, fun p => (hc.1.1 p).congr (covered_start (by omega))⟩, hf.bound, hr⟩
  obtain ⟨hs, hcost⟩ := triple_greedyCommand (s := s) hb h4 hQ σ hg
  have hgr := hs.1.1.1
  let τ := greedyCommand.exec Q base σ
  have fixed : FixedData s K τ :=
    ⟨hgr.1.1, hgr.1.2.1, var_exec (p := greedyCommand) (by decide) hf.pow,
      var_exec (p := greedyCommand) (by decide) hf.index,
      var_exec (p := greedyCommand) (by decide) hf.tau,
      var_exec (p := greedyCommand) (by decide) hf.c0,
      var_exec (p := greedyCommand) (by decide) hf.c1,
      var_exec (p := greedyCommand) (by decide) hf.rho, hgr.2.1⟩
  refine ⟨⟨⟨⟨fixed, hgr.2.2⟩, fun x => ?_⟩, hc.exec (cmd := greedyCommand)
    (by decide) (by decide) (by decide)⟩, hcost⟩
  have hflags := cent_flags hs x
  rw [candSet_eq_candOf] at hflags
  exact hflags

omit [NeZero d] in
theorem greedyCost_le (d n r : ℕ) :
    100 + n * 110 + greedyCost d n r + (50 + n * 80) ≤
      scaleFactor d * (1 + r) * (n + 1) ^ 2 := by
  have h1 : aB d + n ≤ (aB d + 1) * (n + 1) := by nlinarith
  have h2 : 300 + n * (300 + d * 4000) ≤ (600 + d * 4000) * (n + 1) := by nlinarith
  have h3 := Nat.mul_le_mul (Nat.mul_le_mul_right r h1) h2
  have h4 : 100 + n * 110 + (1000 + n * 3000 + n * n * 500) + (50 + n * 80) ≤
      6000 * (n + 1) ^ 2 := by nlinarith
  have h5 : 6000 * (n + 1) ^ 2 + (aB d + 1) * (n + 1) * r * ((600 + d * 4000) * (n + 1)) ≤
      scaleFactor d * (1 + r) * (n + 1) ^ 2 := by
    rw [show 6000 * (n + 1) ^ 2 + (aB d + 1) * (n + 1) * r * ((600 + d * 4000) * (n + 1)) =
      (6000 + (aB d + 1) * (600 + d * 4000) * r) * (n + 1) ^ 2 by ring]
    exact Nat.mul_le_mul_right _ (by unfold scaleFactor; nlinarith)
  unfold greedyCost
  omega

theorem triple_processScale (hb : Sizes d n Q base) (hj : j ≤ K) (hk : K ≤ n)
    (hr : scl K j ≤ n) (h4 : 4 ≤ Q) (hQ : aB d * scl K j ≤ Q)
    (hbody : CenterStepSpec body s K j Q base U) :
    Triple Q base (processScale body)
      (fun σ => ∃ τ, ScaleStart s K j τ ∧ σ = τ.write 1 41 j)
      (ScaleStart s K (j + 1)) (scaleBudget s K (scaleFactor d) U j) := by
  have rad := triple_scaleRadius (s := s) (base := base) hj hk
    (show n ≤ Q by have := hb.q; omega) hr
  have run := (rad.seq (triple_greedyScale hb hj h4 hQ)).seq (triple_centerLoop hb hbody)
  refine run.mono (fun _ h => h) (fun _ h => h) ?_
  unfold scaleBudget
  rw [Nat.add_mul _ _ ((n + 1) ^ 2), Nat.mul_comm U (cent s K j).card,
    Nat.mul_assoc (cent s K j).card]
  have := greedyCost_le d n (scl K j)
  omega

theorem triple_processScales (hb : Sizes d n Q base) (hnc : ¬PairwiseCommuting s)
    (h4 : 4 ≤ Q) (hQ : aB d * n ≤ Q)
    (hbody : ∀ j ≤ scaleIndex s, CenterStepSpec body s (scaleIndex s) j Q base U) :
    Triple Q base (processScales body) (ScaleStart s (scaleIndex s) 0)
      (ScaleStart s (scaleIndex s) (scaleIndex s + 1))
      (100 + (n + 1) * 47 + (3 * scaleFactor d + U) * (n + 1) ^ 3) := by
  have hk := scaleIndex_le_card s
  have hq := hb.q
  have loop := Triple.loop_budget (I := ScaleStart s (scaleIndex s))
    (P := ScaleStart s (scaleIndex s) 0) (k := 41) (e := .var 15 + 1)
    (N := scaleIndex s + 1) (b := processScale body)
    (T := scaleBudget s (scaleIndex s) (scaleFactor d) U) (Q := Q) (base := base)
    (fun σ h => by rw [Term.val_add_nat (Term.val_var_nat h.1.index)
      (Term.val_ofNat 1) (by omega), Int.toNat_natCast])
    (fun _ h => h) (fun j hj => triple_processScale hb (by omega) hk (scale_le_card hnc j)
      h4 ((Nat.mul_le_mul_left _ (scale_le_card hnc j)).trans hQ) (hbody j (by omega)))
  refine loop.mono (fun _ h => h) (fun _ h => h)
    (Nat.add_le_add ?_ (sum_scaleBudget_le hnc _ _))
  simp only [Term.toExpression_add, Term.toExpression_var, Term.toExpression_ofNat,
    Expression.length, length_wrapExpression]
  omega

end B0180.Ram
