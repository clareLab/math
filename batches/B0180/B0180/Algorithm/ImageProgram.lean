module

public import B0180.Algorithm.PointImage
import Mathlib.Tactic.Linarith

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open B0180.Statements

variable {d n Q base K j U V : ℕ} [NeZero d] {s : Fin d → Equiv.Perm (Fin n)}
variable {setup image : Command}

def imageProgram (setup image : Command) :=
  Command.seq setup (answerLoop (pointImage image))

def ImageProgramSpec (setup image : Command) (s : Fin d → Equiv.Perm (Fin n))
    (K j Q base U V : ℕ) : Prop :=
  ∀ x ∈ cent s K j, ∃ F : State → Prop, ImageFrame s K j x F ∧
    Triple Q base setup (BlockInput s K j x) F (U * (n + 1) ^ 2) ∧
    ImageSpec image s K j x Q base (V * (n + 1)) F

theorem BlockInput.answers {σ : State} {x : Fin n} (h : BlockInput s K j x σ) :
    Answers s K j x.1 σ := h.1.1.tables.original.1.2.2

def imageBudget (d U V : ℕ) := U + 100 + d * (pointCost d 1 V + 220)

omit [NeZero d] in
theorem imageBudget_le {r : ℕ} (hr : r ≤ n) :
    U * (n + 1) ^ 2 + (100 + d * n * (pointCost d r (V * (n + 1)) + 220)) ≤
      imageBudget d U V * (n + 1) ^ 2 := by
  have h : pointCost d r (V * (n + 1)) + 220 ≤ (pointCost d 1 V + 220) * (n + 1) := by
    unfold pointCost
    nlinarith [Nat.mul_le_mul_left (d * c0B d * 500) hr]
  have h' := Nat.mul_le_mul (Nat.mul_le_mul_left d (Nat.le_succ n)) h
  rw [Nat.succ_eq_add_one] at h'
  unfold imageBudget
  nlinarith

theorem blockSpec_of_images (hb : Sizes d n Q base) (hl : LatticeBounds d (scl K j) Q)
    (hj : j ≤ K) (hr : scl K j ≤ n) (hs : setup.writesArray 29 = false)
    (ha : image.writesArray 29 = false) (hv : image.writesVar 128 = false)
    (hp : ImageProgramSpec setup image s K j Q base U V) :
    BlockSpec (imageProgram setup image) s K j Q base (imageBudget d U V) := by
  intro x hx
  obtain ⟨F, hf, init, body⟩ := hp x hx
  have pre : Triple Q base setup (BlockInput s K j x) (fun σ => F σ ∧ Answers s K j x.1 σ)
      (U * (n + 1) ^ 2) := by
    intro σ h
    obtain ⟨h0, hc⟩ := init σ h
    exact ⟨⟨h0, fun a p hcov => (congrFun (Command.exec_array_eq setup 29 hs σ) _).trans
      (h.answers a p hcov)⟩, hc⟩
  have h1 : (pointImage image).writesVar 128 = false := by
    have e : readRepresentative.writesVar 128 = false := by decide
    have e' : orbitMapCommand.writesVar 128 = false := by decide
    simp only [pointImage, Command.writesVar, e, e', hv, Bool.or_self]
  have h2 : (pointImage image).writesArray 29 = false := by
    have e : readRepresentative.writesArray 29 = false := by decide
    have e' : orbitMapCommand.writesArray 29 = false := by decide
    simp only [pointImage, Command.writesArray, e, e', ha, Bool.or_self]
  have run := triple_answerLoop hf.toAnswerFrame hj hx
    (answerSpec_of_image hf hb hl hj hx body) h1 h2 hb
  exact (pre.seq run).mono (fun _ h => h) (fun _ h => h) (imageBudget_le hr)

def completeCommand (setup image : Command) :=
  correctionCommand (blockCommand (imageProgram setup image))

theorem polyTime_of_images (setup image : Command) (A c : ℕ) (hA : 3 ≤ A) (hc : 10 ≤ c)
    (hw : (completeCommand setup image).wf A 0 = true)
    (hs : setup.writesArray 29 = false) (ha : image.writesArray 29 = false)
    (hv : image.writesVar 128 = false)
    (h : ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∃ U V : ℕ, ∀ (n : ℕ) (s : Fin d → Equiv.Perm (Fin n)),
      ¬PairwiseCommuting s → ∀ j ≤ scaleIndex s,
        ImageProgramSpec setup image s (scaleIndex s) j ((n + 2) ^ 2 ^ (d * c))
          (2 + 2 * d * n) U V) :
    CorrectionProgram (fun d => 2 ^ (d * c + 1) + 3 * d + 2 * A + 10) := by
  refine polyTime_of_block (imageProgram setup image) A c hA hc hw fun d _ hd => ?_
  obtain ⟨U, V, hu⟩ := h d hd
  refine ⟨imageBudget d U V, fun n s hnc j hj => ?_⟩
  have g := globalBounds n hd hc
  have hr := scale_le_card hnc j
  have hl := latticeBounds_of_le hd (show 8 ≤ c by omega) hr
  exact blockSpec_of_images g.sizes hl hj hr hs ha hv (hu n s hnc j hj)

end B0180.Ram
