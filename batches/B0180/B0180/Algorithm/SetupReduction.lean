module

public import B0180.Algorithm.ImageLoop
public import B0180.Algorithm.CommandDepth

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open B0180.Statements Finset

variable {d n Q base K j : ℕ} [NeZero d] {s : Fin d → Equiv.Perm (Fin n)} {x : Fin n}

structure SetupFrame (s : Fin d → Equiv.Perm (Fin n)) (K j : ℕ) (x : Fin n) (F : State → Prop)
    (Q base : ℕ) : Prop extends ImageFrame s K j x F where
  dimension : ∀ σ, F σ → inputDim.val Q base σ = d
  count : ∀ σ, F σ → inputSize.val Q base σ = n
  scratchVars : ∀ k, IsScratchVar k ∨ k = 131 ∨ k = 139 → VarStable F k
  scratchArrays : ∀ b, IsScratchArray b → ArrayStable F b

def SetupOutput (s : Fin d → Equiv.Perm (Fin n)) (K j : ℕ) (x : Fin n) (F : State → Prop)
    (B N W : ℕ) (σ : State) : Prop :=
  F σ ∧ ∃ (st ln : ℕ → ℕ) (recs : ℕ → ℕ → Fin d × ℤ × ℤ),
    ImageTables (latC s x (scl K j)) (levC s x (scl K j)) B st ln recs σ ∧
      RecordSpec (latC s x (scl K j)) (levC s x (scl K j)) N W (blockCuts s K j x) st ln recs

theorem setupOutput_var {F : State → Prop} {B N W k : ℕ} (hF : VarStable F k) (hk : k ≠ 140) :
    VarStable (SetupOutput s K j x F B N W) k := by
  rintro σ v ⟨h, st, ln, recs, hT, hS⟩
  exact ⟨hF σ v h, st, ln, recs, imageTables_var hk σ v hT, hS⟩

theorem setupOutput_array {F : State → Prop} {B N W b : ℕ} (hF : ArrayStable F b)
    (hb : b ≠ 23 ∧ b ≠ 40 ∧ b ≠ 41 ∧ b ≠ 48) : ArrayStable (SetupOutput s K j x F B N W) b := by
  rintro σ i v ⟨h, st, ln, recs, hT, hS⟩
  exact ⟨hF σ i v h, st, ln, recs, imageTables_array hb σ i v hT, hS⟩

theorem imageFrame_output {F : State → Prop} {B N W : ℕ} (hf : SetupFrame s K j x F Q base) :
    ImageFrame s K j x (SetupOutput s K j x F B N W) :=
  ⟨⟨fun σ h => hf.data σ h.1, fun σ h => hf.center σ h.1, fun σ h => hf.region σ h.1,
    fun σ h => hf.coverage σ h.1, setupOutput_var hf.index (by decide),
    setupOutput_array hf.answers (by decide)⟩, fun σ h => hf.radius σ h.1,
    fun k hk => setupOutput_var (hf.vars k hk) (by omega),
    setupOutput_array hf.slot (by decide)⟩

theorem blockVector_eq_tileMap (a : Fin d) (z : Fin d → ℤ) :
    blockVector s K j x a z = tileMap (latC s x (scl K j)) (levC s x (scl K j))
      (fun _ => -((c0B d * scl K j : ℕ) : ℤ)) (fun _ => ((c0B d * scl K j : ℕ) : ℤ))
      (blockCuts s K j x) a z := rfl

theorem imageSpec_of_output {F : State → Prop} {B N W T : ℕ} (hf : SetupFrame s K j x F Q base)
    (hN : N ≤ Q) (hRW : c0B d * scl K j ≤ W)
    (hm : ∀ (a : Fin d) (z : Fin d → ℤ), z ∈ QS s x (scl K j) →
      ImageFormula (latC s x (scl K j)) (levC s x (scl K j)) B W (blockCuts s K j x) a z Q)
    (hT : imageCost d (levC s x (scl K j)) N ≤ T) :
    ImageSpec imageCommand s K j x Q base T (SetupOutput s K j x F B N W) := by
  intro a p z hz _ _ σ h
  obtain ⟨⟨⟨hF, st, ln, recs, hT', hS⟩, h128⟩, h9⟩ := h
  let H := fun σ => F σ ∧ ImageTables (latC s x (scl K j)) (levC s x (scl K j)) B st ln recs σ
  have hs : ImageStart H (latC s x (scl K j)) (levC s x (scl K j)) B n (c0B d * scl K j) st ln
      recs Q base :=
    ⟨fun σ h => h.2, fun σ h => hf.dimension σ h.1, fun σ h => hf.count σ h.1,
      fun σ h => hf.radius σ h.1,
      fun k hk => (hf.scratchVars k hk).and (imageTables_var (by
        rcases hk with hk | hk | hk
        · unfold IsScratchVar IsLoadVar at hk
          omega
        · omega
        · omega)),
      fun b hb => (hf.scratchArrays b hb).and (imageTables_array (by
        unfold IsScratchArray at hb
        omega))⟩
  obtain ⟨hpost, hcost⟩ := triple_image hs (hm a z hz) hS hN p.2 hRW σ ⟨⟨⟨hF, hT'⟩, h128⟩, h9⟩
  refine ⟨⟨⟨hpost.1.1, st, ln, recs, hpost.1.2, hS⟩, ?_⟩, hcost.trans hT⟩
  rw [blockVector_eq_tileMap]
  exact hpost.2

theorem imageCommand_wf : imageCommand.wf 256 3 = true := by decide

theorem imageCommand_var : imageCommand.writesVar 128 = false := by decide

theorem imageCommand_array : imageCommand.writesArray 29 = false := by decide

def imageBound (d Nc : ℕ) := 300 + 200 * d + (d + 1) * (3060 + 3000 * d + 2200 * Nc)

omit [NeZero d] in
theorem imageCost_le {l Nc : ℕ} (hl : l ≤ d) :
    imageCost d l (Nc * (n + 1)) ≤ imageBound d Nc * (n + 1) := by
  unfold imageCost imageBound levelCost
  have h1 : (l + 1) * (3000 + 3000 * d + 2200 * (Nc * (n + 1)) + 60) ≤
      (d + 1) * ((3060 + 3000 * d + 2200 * Nc) * (n + 1)) := by
    apply Nat.mul_le_mul (by omega)
    nlinarith
  nlinarith

def SetupSpec (setup : Command) (c : ℕ) : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∃ U Nc : ℕ, ∀ (n : ℕ) (s : Fin d → Equiv.Perm (Fin n)),
    ¬PairwiseCommuting s → ∀ j ≤ scaleIndex s, ∀ x ∈ cent s (scaleIndex s) j,
      ∃ (F : State → Prop) (W : ℕ),
      SetupFrame s (scaleIndex s) j x F ((n + 2) ^ 2 ^ (d * c)) (2 + 2 * d * n) ∧
      c0B d * scl (scaleIndex s) j ≤ W ∧ Nc * (n + 1) ≤ (n + 2) ^ 2 ^ (d * c) ∧
      (∀ (a : Fin d) (z : Fin d → ℤ), z ∈ QS s x (scl (scaleIndex s) j) →
        ImageFormula (latC s x (scl (scaleIndex s) j)) (levC s x (scl (scaleIndex s) j))
          (radiusMultiplier d * scl (scaleIndex s) j) W (blockCuts s (scaleIndex s) j x) a z
          ((n + 2) ^ 2 ^ (d * c))) ∧
      Triple ((n + 2) ^ 2 ^ (d * c)) (2 + 2 * d * n) setup
        (BlockInput s (scaleIndex s) j x)
        (SetupOutput s (scaleIndex s) j x F (radiusMultiplier d * scl (scaleIndex s) j)
          (Nc * (n + 1)) W) (U * (n + 1) ^ 2)

theorem polyTime_of_setup (setup : Command) (c : ℕ) (hc : 10 ≤ c)
    (hs : setup.writesArray 29 = false) (hw : setup.wf 256 2 = true)
    (h : SetupSpec setup c) :
    CorrectionProgram (fun d => 2 ^ (d * c + 1) + 3 * d + 522) := by
  refine polyTime_of_images setup imageCommand 256 c (by decide) hc
    (completeCommand_wf hw imageCommand_wf) hs imageCommand_array imageCommand_var
    fun d _ hd => ?_
  obtain ⟨U, Nc, hu⟩ := h d hd
  refine ⟨U, imageBound d Nc, fun n s hnc j hj x hx => ?_⟩
  obtain ⟨F, W, hf, hRW, hNQ, hm, ht⟩ := hu n s hnc j hj x hx
  exact ⟨_, imageFrame_output hf, ht, imageSpec_of_output hf hNQ hRW hm
    (imageCost_le (lev_le_d _ _))⟩

end B0180.Ram
