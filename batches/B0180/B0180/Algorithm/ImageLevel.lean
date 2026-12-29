module

public import B0180.Algorithm.ImageBounds

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open Finset

variable {d Q base : ℕ} [NeZero d]

def levelBody : Command :=
  .seq (.seq loadLevel (.seq cellScan stripScan))
    (.cond (.var 132) (.cond (.var 143) tileStep finalStep) finalStep)

def levelStep : Command := .cond (.var 130) levelBody .skip

def IsScratchVar (k : ℕ) : Prop :=
  k = 70 ∨ k = 101 ∨ k = 102 ∨ k = 130 ∨ IsLoadVar k ∨ (133 ≤ k ∧ k ≤ 137) ∨ k = 143

def IsScratchArray (b : ℕ) : Prop := b = 9 ∨ (42 ≤ b ∧ b ≤ 47)

structure ImageHyp (H : State → Prop) (Λ : AddSubgroup (Fin d → ℤ)) (l B : ℕ)
    (st ln : ℕ → ℕ) (recs : ℕ → ℕ → Fin d × ℤ × ℤ) (a : Fin d) (Q base : ℕ) : Prop where
  tables : ∀ σ, H σ → ImageTables Λ l B st ln recs σ
  dim : ∀ σ, H σ → inputDim.val Q base σ = d
  coordinate : ∀ σ, H σ → σ.arrays 1 139 = a.1
  vars : ∀ k, IsScratchVar k ∨ k = 131 → VarStable H k
  arrays : ∀ b, IsScratchArray b → ArrayStable H b

structure ImageFormula (Λ : AddSubgroup (Fin d → ℤ)) (l B W : ℕ) (A : Finset (Cut d)) (a : Fin d)
    (z : Fin d → ℤ) (Q : ℕ) : Prop where
  good : HasPivots (cv Λ) l
  free : ∀ b ∈ A, b.2.1 ∉ Piv Λ l
  one : 1 ≤ W
  point : ∀ t, |z t| ≤ W
  length : ∀ i < l, 1 ≤ cl Λ i ∧ cl Λ i ≤ W
  top : ∀ i < l, tau i * cl Λ i ≤ W
  image : ∀ i ≤ l, ∀ t, |redS Λ i (z + Pi.single a 1) t| ≤ W
  shift : ∀ i ≤ l, nrm (z + Pi.single a 1) ≤ reductionRadius d B i
  dim : d < Q
  levels : 8 * l + 8 ≤ Q ∧ l * d + d ≤ Q
  values : 8 * (3 * W + 2 * l + 4) * (3 * W + 2 * l + 4) ≤ Q
  table : ∀ i ≤ l, 2 * reductionRadius d B i + 1 ≤ Q ∧
    (tableOffset d B i + (2 * reductionRadius d B i + 1) ^ d) * d + d < Q ∧
    (2 * reductionRadius d B i + 1) ^ d ≤ Q

def ImageInv (H : State → Prop) (Λ : AddSubgroup (Fin d → ℤ)) (l W : ℕ) (A : Finset (Cut d))
    (a : Fin d) (z res : Fin d → ℤ) (u : ℕ) (σ : State) : Prop :=
  H σ ∧ ((σ.arrays 1 130 = 1 ∧ u ≤ l ∧ ∃ lo hi : Fin d → ℤ,
    ((Slot d 42 lo σ ∧ Slot d 43 hi σ) ∧ Slot d 9 z σ) ∧
    (∀ t, |lo t| ≤ ((2 * W + 2 * u : ℕ) : ℤ) ∧ |hi t| ≤ ((2 * W + 2 * u : ℕ) : ℤ)) ∧
    tileMap Λ (l - u) lo hi (cutsAt Λ l A u) a z = res) ∨
    (σ.arrays 1 130 = 0 ∧ Slot d 9 res σ))

def levelCost (d N : ℕ) := 3000 + 3000 * d + 2200 * N

theorem Triple.of_false {P R : State → Prop} {p : Command} {T : ℕ} (h : ∀ σ, P σ → False) :
    Triple Q base p P R T := fun σ hσ => absurd (h σ hσ) id

theorem Triple.cond_flag {P R : State → Prop} {e : Term} {a b : Command} {C : Prop} {T : ℕ}
    (hf : ∀ σ, P σ → IsFlag (e.val Q base σ) C)
    (h₁ : C → Triple Q base a P R T) (h₂ : ¬ C → Triple Q base b P R T) :
    Triple Q base (.cond e a b) P R (e.toExpression.length + 2 + T) := by
  refine (Triple.cond (T₁ := T) (T₂ := T) (fun σ h => ?_) (fun σ h => ?_)).mono (fun _ h => h)
    (fun _ h => h) (by rw [max_self])
  · exact h₁ ((hf σ h.1).ne_zero_iff.1 h.2) σ h.1
  · exact h₂ ((hf σ h.1).eq_zero_iff.1 h.2) σ h.1

theorem Loaded.mono {G G' : State → Prop} {Λ : AddSubgroup (Fin d → ℤ)} {B st ln i : ℕ}
    {σ : State} (h : Loaded G Λ B st ln i σ) (hG : G σ → G' σ) : Loaded G' Λ B st ln i σ :=
  ⟨hG h.base, h.level, h.start, h.count, h.length, h.top, h.pivot, h.offset, h.radius⟩

section Level

variable {H : State → Prop} {Λ : AddSubgroup (Fin d → ℤ)} {l B W N : ℕ} {A : Finset (Cut d)}
  {st ln : ℕ → ℕ} {recs : ℕ → ℕ → Fin d × ℤ × ℤ} {a : Fin d} {z res : Fin d → ℤ}

def LevelCore (H : State → Prop) (u : ℕ) (σ : State) : Prop := H σ ∧ σ.arrays 1 131 = u

def LevelStart (H : State → Prop) (z lo hi : Fin d → ℤ) (u : ℕ) (σ : State) : Prop :=
  ((LevelCore H u σ ∧ σ.arrays 1 130 = 1) ∧ Slot d 9 z σ) ∧ (Slot d 42 lo σ ∧ Slot d 43 hi σ)

def LevelScanned (H : State → Prop) (Λ : AddSubgroup (Fin d → ℤ)) (B : ℕ) (st ln : ℕ → ℕ)
    (recs : ℕ → ℕ → Fin d × ℤ × ℤ) (z lo hi : Fin d → ℤ) (u i : ℕ) (σ : State) : Prop :=
  CellState (Loaded (LevelStart H z lo hi u) Λ B (st i) (ln i) i) (Piv Λ i)ᶜ
      (recordCuts (recs i) (ln i)) lo hi z σ ∧
    IsFlag (σ.arrays 1 143) (StripBelow (cellLower (Piv Λ i)ᶜ (recordCuts (recs i) (ln i)) lo hi z)
      (upperCut (Piv Λ i)ᶜ (recordCuts (recs i) (ln i)) lo hi z) (recs i) (ln i))

theorem core_var (hh : ImageHyp H Λ l B st ln recs a Q base) {u k : ℕ} (hk : IsScratchVar k) :
    VarStable (LevelCore H u) k := by
  refine (hh.vars k (Or.inl hk)).and (varStable_var ?_ _)
  unfold IsScratchVar IsLoadVar at hk
  omega

theorem core_array (hh : ImageHyp H Λ l B st ln recs a Q base) {u b : ℕ} (hb : IsScratchArray b) :
    ArrayStable (LevelCore H u) b :=
  (hh.arrays b hb).and (arrayStable_var _ _ _)

theorem triple_levelScan (hh : ImageHyp H Λ l B st ln recs a Q base)
    (hm : ImageFormula Λ l B W A a z Q) (hs : RecordSpec Λ l N W A st ln recs) (hN : N ≤ Q)
    {u i : ℕ} (hiu : i + u = l) {lo hi : Fin d → ℤ}
    (hb : ∀ t, |lo t| ≤ ((2 * W + 2 * u : ℕ) : ℤ) ∧ |hi t| ≤ ((2 * W + 2 * u : ℕ) : ℤ)) :
    Triple Q base (.seq loadLevel (.seq cellScan stripScan)) (LevelStart H z lo hi u)
      (LevelScanned H Λ B st ln recs z lo hi u i) (1300 + 200 * d + 2200 * N) := by
  have hil : i ≤ l := by omega
  let G0 := LevelStart H z lo hi u
  have g0v : ∀ k, IsScratchVar k → k ≠ 130 → VarStable G0 k := fun k hk h130 =>
    ((((core_var hh hk).and (varStable_var h130 _)).and (varStable_slot _ _ _)).and
      ((varStable_slot _ _ _).and (varStable_slot _ _ _)))
  have g0a : ∀ b, IsScratchArray b → b ≠ 9 → b ≠ 42 → b ≠ 43 → ArrayStable G0 b :=
    fun b hb h9 h42 h43 => ((((core_array hh hb).and (arrayStable_var _ _ _)).and
      (arrayStable_slot h9 _)).and ((arrayStable_slot h42 _).and (arrayStable_slot h43 _)))
  have load := triple_loadLevel (Q := Q) (base := base) (G := G0) (Λ := Λ) (B := B)
    (st := st) (ln := ln) (recs := recs) (fun σ h => hh.tables σ h.1.1.1.1)
    (fun σ h => h.1.1.1.2) (show u ≤ l by omega) hm.levels.1
    (fun k hk => g0v k (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hk)))))
      (by unfold IsLoadVar at hk; omega))
  rw [show l - u = i by omega] at load
  let G1 := Loaded G0 Λ B (st i) (ln i) i
  have hl : ∀ σ, G1 σ → G0 σ := fun σ h => h.base
  let Fr := (Piv Λ i)ᶜ
  have rin : ∀ {G : State → Prop}, (∀ σ, G σ → G1 σ) → RecordInput G (st i) (ln i) (recs i) Fr Q :=
    fun hG => ⟨fun σ h => (hG σ h).start, fun σ h => (hG σ h).count,
      fun σ h => (hh.tables σ (hl σ (hG σ h)).1.1.1.1).rows i hil,
      fun v hv => by
        have hmem : recs i v ∈ (range (ln i)).image (recs i) := mem_image_of_mem _ (mem_range.2 hv)
        rw [hs.image i hil, show l - i = u by omega] at hmem
        obtain ⟨b, hb', hbe⟩ := mem_image.1 hmem
        rw [← hbe]
        have := cutsAt_free Λ hm.good hm.free u (by omega) b hb'
        rw [show l - u = i by omega] at this
        exact mem_compl.2 this,
      (hs.size i hil).trans hN⟩
  have cin : CellInput G1 lo hi z Q base :=
    ⟨fun σ h => hh.dim σ (hl σ h).1.1.1.1, fun σ h => (hl σ h).2.1, fun σ h => (hl σ h).2.2,
      fun σ h => (hl σ h).1.2,
      fun k hk => loaded_var (g0v k (by unfold IsScratchVar; omega) (by omega))
        (by unfold LoadedVar; omega),
      fun b hb => loaded_array (g0a b (by unfold IsScratchArray; omega) (by omega) (by omega)
        (by omega))⟩
  have bw : ∀ t, |hi t + 1| ≤ Q := by
    intro t
    have h1 := (hb t).2
    have h2 : (((2 * W + 2 * u : ℕ) : ℤ)) + 1 ≤ Q := by
      have := hm.values
      have : 2 * W + 2 * u + 1 ≤ Q := by nlinarith
      exact_mod_cast this
    exact (abs_add_le _ _).trans (by simp only [abs_one]; linarith)
  have scan := triple_cellScan (Fr := Fr) cin hm.dim bw (rin (fun _ h => h))
  have strip := triple_stripScan (G := CellState G1 Fr (recordCuts (recs i) (ln i)) lo hi z)
    (Q := Q) (base := base)
    (fun k hk σ v h => ⟨⟨loaded_var (g0v k (by unfold IsScratchVar; omega) (by omega))
      (by unfold LoadedVar; omega) σ v h.1.1, varStable_slot _ _ _ σ v h.1.2⟩,
      varStable_slot _ _ _ σ v h.2⟩) hm.dim (fun σ h => h.1.2) (fun σ h => h.2)
    (rin (fun σ h => h.1.1))
  refine (load.seq (scan.seq strip)).mono (fun _ h => h) (fun _ h => h) ?_
  have := hs.size i hil
  omega

end Level

end B0180.Ram
