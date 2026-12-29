module

public import B0180.Algorithm.NeighborPrep

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open Finset

variable {d n Q base K j : ℕ} [NeZero d] {s : Fin d → Equiv.Perm (Fin n)} {x : Fin n}
variable {G : State → Prop}

def neighborStep : Command :=
  .seq prepCommand (.seq (.assign 151 (.var 150)) (.seq (.assign 150 0)
    (.seq (boxStart ((3 * .var 33 + 3 * .var 34) * .var 40)) (.seq (boxLoop neighborBody)
      (.seq upperPhase (.seq (.assign 150 (.var 151)) copyLoop))))))

def StepVar (k : ℕ) : Prop :=
  PrepVar k ∨ UpperVar k ∨ k = 151 ∨ k = 171 ∨ (187 ≤ k ∧ k ≤ 190) ∨ k = 193

def StepArray (b : ℕ) : Prop := b = 9 ∨ b = 11 ∨ b = 41 ∨ (50 ≤ b ∧ b ≤ 56) ∨ b = 58

structure StepFrame (s : Fin d → Equiv.Perm (Fin n)) (K j : ℕ) (x : Fin n) (g : ℕ → Fin n)
    (m B : ℕ) (Q base : ℕ) (G : State → Prop) : Prop where
  input : ∀ σ, G σ → BaseFrame s σ
  dim : ∀ σ, G σ → inputDim.val Q base σ = d
  center : ∀ σ, G σ → σ.arrays 1 50 = x.1
  scale : ∀ σ, G σ → σ.arrays 1 40 = scl K j
  c0 : ∀ σ, G σ → σ.arrays 1 33 = c0B d
  c1 : ∀ σ, G σ → σ.arrays 1 34 = c1B d
  table : ∀ σ, G σ → CenterTable s K g m σ
  flags : ∀ σ, G σ → ∀ i ≤ lev (latC s x (scl K j)) (2 * scl K j),
    PivFlags i (Piv (latC s x (scl K j)) i) σ
  top : ∀ σ, G σ → σ.arrays 1 100 = lev (latC s x (scl K j)) (2 * scl K j)
  level : LevelInput (latC s x (scl K j)) B (lev (latC s x (scl K j)) (2 * scl K j)) Q base G
  heights : ∀ σ, G σ → RowsTable d 15 (hv (latC s x (scl K j)))
    (lev (latC s x (scl K j)) (2 * scl K j)) σ
  tables : ∀ σ, G σ → ReductionTables (latC s x (scl K j)) B
    (lev (latC s x (scl K j)) (2 * scl K j) + 1) σ
  low : ∀ σ, G σ → σ.arrays 1 140 = levC s x (scl K j)
  width : ∀ σ, G σ → σ.arrays 1 166 = kNorm d
  count : ∀ σ, G σ → σ.arrays 1 167 = qB d
  vars : ∀ k, StepVar k → VarStable G k
  arrays : ∀ b, StepArray b → ArrayStable G b

noncomputable def neighborSet (s : Fin d → Equiv.Perm (Fin n)) (x : Fin n) (r ρ : ℕ)
    (c : Fin d → ℤ) : Finset (Cut d) :=
  nbA (latC s x r) (lev (latC s x r) ρ) (c0B d * ρ) c
    (latticePoints (latC s x r) ((3 * c0B d + 3 * c1B d) * r))

def boxCount (d r : ℕ) := (2 * ((3 * c0B d + 3 * c1B d) * r) + 1) ^ d

def neighborStepCost (d r NU NC : ℕ) :=
  prepCost d r + 1000 + d * 200 + (50 + boxCount d r * (150 + d * 400 + neighborCost d r)) +
    upperCost d (kNorm d) d NU + copyCost d NC

theorem triple_neighborStep {g : ℕ → Fin n} {m u B θ Y H cM capN : ℕ} {capU : ℕ → ℕ}
    {f0 : ℕ → Cut d} {PM : Cut d → Prop} (hf : StepFrame s K j x g m B Q base G)
    (hb : Sizes d n Q base) (hq : LatticeBounds d (scl K j) Q) (hj : j ≤ K)
    (hx : x ∈ cent s K j) (hu : u < m) (hm : m ≤ n) (hy : g u ∈ earlierCenters s K j x)
    (hdR : d * (3 * c1B d * scl K j) ≤ Q)
    (hub : UpperBounds (latC s x (scl K j)) (levC s x (scl K j))
      (lev (latC s x (scl K j)) (scl K (jOf s K (g u)))) (2 * scl K j) B (kNorm d) θ Y H
      (neighborSet s x (scl K j) (scl K (jOf s K (g u))) (cfC s x (scl K j) (g u))) capU Q)
    (hN2 : 2 * d * boxCount d (scl K j) ≤ capU 0)
    (hNQ : (2 * d * boxCount d (scl K j) + 1) * (d + 2) ≤ Q)
    (hcapN : capU (lev (latC s x (scl K j)) (scl K (jOf s K (g u))) - levC s x (scl K j)) ≤
      capN)
    (hM : (cM + capN + 1) * (d + 2) ≤ Q) :
    Triple Q base neighborStep
      (fun σ => (G σ ∧ σ.arrays 1 196 = u) ∧ CutList 50 0 cM f0 PM σ)
      (fun σ => G σ ∧ CutList 50 0 (cM + capN) f0 (fun e => PM e ∨
        e ∈ neighborBoxes s x (scl K j) (scl K (jOf s K (g u))) (cfC s x (scl K j) (g u))) σ)
      (neighborStepCost d (scl K j) (capU d) capN) := by
  classical
  have hr1 : 1 ≤ scl K j := one_le_scl K j
  obtain ⟨hsc1, hsc2⟩ := earlier_scale hj hx hy
  have hclean := (cent_spec hx).1
  have hdQ := hq.dim
  have hKQ := hq.radius
  have hcnt := hq.count
  have hLd : lev (latC s x (scl K j)) (2 * scl K j) ≤ d := lev_le_d _ _
  have hbL : lev (latC s x (scl K j)) (scl K (jOf s K (g u))) ≤
      lev (latC s x (scl K j)) (2 * scl K j) := lev_mono _ hsc2
  have hWK : (3 * c0B d + 3 * c1B d) * scl K j ≤ kRho d * scl K j :=
    Nat.mul_le_mul_right _ (by unfold kRho; omega)
  have h0K : c0B d * scl K (jOf s K (g u)) ≤ kRho d * scl K j := by
    have h1 : c0B d * scl K (jOf s K (g u)) ≤ c0B d * (2 * scl K j) :=
      Nat.mul_le_mul_left _ hsc2
    have h2 : c0B d * (2 * scl K j) = 2 * c0B d * scl K j := by ring
    have h3 : 2 * c0B d * scl K j ≤ kRho d * scl K j :=
      Nat.mul_le_mul_right _ (by unfold kRho; omega)
    omega
  have hcn : nrm (cfC s x (scl K j) (g u)) ≤ 3 * c1B d * scl K j :=
    (nrm_le_l1 _).trans (earlier_info hj hx hy).2.2.2
  let X := fun σ => (G σ ∧ σ.arrays 1 196 = u) ∧ CutList 50 0 cM f0 PM σ
  have pi : PrepInput s K j x g m u Q base X :=
    { input := fun σ h => hf.input σ h.1.1
      dim := fun σ h => hf.dim σ h.1.1
      center := fun σ h => hf.center σ h.1.1
      scale := fun σ h => hf.scale σ h.1.1
      c0 := fun σ h => hf.c0 σ h.1.1
      c1 := fun σ h => hf.c1 σ h.1.1
      table := fun σ h => hf.table σ h.1.1
      index := fun σ h => h.1.2
      chain := fun σ h => hf.level.chain σ h.1.1
      top := fun σ h => hf.top σ h.1.1
      vars := fun k hk => ((hf.vars k (Or.inl hk)).and (varStable_var (by
        unfold PrepVar at hk; omega) _)).and
        (varStable_cutList (by unfold PrepVar at hk; omega))
      arrays := fun b hb' => ((hf.arrays b (by unfold StepArray; omega)).and
        (arrayStable_var _ _ _)).and (arrayStable_cutList (by omega)) }
  have tp := triple_prep pi hb hq hj hx hu hm hy hdR
  let Yv := fun σ => (((G σ ∧ σ.arrays 1 196 = u) ∧ Slot d 56 (cfC s x (scl K j) (g u)) σ) ∧
    σ.arrays 1 191 = lev (latC s x (scl K j)) (scl K (jOf s K (g u)))) ∧
    σ.arrays 1 192 = ((c0B d * scl K (jOf s K (g u)) : ℕ) : ℤ)
  have yv : ∀ k, StepVar k → k ≠ 196 → k ≠ 191 → k ≠ 192 → VarStable Yv k :=
    fun k hk h1 h2 h3 σ v h => ⟨⟨⟨⟨hf.vars k hk σ v h.1.1.1.1,
      (write_var_ne (Ne.symm h1) _).trans h.1.1.1.2⟩, varStable_slot _ _ _ σ v h.1.1.2⟩,
      (write_var_ne (Ne.symm h2) _).trans h.1.2⟩, (write_var_ne (Ne.symm h3) _).trans h.2⟩
  have ya : ∀ b, StepArray b → b ≠ 56 → ArrayStable Yv b :=
    fun b hb' h56 σ i v h => ⟨⟨⟨⟨hf.arrays b hb' σ i v h.1.1.1.1,
      arrayStable_var _ _ _ σ i v h.1.1.1.2⟩, arrayStable_slot h56 _ σ i v h.1.1.2⟩,
      arrayStable_var _ _ _ σ i v h.1.2⟩, arrayStable_var _ _ _ σ i v h.2⟩
  have pk := triple_saveList (Q := Q) (base := base) (G := Yv) (a := 50) (s := 0) (c := cM)
    (f0 := f0) (P := PM) (yv 151 (by unfold StepVar; omega) (by decide) (by decide) (by decide))
  have tp' := tp.mono (R' := fun σ => Yv σ ∧ CutList 50 0 cM f0 PM σ) (fun _ h => h)
    (fun σ h => ⟨⟨⟨⟨h.1.1.1.1, h.1.1.2⟩, h.1.2⟩, h.2⟩, h.1.1.1.2⟩) le_rfl
  let fW0 : ℕ → Cut d := fun _ => (0, 0, 0)
  let Z := fun σ => (Yv σ ∧ SavedList 50 0 cM f0 PM σ) ∧
    CutList 51 0 0 fW0 (fun _ => False) σ
  have a150 : Triple Q base (.assign 150 0)
      (fun σ => (Yv σ ∧ SavedList 50 0 cM f0 PM σ) ∧ σ.arrays 1 150 = σ.arrays 1 151) Z
      20 := by
    refine (Triple.assign fun σ h => ⟨⟨yv 150 (by unfold StepVar UpperVar; omega) (by decide)
      (by decide) (by decide) σ _ h.1.1, varStable_savedList (by decide) σ _ h.1.2⟩,
      cutList_start (fun u hu => absurd hu (Nat.not_lt_zero _)) ?_⟩).mono (fun _ h => h)
      (fun _ h => h) (by simp [Expression.length])
    rw [write_var_self]
    rfl
  have zv : ∀ k, StepVar k → k ≠ 196 → k ≠ 191 → k ≠ 192 → k ≠ 151 → k ≠ 150 →
      VarStable Z k :=
    fun k hk h1 h2 h3 h4 h5 => ((yv k hk h1 h2 h3).and (varStable_savedList h4)).and
      (varStable_cutList h5)
  have bst := triple_boxStart (Q := Q) (base := base) (F := Z)
    (Rt := (3 * .var 33 + 3 * .var 34) * .var 40) (R := (3 * c0B d + 3 * c1B d) * scl K j)
    (zv 189 (by unfold StepVar; omega) (by decide) (by decide) (by decide) (by decide)
      (by decide))
    (zv 188 (by unfold StepVar; omega) (by decide) (by decide) (by decide) (by decide)
      (by decide))
    (zv 171 (by unfold StepVar; omega) (by decide) (by decide) (by decide) (by decide)
      (by decide))
    (fun σ h => hf.dim σ h.1.1.1.1.1.1)
    (fun σ h => by
      have h33 := hf.c0 σ h.1.1.1.1.1.1
      have h34 := hf.c1 σ h.1.1.1.1.1.1
      have h40 := hf.scale σ h.1.1.1.1.1.1
      have e0 : 3 * c0B d + 3 * c1B d ≤ (3 * c0B d + 3 * c1B d) * scl K j :=
        Nat.le_mul_of_pos_right _ hr1
      exact Term.val_mul_nat (Term.val_add_nat (Term.val_mul_nat (Term.val_ofNat 3)
        (Term.val_var_nat h33) (by omega)) (Term.val_mul_nat (Term.val_ofNat 3)
        (Term.val_var_nat h34) (by omega)) (by
          have : 3 * c0B d + 3 * c1B d ≤ (3 * c0B d + 3 * c1B d) * scl K j :=
            Nat.le_mul_of_pos_right _ hr1
          omega)) (Term.val_var_nat h40) (by omega))
    (by omega) ((Nat.pow_le_pow_left (by omega) d).trans hcnt)
  let G2 := fun σ => ((Yv σ ∧ SavedList 50 0 cM f0 PM σ) ∧
    σ.arrays 1 189 = (((3 * c0B d + 3 * c1B d) * scl K j : ℕ) : ℤ)) ∧
    σ.arrays 1 188 = ((boxCount d (scl K j) : ℕ) : ℤ)
  have bst' := bst.mono (R' := fun σ => G2 σ ∧ CutList 51 0 0 fW0 (fun _ => False) σ)
    (fun _ h => h) (fun σ h => ⟨⟨⟨h.1.1.1, h.1.2⟩, h.2⟩, h.1.1.2⟩) le_rfl
  have yG : ∀ σ, Yv σ → G σ := fun σ h => h.1.1.1.1
  have g2Y : ∀ σ, G2 σ → Yv σ := fun σ h => h.1.1.1
  have g2v : ∀ k, StepVar k → k ≠ 196 → k ≠ 191 → k ≠ 192 → k ≠ 151 → k ≠ 189 → k ≠ 188 →
      VarStable G2 k := fun k hk h1 h2 h3 h4 h5 h6 =>
    (((yv k hk h1 h2 h3).and (varStable_savedList h4)).and (varStable_var h5 _)).and
      (varStable_var h6 _)
  have g2a : ∀ b, StepArray b → b ≠ 56 → b ≠ 50 → ArrayStable G2 b := fun b hb' h1 h2 =>
    (((ya b hb' h1).and (arrayStable_savedList h2)).and (arrayStable_var _ _ _)).and
      (arrayStable_var _ _ _)
  have nf : NeighborFrame s x (scl K j) (lev (latC s x (scl K j)) (scl K (jOf s K (g u))))
      (scl K (jOf s K (g u))) (cfC s x (scl K j) (g u)) Q base G2 :=
    { input := fun σ h => hf.input σ (yG σ (g2Y σ h))
      center := fun σ h => hf.center σ (yG σ (g2Y σ h))
      dim := fun σ h => hf.dim σ (yG σ (g2Y σ h))
      shift := fun σ h => (g2Y σ h).1.1.2
      level := fun σ h => (g2Y σ h).1.2
      radius := fun σ h => (g2Y σ h).2
      flags := fun σ h => hf.flags σ (yG σ (g2Y σ h)) _ hbL
      vars := fun k hk => g2v k (by unfold StepVar PrepVar UpperVar; omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      arrays := fun b hb' => g2a b (by unfold StepArray; omega) (by omega) (by omega) }
  have ba := triple_boxCuts (Q := Q) (base := base) (G := G2) (body := neighborBody) (a := 51)
    (R := (3 * c0B d + 3 * c1B d) * scl K j) (N := boxCount d (scl K j))
    (T := neighborCost d (scl K j)) (f0 := fW0)
    (A := fun v e => NeighborCut s x (scl K j) (lev (latC s x (scl K j)) (scl K (jOf s K (g u))))
      (scl K (jOf s K (g u))) (cfC s x (scl K j) (g u)) v e) rfl
    (fun σ h => nf.dim σ h) (fun σ h => h.1.2) (fun σ h => h.2)
    (fun k hk => g2v k (by unfold StepVar PrepVar; omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega))
    (g2a 9 (by unfold StepArray; omega) (by omega) (by omega)) (by decide)
    (fun v hv c' P hc' => triple_neighborBody nf hb hclean hq hv hcn
      (by have := Nat.mul_le_mul_right d (show lev (latC s x (scl K j))
            (scl K (jOf s K (g u))) + 1 ≤ d + 1 by omega)
          have e3 : (d + 1) * d = d * d + d := by ring
          omega) (by omega)
      ((Nat.mul_le_mul_right _ (by omega)).trans hNQ)) (by omega) (by omega)
  have hfu : UpperFrame (latC s x (scl K j)) (levC s x (scl K j))
      (lev (latC s x (scl K j)) (scl K (jOf s K (g u)))) (2 * scl K j) B (kNorm d) Q base G2 :=
    { level := hf.level.of (fun σ h => yG σ (g2Y σ h)) (fun k hk => g2v k
        (by unfold StepVar UpperVar; omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)) (g2a 52 (by unfold StepArray; omega) (by omega) (by omega))
      heights := fun σ h => hf.heights σ (yG σ (g2Y σ h))
      tables := fun σ h => hf.tables σ (yG σ (g2Y σ h))
      low := fun σ h => hf.low σ (yG σ (g2Y σ h))
      high := fun σ h => (g2Y σ h).1.2
      width := fun σ h => hf.width σ (yG σ (g2Y σ h))
      count := fun σ h => hf.count σ (yG σ (g2Y σ h))
      vars := fun k hk => g2v k (Or.inr (Or.inl hk)) (by unfold UpperVar at hk; omega)
        (by unfold UpperVar at hk; omega) (by unfold UpperVar at hk; omega)
        (by unfold UpperVar at hk; omega) (by unfold UpperVar at hk; omega)
        (by unfold UpperVar at hk; omega)
      arrays := fun b hb' => g2a b (by unfold StepArray; omega) (by omega) (by omega) }
  have up := triple_upperPhase (f0 := fW0) hfu hub hN2
  have ba' := ba.mono (R' := fun σ => G2 σ ∧ CutList 51 0 (2 * d * boxCount d (scl K j)) fW0
      (· ∈ neighborSet s x (scl K j) (scl K (jOf s K (g u))) (cfC s x (scl K j) (g u))) σ)
    (fun _ h => h) (fun σ h => ⟨h.1, h.2.mono le_rfl fun e => by
      rw [neighborSet, mem_nbA_iff]
      rfl⟩) le_rfl
  have hbd : lev (latC s x (scl K j)) (scl K (jOf s K (g u))) - levC s x (scl K j) ≤ d := by
    omega
  have rest : Triple Q base (.seq (.assign 150 (.var 151)) copyLoop)
      (UpperState (latC s x (scl K j)) (levC s x (scl K j)) (kNorm d)
        (lev (latC s x (scl K j)) (scl K (jOf s K (g u))) - levC s x (scl K j))
        (neighborSet s x (scl K j) (scl K (jOf s K (g u))) (cfC s x (scl K j) (g u))) capU G2
        (lev (latC s x (scl K j)) (scl K (jOf s K (g u))) - levC s x (scl K j)))
      (fun σ => G σ ∧ CutList 50 0 (cM + capN) f0 (fun e => PM e ∨
        e ∈ neighborBoxes s x (scl K j) (scl K (jOf s K (g u))) (cfC s x (scl K j) (g u))) σ)
      (20 + copyCost d capN) := by
    rintro σ ⟨hG2, fW, p0, p1, h01, hcap1, hseg, hAL, h152, h153⟩
    have hcU := hub.capacity.1
    have hp1N : p1 ≤ capN := hcap1.trans hcapN
    let G5 := fun τ => ((Yv τ ∧ CutRows 51 p1 fW τ) ∧ τ.arrays 1 152 = p0) ∧
      τ.arrays 1 153 = p1
    have g5v : ∀ k, StepVar k → k ≠ 196 → k ≠ 191 → k ≠ 192 → k ≠ 152 → k ≠ 153 →
        VarStable G5 k := fun k hk h1 h2 h3 h4 h5 σ' v h =>
      ⟨⟨⟨yv k hk h1 h2 h3 σ' v h.1.1.1, cutRows_write_var h.1.1.2 k v⟩,
        (write_var_ne (Ne.symm h4) _).trans h.1.2⟩, (write_var_ne (Ne.symm h5) _).trans h.2⟩
    have g5a : ∀ b, StepArray b → b ≠ 56 → b ≠ 51 → ArrayStable G5 b :=
      fun b hb' h1 h2 σ' i v h => ⟨⟨⟨ya b hb' h1 σ' i v h.1.1.1,
        cutRows_write_other h.1.1.2 h2 i v⟩, arrayStable_var _ _ _ σ' i v h.1.2⟩,
        arrayStable_var _ _ _ σ' i v h.2⟩
    have unp := triple_restoreList (Q := Q) (base := base) (G := G5) (a := 50) (s := 0) (c := cM)
      (f0 := f0) (P := PM) (g5v 150 (by unfold StepVar UpperVar; omega) (by decide) (by decide)
        (by decide) (by decide) (by decide))
    have ci : CopyInput p0 p1 fW Q base G5 :=
      ⟨fun τ h => hf.dim τ (yG τ h.1.1.1), fun τ h => h.1.2, fun τ h => h.2,
        fun τ h => h.1.1.2,
        fun k hk => g5v k (by unfold StepVar PrepVar UpperVar; omega) (by omega) (by omega)
          (by omega) (by omega) (by omega),
        fun b hb' => g5a b (by unfold StepArray; omega) (by omega) (by omega)⟩
    have cl := triple_copyLoop (s := 0) (c := cM) (f0 := f0) (P := PM) ci h01 (by omega)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (show p1 + 1 ≤ capU (lev (latC s x (scl K j))
        (scl K (jOf s K (g u))) - levC s x (scl K j)) + 1 by omega)) hcU)
      ((Nat.mul_le_mul_right _ (by omega)).trans hM)
    have hrows : CutRows 51 p1 fW σ := fun w hw => hAL.old_row hw
    have pre : G5 σ ∧ SavedList 50 0 cM f0 PM σ :=
      ⟨⟨⟨⟨g2Y σ hG2, hrows⟩, h152⟩, h153⟩, hG2.1.1.2⟩
    obtain ⟨hpost, hcost⟩ := (unp.seq cl) σ pre
    refine ⟨⟨yG _ hpost.1.1.1.1, hpost.2.mono (by omega) fun e => or_congr_right ?_⟩, ?_⟩
    · rw [hseg e, levelSets_last]
      rfl
    · have : copyCost d (p1 - p0) ≤ copyCost d capN := by
        unfold copyCost
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
      omega
  have main := tp'.seq (pk.seq (a150.seq (bst'.seq (ba'.seq (up.seq rest)))))
  refine main.mono (fun _ h => h) (fun _ h => h) ?_
  have hmono : upperCost d (kNorm d)
      (lev (latC s x (scl K j)) (scl K (jOf s K (g u))) - levC s x (scl K j))
      (capU (lev (latC s x (scl K j)) (scl K (jOf s K (g u))) - levC s x (scl K j))) ≤
      upperCost d (kNorm d) d (capU d) := by
    have hc := hub.cap_mono hbd
    unfold upperCost upperStepCost passCost
    have h1 := Nat.mul_le_mul_right (47 + (rowCost d + expandCost d (kNorm d))) hc
    exact Nat.add_le_add_left (Nat.mul_le_mul hbd (by omega)) _
  simp only [neighborStepCost, boxCount, Term.toExpression_mul, Term.toExpression_add,
    Term.toExpression_var, Term.toExpression_ofNat, Expression.length, length_wrapExpression]
  omega

end B0180.Ram
