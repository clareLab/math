module

public import B0180.Algorithm.NeighborLoop

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open Finset

variable {d n Q base r : ℕ} [NeZero d] {s : Fin d → Equiv.Perm (Fin n)} {x : Fin n}
variable {G : State → Prop}

def positivePhase : Command :=
  .seq (.assign 150 0) (.seq (.assign 191 (.var 80)) (.seq (.assign 192 (.var 118))
    (.seq (fillSlot 57 0) (.seq (boxStart (2 * .var 118)) (boxLoop positiveBody)))))

structure PositiveSetup (s : Fin d → Equiv.Perm (Fin n)) (x : Fin n) (r Q base : ℕ)
    (G : State → Prop) : Prop where
  input : ∀ σ, G σ → BaseFrame s σ
  center : ∀ σ, G σ → σ.arrays 1 50 = x.1
  proj : ProjectionInput (cv (latC s x r)) (levC s x r) Q base G
  radius : ∀ σ, G σ → σ.arrays 1 118 = ((c0B d * r : ℕ) : ℤ)
  flags : ∀ σ, G σ → PivFlags (levC s x r) (Piv (latC s x r) (levC s x r)) σ
  vars : ∀ k, (51 ≤ k ∧ k ≤ 56) ∨ (70 ≤ k ∧ k ≤ 71) ∨ k = 150 ∨ k = 171 ∨
    (187 ≤ k ∧ k ≤ 192) → VarStable G k
  arrays : ∀ b, b = 9 ∨ b = 50 ∨ b = 57 ∨ b = 58 → ArrayStable G b

def positiveCount (d r : ℕ) := (2 * (2 * c0B d * r) + 1) ^ d

def positiveStageCost (d r : ℕ) :=
  500 + d * 400 + (50 + positiveCount d r * (150 + d * 400 + positiveCost d r))

theorem triple_positivePhase (hf : PositiveSetup s x r Q base G) (hb : Sizes d n Q base)
    (hx : DefectFree s x (aB d * r)) (hr : 1 ≤ r) (hq : LatticeBounds d r Q)
    (hcap : (2 * d * positiveCount d r + 1) * (d + 2) ≤ Q) (f0 : ℕ → Cut d) :
    Triple Q base positivePhase G (fun σ => G σ ∧ CutList 50 0 (2 * d * positiveCount d r) f0
      (· ∈ positiveBoxes s x r) σ) (positiveStageCost d r) := by
  classical
  have hdQ := hq.dim
  have hKQ := hq.radius
  have h2K : 2 * c0B d * r ≤ kRho d * r := Nat.mul_le_mul_right _ (by unfold kRho; omega)
  have h2K' : 2 * (c0B d * r) ≤ kRho d * r := by rw [← Nat.mul_assoc]; exact h2K
  have a1 : Triple Q base (.assign 150 0) G (fun σ => G σ ∧ CutList 50 0 0 f0 (fun _ => False) σ)
      20 :=
    (Triple.assign fun σ h => ⟨hf.vars 150 (by omega) σ _ h, cutList_start
      (fun u hu => absurd hu (Nat.not_lt_zero _)) (by rw [write_var_self]; rfl)⟩).mono
      (fun _ h => h) (fun _ h => h) (by simp [Expression.length])
  let AL := CutList 50 0 0 f0 (fun _ => False)
  let G1 := fun σ => G σ ∧ σ.arrays 1 191 = levC s x r
  have a2 : Triple Q base (.assign 191 (.var 80)) (fun σ => G σ ∧ AL σ)
      (fun σ => G1 σ ∧ AL σ) 20 :=
    (Triple.assign fun σ h => ⟨⟨hf.vars 191 (by omega) σ _ h.1, by
      rw [write_var_self, Term.val_var]; exact hf.proj.index σ h.1⟩,
      h.2.write_var (by decide) _⟩).mono (fun _ h => h) (fun _ h => h)
      (by simp [Expression.length])
  let G2 := fun σ => G1 σ ∧ σ.arrays 1 192 = ((c0B d * r : ℕ) : ℤ)
  have a3 : Triple Q base (.assign 192 (.var 118)) (fun σ => G1 σ ∧ AL σ)
      (fun σ => G2 σ ∧ AL σ) 20 :=
    (Triple.assign fun σ h => ⟨⟨⟨hf.vars 192 (by omega) σ _ h.1.1,
      (write_var_ne (by decide) _).trans h.1.2⟩, by
        rw [write_var_self, Term.val_var]; exact hf.radius σ h.1.1⟩,
      h.2.write_var (by decide) _⟩).mono (fun _ h => h) (fun _ h => h)
      (by simp [Expression.length])
  have g2v : ∀ k, (51 ≤ k ∧ k ≤ 56) ∨ (70 ≤ k ∧ k ≤ 71) ∨ k = 171 ∨
      (187 ≤ k ∧ k ≤ 190) → VarStable (fun σ => G2 σ ∧ AL σ) k := fun k hk σ v h =>
    ⟨⟨⟨hf.vars k (by omega) σ v h.1.1.1, (write_var_ne (by omega) _).trans h.1.1.2⟩,
      (write_var_ne (by omega) _).trans h.1.2⟩, h.2.write_var (by omega) _⟩
  have fl := triple_fillSlot (Q := Q) (base := base) (F := fun σ => G2 σ ∧ AL σ) (a := 57)
    (u := 0) (w := (0 : Fin d → ℤ)) (g2v 70 (by omega))
    (fun σ i v h => ⟨⟨⟨hf.arrays 57 (by omega) σ i v h.1.1.1,
      arrayStable_var _ _ _ σ i v h.1.1.2⟩, arrayStable_var _ _ _ σ i v h.1.2⟩,
      arrayStable_cutList (by decide) σ i v h.2⟩)
    (fun σ h => hf.proj.dim σ h.1.1.1) (fun σ h t _ => by simp) (by omega)
  let G3 := fun σ => (G2 σ ∧ AL σ) ∧ Slot d 57 0 σ
  have bs := triple_boxStart (Q := Q) (base := base) (F := G3) (Rt := 2 * .var 118)
    (R := 2 * c0B d * r) (fun σ v h => ⟨g2v 189 (by omega) σ v h.1, varStable_slot _ _ _ σ v h.2⟩)
    (fun σ v h => ⟨g2v 188 (by omega) σ v h.1, varStable_slot _ _ _ σ v h.2⟩)
    (fun σ v h => ⟨g2v 171 (by omega) σ v h.1, varStable_slot _ _ _ σ v h.2⟩)
    (fun σ h => hf.proj.dim σ h.1.1.1.1)
    (fun σ h => by
      rw [Term.val_mul_nat (Term.val_ofNat 2) (Term.val_var_nat (hf.radius σ h.1.1.1.1))
        (by omega), Nat.mul_assoc])
    (by omega) ((Nat.pow_le_pow_left (by omega) d).trans hq.count)
  let G4 := fun σ => (((G2 σ ∧ Slot d 57 0 σ) ∧ σ.arrays 1 189 = ((2 * c0B d * r : ℕ) : ℤ)) ∧
    σ.arrays 1 188 = ((positiveCount d r : ℕ) : ℤ))
  have bs' := bs.mono (R' := fun σ => G4 σ ∧ AL σ) (fun _ h => h)
    (fun σ h => ⟨⟨⟨⟨h.1.1.1.1, h.1.1.2⟩, h.1.2⟩, h.2⟩, h.1.1.1.2⟩) le_rfl
  have g4G : ∀ σ, G4 σ → G σ := fun σ h => h.1.1.1.1.1
  have g4v : ∀ k, (51 ≤ k ∧ k ≤ 56) ∨ (70 ≤ k ∧ k ≤ 71) ∨ k = 150 ∨ k = 187 ∨ k = 190 →
      VarStable G4 k := fun k hk σ v h =>
    ⟨⟨⟨⟨⟨hf.vars k (by omega) σ v h.1.1.1.1.1, (write_var_ne (by omega) _).trans h.1.1.1.1.2⟩,
      (write_var_ne (by omega) _).trans h.1.1.1.2⟩, varStable_slot _ _ _ σ v h.1.1.2⟩,
      (write_var_ne (by omega) _).trans h.1.2⟩, (write_var_ne (by omega) _).trans h.2⟩
  have g4a : ∀ b, b = 9 ∨ b = 10 ∨ b = 25 ∨ b = 26 ∨ b = 50 ∨ b = 58 → ArrayStable G4 b :=
    fun b hb' σ i v h => ⟨⟨⟨⟨⟨if h' : b = 10 ∨ b = 25 ∨ b = 26 then
      hf.proj.arrays b h' σ i v h.1.1.1.1.1 else hf.arrays b (by omega) σ i v h.1.1.1.1.1,
      arrayStable_var _ _ _ σ i v h.1.1.1.1.2⟩, arrayStable_var _ _ _ σ i v h.1.1.1.2⟩,
      arrayStable_slot (by omega) _ σ i v h.1.1.2⟩, arrayStable_var _ _ _ σ i v h.1.2⟩,
      arrayStable_var _ _ _ σ i v h.2⟩
  have pf : PositiveFrame s x r Q base G4 :=
    { input := fun σ h => hf.input σ (g4G σ h)
      center := fun σ h => hf.center σ (g4G σ h)
      proj := ⟨fun σ h => hf.proj.dim σ (g4G σ h), fun σ h => hf.proj.index σ (g4G σ h),
        fun σ h => hf.proj.ys σ (g4G σ h), fun σ h => hf.proj.ps σ (g4G σ h),
        fun σ h => hf.proj.den σ (g4G σ h), fun k hk σ v h =>
          ⟨⟨⟨⟨⟨hf.proj.vars k hk σ v h.1.1.1.1.1,
            (write_var_ne (by omega) _).trans h.1.1.1.1.2⟩,
            (write_var_ne (by omega) _).trans h.1.1.1.2⟩, varStable_slot _ _ _ σ v h.1.1.2⟩,
            (write_var_ne (by omega) _).trans h.1.2⟩, (write_var_ne (by omega) _).trans h.2⟩,
        fun a ha => g4a a (by omega)⟩
      zero := fun σ h => h.1.1.2
      level := fun σ h => h.1.1.1.1.2
      radius := fun σ h => h.1.1.1.2
      flags := fun σ h => hf.flags σ (g4G σ h)
      vars := fun k hk => g4v k (by omega)
      arrays := fun b hb' => g4a b (by omega) }
  have ba := triple_boxCuts (Q := Q) (base := base) (G := G4) (body := positiveBody) (a := 50)
    (R := 2 * c0B d * r) (N := positiveCount d r) (T := positiveCost d r) (f0 := f0)
    (A := PositiveCut s x r) rfl (fun σ h => hf.proj.dim σ (g4G σ h)) (fun σ h => h.1.2)
    (fun σ h => h.2) (fun k hk => g4v k (by omega)) (g4a 9 (by omega)) (by decide)
    (fun v hv c P hc => triple_positiveBody pf hb hx hr hq hv
      ((Nat.mul_le_mul_right _ (by omega)).trans hcap)) (by omega) (by omega)
  refine (a1.seq (a2.seq (a3.seq ((fl.mono (fun _ h => h) (fun σ h => h) le_rfl).seq
    (bs'.seq ba))))).mono (fun _ h => h) (fun σ h => ⟨g4G σ h.1, h.2.mono le_rfl fun e => by
      rw [mem_positiveBoxes_iff]
      rfl⟩) ?_
  simp only [positiveStageCost, Term.toExpression_mul, Term.toExpression_var,
    Term.toExpression_ofNat, Expression.length, length_wrapExpression]
  omega

end B0180.Ram
