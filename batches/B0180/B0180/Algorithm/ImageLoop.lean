module

public import B0180.Algorithm.ImageStep

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open Finset

variable {d Q base : ℕ} [NeZero d]

def boxInit : Command := .seq (fillSlot 42 (0 - .var 118)) (fillSlot 43 (.var 118))

def imageCommand : Command :=
  .seq (.seq (.assign 139 (.var 128 / inputSize)) (.assign 130 1))
    (.seq boxInit (.loop 131 (.var 140 + 1) levelStep))

def imageCost (d l N : ℕ) := 300 + 200 * d + (l + 1) * (levelCost d N + 60)

structure ImageStart (H : State → Prop) (Λ : AddSubgroup (Fin d → ℤ)) (l B n R : ℕ)
    (st ln : ℕ → ℕ) (recs : ℕ → ℕ → Fin d × ℤ × ℤ) (Q base : ℕ) : Prop where
  tables : ∀ σ, H σ → ImageTables Λ l B st ln recs σ
  dim : ∀ σ, H σ → inputDim.val Q base σ = d
  size : ∀ σ, H σ → inputSize.val Q base σ = n
  radius : ∀ σ, H σ → σ.arrays 1 118 = R
  vars : ∀ k, IsScratchVar k ∨ k = 131 ∨ k = 139 → VarStable H k
  arrays : ∀ b, IsScratchArray b → ArrayStable H b

theorem triple_image {H : State → Prop} {Λ : AddSubgroup (Fin d → ℤ)} {l B n R W N : ℕ}
    {A : Finset (Cut d)} {st ln : ℕ → ℕ} {recs : ℕ → ℕ → Fin d × ℤ × ℤ} {a : Fin d}
    {p : ℕ} {z : Fin d → ℤ} (hh : ImageStart H Λ l B n R st ln recs Q base)
    (hm : ImageFormula Λ l B W A a z Q) (hs : RecordSpec Λ l N W A st ln recs) (hN : N ≤ Q)
    (hp : p < n) (hR : R ≤ W) :
    Triple Q base imageCommand
      (fun σ => (H σ ∧ σ.arrays 1 128 = ((a.1 * n + p : ℕ) : ℤ)) ∧ Slot d 9 z σ)
      (fun σ => H σ ∧ Slot d 9 (tileMap Λ l (fun _ => -(R : ℤ)) (fun _ => (R : ℤ)) A a z) σ)
      (imageCost d l N) := by
  let res := tileMap Λ l (fun _ => -(R : ℤ)) (fun _ => (R : ℤ)) A a z
  let H1 := fun σ => H σ ∧ σ.arrays 1 139 = (a.1 : ℤ)
  have hh1 : ImageHyp H1 Λ l B st ln recs a Q base :=
    ⟨fun σ h => hh.tables σ h.1, fun σ h => hh.dim σ h.1, fun σ h => h.2,
      fun k hk => (hh.vars k (by tauto)).and (varStable_var (by
        rcases hk with hk | hk
        · unfold IsScratchVar IsLoadVar at hk
          omega
        · omega) _),
      fun b hb => (hh.arrays b hb).and (arrayStable_var _ _ _)⟩
  have hn : 0 < n := by omega
  have hv := hm.values
  have hRQ : R ≤ Q := by nlinarith
  have s1 : Triple Q base (.assign 139 (.var 128 / inputSize))
      (fun σ => (H σ ∧ σ.arrays 1 128 = ((a.1 * n + p : ℕ) : ℤ)) ∧ Slot d 9 z σ)
      (fun σ => H1 σ ∧ Slot d 9 z σ) 40 := by
    refine (Triple.assign fun σ h => ⟨⟨hh.vars 139 (by tauto) σ _ h.1.1, ?_⟩,
      varStable_slot _ _ _ σ _ h.2⟩).mono (fun _ h => h) (fun _ h => h) (by decide)
    rw [write_var_self, val_ediv_nat (Term.val_var_nat h.1.2) (hh.size σ h.1.1) hn,
      Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hp, Nat.add_zero]
  let F := fun σ => (H1 σ ∧ σ.arrays 1 130 = 1) ∧ Slot d 9 z σ
  have s2 : Triple Q base (.assign 130 1) (fun σ => H1 σ ∧ Slot d 9 z σ) F 8 := by
    refine Triple.assign fun σ h => ⟨⟨hh1.vars 130 (Or.inl (by unfold IsScratchVar; omega)) σ _
      h.1, ?_⟩, varStable_slot _ _ _ σ _ h.2⟩
    rw [write_var_self]
    rfl
  let lo0 : Fin d → ℤ := fun _ => -(R : ℤ)
  let hi0 : Fin d → ℤ := fun _ => (R : ℤ)
  have f70 : VarStable F 70 := fun σ v h =>
    ⟨⟨hh1.vars 70 (Or.inl (by unfold IsScratchVar; omega)) σ v h.1.1,
      (write_var_ne (by decide) _).trans h.1.2⟩, varStable_slot _ _ _ σ v h.2⟩
  have fa : ∀ b, b = 42 ∨ b = 43 → ArrayStable F b := fun b hb σ i v h =>
    ⟨⟨hh1.arrays b (by unfold IsScratchArray; omega) σ i v h.1.1,
      arrayStable_var _ _ _ σ i v h.1.2⟩, arrayStable_slot (by omega) _ σ i v h.2⟩
  have f1 := triple_fillSlot (Q := Q) (base := base) (F := F) (a := 42) (u := 0 - .var 118)
    (w := lo0) f70 (fa 42 (Or.inl rfl)) (fun σ h => hh1.dim σ h.1.1) (fun σ h t _ => by
      rw [val_sub_int (Term.val_ofNat 0) (Term.val_var_nat (hh.radius σ h.1.1.1))
        (by rw [Nat.cast_zero, zero_sub, abs_neg, Nat.abs_cast]; exact_mod_cast hRQ),
        Nat.cast_zero, zero_sub]) hm.dim
  have f2 := triple_fillSlot (Q := Q) (base := base) (F := fun σ => F σ ∧ Slot d 42 lo0 σ)
    (a := 43) (u := .var 118) (w := hi0) (fun σ v h => ⟨f70 σ v h.1, varStable_slot _ _ _ σ v h.2⟩)
    (fun σ i v h => ⟨fa 43 (Or.inr rfl) σ i v h.1, arrayStable_slot (by decide) _ σ i v h.2⟩)
    (fun σ h => hh1.dim σ h.1.1.1) (fun σ h t _ => Term.val_var_nat (hh.radius σ h.1.1.1.1))
    hm.dim
  have s3 : Triple Q base boxInit F (ImageInv H1 Λ l W A a z res 0) (100 + d * 200) := by
    refine (f1.seq f2).mono (fun _ h => h) (fun σ h => ⟨h.1.1.1.1, Or.inl ⟨h.1.1.1.2, Nat.zero_le _,
      lo0, hi0, ⟨⟨h.1.2, h.2⟩, h.1.1.2⟩, fun t => ⟨?_, ?_⟩, rfl⟩⟩) ?_
    · simp only [lo0, abs_neg, Nat.abs_cast]
      push_cast
      omega
    · simp only [hi0, Nat.abs_cast]
      push_cast
      omega
    · have e1 : (0 - Term.var 118).toExpression.length = 33 := by decide
      have e2 : (Term.var 118).toExpression.length = 7 := by decide
      rw [e1, e2]
      omega
  have loop := Triple.loop (Q := Q) (base := base) (k := 131) (e := .var 140 + 1) (N := l + 1)
    (P := ImageInv H1 Λ l W A a z res 0) (I := ImageInv H1 Λ l W A a z res)
    (T := levelCost d N + 10) (b := levelStep)
    (fun σ h => by
      rw [Term.val_add_nat (Term.val_var_nat (hh.tables σ h.1.1).level) (Term.val_ofNat 1)
        (by have := hm.levels.1; omega), Int.toNat_natCast])
    (fun _ h => h) (fun u hu => triple_levelStep hh1 hm hs hN (by omega))
  refine ((s1.seq s2).seq (s3.seq loop)).mono (fun _ h => h) (fun σ h => ⟨h.1.1, ?_⟩) ?_
  · rcases h.2 with ⟨-, hu, -⟩ | ⟨-, s9⟩
    · omega
    · exact s9
  · have e : (Term.var 140 + 1).toExpression.length = 33 := by decide
    rw [e]
    unfold imageCost
    nlinarith

end B0180.Ram
