module

public import B0180.Algorithm.SetupData

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open Finset

variable {d Q base : ℕ} [NeZero d] {Λ : AddSubgroup (Fin d → ℤ)}

def levelSetup : Command :=
  .seq (.seq (.seq (.assign 116 (.var 155)) tableParameters)
    (.seq (.assign 103 (.var 109)) (.assign 106 (.var 110))))
  (.seq (.seq (.assign 164 (.var 155 - 1)) (.seq (loadRow 12 52 164) (normCommand 52)))
    (.seq (.assign 165 (.var 168 * .var 72))
      (.seq (.assign 162 (.var 30 * .var 72 + 1)) (.assign 161 (.get 14 (.var 164))))))

def levelSetupZero : Command :=
  .seq (.seq (.seq (.assign 116 0) tableParameters)
    (.seq (.assign 103 (.var 109)) (.assign 106 (.var 110)))) (.assign 165 0)

structure LevelInput (Λ : AddSubgroup (Fin d → ℤ)) (B L : ℕ) (Q base : ℕ) (G : State → Prop) :
    Prop where
  dim : ∀ σ, G σ → inputDim.val Q base σ = d
  chain : ∀ σ, G σ → RowsTable d 12 (cv Λ) L σ
  pivots : ∀ σ, G σ → PivotTable (cv Λ) L σ
  sg : ∀ σ, G σ → σ.arrays 1 168 = sgB d
  tau : ∀ σ, G σ → σ.arrays 1 30 = tau d
  factor : ∀ σ, G σ → σ.arrays 1 113 = reductionFactor d
  bound : ∀ σ, G σ → σ.arrays 1 114 = B
  stride : ∀ σ, G σ → σ.arrays 1 115 = rowCount d B 0
  vars : ∀ k, k = 70 ∨ k = 72 ∨ k = 73 ∨ k = 103 ∨ k = 106 ∨ (109 ≤ k ∧ k ≤ 111) ∨ k = 116 ∨
    k = 117 ∨ k = 161 ∨ k = 162 ∨ k = 164 ∨ k = 165 → VarStable G k
  slot : ArrayStable G 52

def TableLevel (d B m : ℕ) (σ : State) : Prop :=
  σ.arrays 1 103 = tableOffset d B m ∧ σ.arrays 1 106 = reductionRadius d B m

def LevelParams (Λ : AddSubgroup (Fin d → ℤ)) (m : ℕ) (σ : State) : Prop :=
  σ.arrays 1 164 = ((m - 1 : ℕ) : ℤ) ∧ σ.arrays 1 72 = cl Λ (m - 1) ∧
    σ.arrays 1 165 = ((sgB d * cl Λ (m - 1) : ℕ) : ℤ) ∧
    σ.arrays 1 162 = ((tau d * cl Λ (m - 1) : ℕ) : ℤ) + 1 ∧
    σ.arrays 1 161 = ((pv (cv Λ) (m - 1) : Fin d) : ℕ)

theorem varStable_tableLevel {d B m k : ℕ} (h1 : k ≠ 103) (h2 : k ≠ 106) :
    VarStable (TableLevel d B m) k := fun _ v h =>
  ⟨(write_var_ne (Ne.symm h1) v).trans h.1, (write_var_ne (Ne.symm h2) v).trans h.2⟩

theorem arrayStable_tableLevel {d B m b : ℕ} : ArrayStable (TableLevel d B m) b :=
  fun σ i v h => ⟨arrayStable_var _ _ _ σ i v h.1, arrayStable_var _ _ _ σ i v h.2⟩

theorem varStable_levelParams {m k : ℕ} (h : k ≠ 164 ∧ k ≠ 72 ∧ k ≠ 165 ∧ k ≠ 162 ∧ k ≠ 161) :
    VarStable (LevelParams Λ m) k := fun _ v hp =>
  ⟨(write_var_ne (Ne.symm h.1) v).trans hp.1, (write_var_ne (Ne.symm h.2.1) v).trans hp.2.1,
    (write_var_ne (Ne.symm h.2.2.1) v).trans hp.2.2.1,
    (write_var_ne (Ne.symm h.2.2.2.1) v).trans hp.2.2.2.1,
    (write_var_ne (Ne.symm h.2.2.2.2) v).trans hp.2.2.2.2⟩

theorem arrayStable_levelParams {m b : ℕ} : ArrayStable (LevelParams Λ m) b :=
  fun σ i v h => ⟨arrayStable_var _ _ _ σ i v h.1, arrayStable_var _ _ _ σ i v h.2.1,
    arrayStable_var _ _ _ σ i v h.2.2.1, arrayStable_var _ _ _ σ i v h.2.2.2.1,
    arrayStable_var _ _ _ σ i v h.2.2.2.2⟩

theorem triple_tablePart {G : State → Prop} {B L : ℕ} (hf : LevelInput Λ B L Q base G)
    (hq : ReductionSizes d B Q) {m : ℕ} (hm : m ≤ d) (e : Term)
    (he : ∀ σ, G σ → e.val Q base σ = m) (hel : e.toExpression.length ≤ 7) :
    Triple Q base (.seq (.seq (.assign 116 e) tableParameters)
      (.seq (.assign 103 (.var 109)) (.assign 106 (.var 110)))) G
      (fun σ => G σ ∧ TableLevel d B m σ) (400 + d * 400) := by
  have tp : TableParameters d B Q base G :=
    ⟨hf.dim, hf.factor, hf.bound, hf.stride, fun k h1 h2 => hf.vars k (by omega)⟩
  have a1 : Triple Q base (.assign 116 e) G (fun σ => G σ ∧ σ.arrays 1 116 = m) 20 :=
    (Triple.assign fun σ h => ⟨hf.vars 116 (by omega) σ _ h, by rw [write_var_self, he σ h]⟩).mono
      (fun _ h => h) (fun _ h => h) (by omega)
  have t := triple_tableParameters tp hq hm
  let H := fun σ => G σ ∧ TablePosition d B m σ
  have a2 : Triple Q base (.assign 103 (.var 109)) H
      (fun σ => H σ ∧ σ.arrays 1 103 = tableOffset d B m) 20 :=
    (Triple.assign fun σ h => ⟨⟨hf.vars 103 (by omega) σ _ h.1, (write_var_ne (by decide) _).trans
      h.2.1, (write_var_ne (by decide) _).trans h.2.2.1, (write_var_ne (by decide) _).trans
      h.2.2.2⟩, by rw [write_var_self, Term.val_var, h.2.1]⟩).mono (fun _ h => h)
      (fun _ h => h) (by simp [Expression.length])
  have a3 : Triple Q base (.assign 106 (.var 110))
      (fun σ => H σ ∧ σ.arrays 1 103 = tableOffset d B m)
      (fun σ => G σ ∧ TableLevel d B m σ) 20 :=
    (Triple.assign fun σ h => ⟨hf.vars 106 (by omega) σ _ h.1.1,
      (write_var_ne (by decide) _).trans h.2, by rw [write_var_self, Term.val_var, h.1.2.2.1]⟩).mono
      (fun _ h => h) (fun _ h => h) (by simp [Expression.length])
  exact ((a1.seq t).seq (a2.seq a3)).mono (fun _ h => h) (fun _ h => h) (by omega)

theorem triple_levelSetupZero {G : State → Prop} {B L : ℕ} (hf : LevelInput Λ B L Q base G)
    (hq : ReductionSizes d B Q) :
    Triple Q base levelSetupZero G
      (fun σ => (G σ ∧ TableLevel d B 0 σ) ∧ σ.arrays 1 165 = 0) (500 + d * 400) := by
  have tl := triple_tablePart hf hq (Nat.zero_le d) 0 (fun σ _ => Term.val_ofNat 0)
    (by simp [Expression.length])
  have a : Triple Q base (.assign 165 0) (fun σ => G σ ∧ TableLevel d B 0 σ)
      (fun σ => (G σ ∧ TableLevel d B 0 σ) ∧ σ.arrays 1 165 = 0) 20 :=
    (Triple.assign fun σ h => ⟨⟨hf.vars 165 (by omega) σ _ h.1,
      varStable_tableLevel (by decide) (by decide) σ _ h.2⟩, by
        rw [write_var_self]; rfl⟩).mono (fun _ h => h) (fun _ h => h)
      (by simp [Expression.length])
  exact (tl.seq a).mono (fun _ h => h) (fun _ h => h) (by omega)

def levelCostBound (d : ℕ) := 1500 + d * 1500

theorem triple_levelSetup {G : State → Prop} {B R m : ℕ}
    (hf : LevelInput Λ B (lev Λ R) Q base G) (hq : ReductionSizes d B Q)
    (h155 : ∀ σ, G σ → σ.arrays 1 155 = m) (hm1 : 1 ≤ m) (hm : m - 1 < lev Λ R)
    (hc : ∀ t : Fin d, |cv Λ (m - 1) t| ≤ Q)
    (hs : sgB d * cl Λ (m - 1) ≤ Q) (ht : tau d * cl Λ (m - 1) + 1 ≤ Q) :
    Triple Q base levelSetup G
      (fun σ => (G σ ∧ TableLevel d B m σ) ∧ LevelParams Λ m σ) (levelCostBound d) := by
  have hmd : m ≤ d := by have := lev_le_d Λ R; omega
  have hdQ := hq.dim
  have tl := triple_tablePart hf hq hmd (.var 155) (fun σ h => Term.val_var_nat (h155 σ h))
    (by simp [Expression.length])
  let G1 := fun σ => G σ ∧ TableLevel d B m σ
  have v1 : ∀ k, k = 70 ∨ k = 72 ∨ k = 73 ∨ k = 161 ∨ k = 162 ∨ k = 164 ∨ k = 165 →
      VarStable G1 k := fun k hk =>
    (hf.vars k (by omega)).and (varStable_tableLevel (by omega) (by omega))
  have a1 : Triple Q base (.assign 164 (.var 155 - 1)) G1
      (fun σ => G1 σ ∧ σ.arrays 1 164 = ((m - 1 : ℕ) : ℤ)) 50 :=
    (Triple.assign fun σ h => ⟨v1 164 (by decide) σ _ h, by
      rw [write_var_self]
      exact Term.val_sub_nat (Term.val_var_nat (h155 σ h.1)) (Term.val_ofNat 1) hm1
        (by omega)⟩).mono (fun _ h => h) (fun _ h => h) (by simp [Expression.length])
  let G2 := fun σ => G1 σ ∧ σ.arrays 1 164 = ((m - 1 : ℕ) : ℤ)
  have v2 : ∀ k, k = 70 ∨ k = 72 ∨ k = 73 ∨ k = 161 ∨ k = 162 ∨ k = 165 → VarStable G2 k :=
    fun k hk => (v1 k (by omega)).and (varStable_var (by omega) _)
  have hmd' : m - 1 < d := lt_of_lt_of_le hm (lev_le_d Λ R)
  have lr := triple_loadRow (F := G2) (j := 12) (a := 52) (k := 164) (i := m - 1)
    (w := cv Λ (m - 1)) (v2 70 (by decide))
    ((hf.slot.and arrayStable_tableLevel).and (arrayStable_var _ _ _))
    (fun σ h => hf.dim σ h.1.1) (fun σ h => h.2)
    (fun σ h t => hf.chain σ h.1.1 (m - 1) hm t) hmd' hdQ
  let G3 := fun σ => G2 σ ∧ Slot d 52 (cv Λ (m - 1)) σ
  have nm := triple_norm (F := G3) (a := 52) (w := cv Λ (m - 1))
    ((v2 70 (by decide)).and (varStable_slot _ _ _)) ((v2 72 (by decide)).and
      (varStable_slot _ _ _)) ((v2 73 (by decide)).and (varStable_slot _ _ _))
    (fun σ h => hf.dim σ h.1.1.1) (fun σ h => h.2) hc (by omega)
  let G4 := fun σ => G2 σ ∧ σ.arrays 1 72 = cl Λ (m - 1)
  have hcl : ∀ σ, G4 σ → (Term.var 72).val Q base σ = cl Λ (m - 1) := fun σ h => h.2
  have v4 : ∀ k, k = 161 ∨ k = 162 ∨ k = 165 → VarStable G4 k :=
    fun k hk => (v2 k (by omega)).and (varStable_var (by omega) _)
  have a2 : Triple Q base (.assign 165 (.var 168 * .var 72)) G4
      (fun σ => G4 σ ∧ σ.arrays 1 165 = ((sgB d * cl Λ (m - 1) : ℕ) : ℤ)) 50 :=
    (Triple.assign fun σ h => ⟨v4 165 (by decide) σ _ h, by
      rw [write_var_self]
      exact Term.val_mul_nat (Term.val_var_nat (hf.sg σ h.1.1.1)) (hcl σ h) hs⟩).mono
      (fun _ h => h) (fun _ h => h) (by simp [Expression.length])
  let G5 := fun σ => G4 σ ∧ σ.arrays 1 165 = ((sgB d * cl Λ (m - 1) : ℕ) : ℤ)
  have a3 : Triple Q base (.assign 162 (.var 30 * .var 72 + 1)) G5
      (fun σ => G5 σ ∧ σ.arrays 1 162 = ((tau d * cl Λ (m - 1) : ℕ) : ℤ) + 1) 80 :=
    (Triple.assign fun σ h => ⟨⟨v4 162 (by decide) σ _ h.1, (write_var_ne (by decide) _).trans
      h.2⟩, by
      rw [write_var_self]
      have e := Term.val_add_nat (Term.val_mul_nat (Term.val_var_nat (hf.tau σ h.1.1.1.1))
        (hcl σ h.1) (by omega)) (Term.val_ofNat (Q := Q) (base := base) (σ := σ) 1) ht
      rw [e, Nat.cast_add, Nat.cast_one]⟩).mono (fun _ h => h) (fun _ h => h)
      (by simp [Expression.length])
  let G6 := fun σ => G5 σ ∧ σ.arrays 1 162 = ((tau d * cl Λ (m - 1) : ℕ) : ℤ) + 1
  have a4 : Triple Q base (.assign 161 (.get 14 (.var 164))) G6
      (fun σ => G6 σ ∧ σ.arrays 1 161 = ((pv (cv Λ) (m - 1) : Fin d) : ℕ)) 50 := by
    refine (Triple.assign fun σ h => ⟨⟨⟨v4 161 (by decide) σ _ h.1.1,
      (write_var_ne (by decide) _).trans h.1.2⟩, (write_var_ne (by decide) _).trans h.2⟩,
      ?_⟩).mono (fun _ h => h) (fun _ h => h) (by simp [Expression.length])
    rw [write_var_self, Term.val_get_nat 14 (Term.val_var_nat h.1.1.1.2) (by omega),
      pv_eq_maxIndex (cv Λ) (hasPivots_cv_lev Λ R) hm]
    exact hf.pivots σ h.1.1.1.1.1 (m - 1) hm
  refine (tl.seq ((a1.seq (lr.seq (nm.mono (fun _ h => h) (fun σ h => ⟨h.1.1, h.2⟩) le_rfl))).seq
    (a2.seq (a3.seq a4)))).mono (fun _ h => h) (fun σ h => ⟨h.1.1.1.1.1, h.1.1.1.1.2,
      h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩) ?_
  simp only [levelCostBound]
  omega

end B0180.Ram
