module

public import B0180.Algorithm.NeighborBoxes
public import B0180.Algorithm.Displacement

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open Finset

variable {d n Q base K j : ℕ} [NeZero d] {s : Fin d → Equiv.Perm (Fin n)} {x : Fin n}
variable {X : State → Prop}

def prepCommand : Command :=
  .seq (.assign 121 (.get 59 (2 * .var 196)))
    (.seq (.assign 124 (.get 59 (2 * .var 196 + 1)))
      (.seq (.assign 90 (3 * .var 34 * .var 40))
        (.seq boxSizeCommand
          (.seq displacementCommand
            (.seq (copyCommand 9 56) (.seq levelCount (.assign 192 (.var 33 * .var 124))))))))

def PrepVar (k : ℕ) : Prop :=
  k = 121 ∨ k = 124 ∨ k = 90 ∨ k = 95 ∨ k = 99 ∨ (51 ≤ k ∧ k ≤ 56) ∨ (70 ≤ k ∧ k ≤ 75) ∨
    (91 ≤ k ∧ k ≤ 96) ∨ k = 122 ∨ k = 191 ∨ k = 192 ∨ k = 198

structure PrepInput (s : Fin d → Equiv.Perm (Fin n)) (K j : ℕ) (x : Fin n) (g : ℕ → Fin n)
    (m u : ℕ) (Q base : ℕ) (X : State → Prop) : Prop where
  input : ∀ σ, X σ → BaseFrame s σ
  dim : ∀ σ, X σ → inputDim.val Q base σ = d
  center : ∀ σ, X σ → σ.arrays 1 50 = x.1
  scale : ∀ σ, X σ → σ.arrays 1 40 = scl K j
  c0 : ∀ σ, X σ → σ.arrays 1 33 = c0B d
  c1 : ∀ σ, X σ → σ.arrays 1 34 = c1B d
  table : ∀ σ, X σ → CenterTable s K g m σ
  index : ∀ σ, X σ → σ.arrays 1 196 = u
  chain : ∀ σ, X σ → RowsTable d 12 (cv (latC s x (scl K j)))
    (lev (latC s x (scl K j)) (2 * scl K j)) σ
  top : ∀ σ, X σ → σ.arrays 1 100 = lev (latC s x (scl K j)) (2 * scl K j)
  vars : ∀ k, PrepVar k → VarStable X k
  arrays : ∀ b, b = 9 ∨ b = 11 ∨ b = 52 ∨ b = 56 → ArrayStable X b

def prepCost (d r : ℕ) := 1000 + d * 300 + displacementCost d (3 * c1B d * r) + countCost d

def PrepDone (s : Fin d → Equiv.Perm (Fin n)) (K j : ℕ) (x y : Fin n) (X : State → Prop)
    (σ : State) : Prop :=
  ((X σ ∧ Slot d 56 (cfC s x (scl K j) y) σ) ∧
    σ.arrays 1 191 = lev (latC s x (scl K j)) (scl K (jOf s K y))) ∧
    σ.arrays 1 192 = ((c0B d * scl K (jOf s K y) : ℕ) : ℤ)

theorem triple_prep {g : ℕ → Fin n} {m u : ℕ} (hf : PrepInput s K j x g m u Q base X)
    (hb : Sizes d n Q base) (hq : LatticeBounds d (scl K j) Q) (hj : j ≤ K)
    (hx : x ∈ cent s K j) (hu : u < m) (hm : m ≤ n) (hy : g u ∈ earlierCenters s K j x)
    (hdR : d * (3 * c1B d * scl K j) ≤ Q) :
    Triple Q base prepCommand X (PrepDone s K j x (g u) X) (prepCost d (scl K j)) := by
  classical
  let Λ := latC s x (scl K j)
  have hr1 : 1 ≤ (scl K j) := one_le_scl K j
  obtain ⟨hsc1, hsc2⟩ := earlier_scale hj hx hy
  have hdQ := hq.dim
  have hKQ := hq.radius
  have hnQ : 2 * n + 2 ≤ Q := by have := hb.q; omega
  have hcK : 3 * c1B d * (scl K j) ≤ kRho d * (scl K j) :=
    Nat.mul_le_mul_right _ (by unfold kRho; omega)
  have h0K : c0B d * (2 * (scl K j)) ≤ kRho d * (scl K j) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (c0B d) 2]
    exact Nat.mul_le_mul_right _ (by unfold kRho; omega)
  let X1 := fun σ => X σ ∧ σ.arrays 1 121 = ((g u).1 : ℤ)
  have a1 : Triple Q base (.assign 121 (.get 59 (2 * .var 196))) X X1 100 := by
    refine (Triple.assign fun σ h => ⟨hf.vars 121 (by unfold PrepVar; omega) σ _ h, ?_⟩).mono
      (fun _ h => h) (fun _ h => h) (by simp [Expression.length])
    rw [write_var_self, Term.val_get_nat 59 (Term.val_mul_nat (Term.val_ofNat 2)
      (Term.val_var_nat (hf.index σ h)) (by omega)) (by omega)]
    exact (hf.table σ h u hu).1
  let X2 := fun σ => X1 σ ∧ σ.arrays 1 124 = ((scl K (jOf s K (g u))) : ℤ)
  have a2 : Triple Q base (.assign 124 (.get 59 (2 * .var 196 + 1))) X1 X2 100 := by
    refine (Triple.assign fun σ h => ⟨⟨hf.vars 124 (by unfold PrepVar; omega) σ _ h.1,
      (write_var_ne (by decide) _).trans h.2⟩, ?_⟩).mono (fun _ h => h) (fun _ h => h)
      (by simp [Expression.length])
    rw [write_var_self, Term.val_get_nat 59 (Term.val_add_nat (Term.val_mul_nat
      (Term.val_ofNat 2) (Term.val_var_nat (hf.index σ h.1)) (by omega)) (Term.val_ofNat 1)
      (by omega)) (by omega)]
    exact (hf.table σ h.1 u hu).2
  let X3 := fun σ => X2 σ ∧ σ.arrays 1 90 = ((3 * c1B d * (scl K j) : ℕ) : ℤ)
  have a3 : Triple Q base (.assign 90 (3 * .var 34 * .var 40)) X2 X3 100 := by
    refine (Triple.assign fun σ h => ⟨⟨⟨hf.vars 90 (by unfold PrepVar; omega) σ _ h.1.1,
      (write_var_ne (by decide) _).trans h.1.2⟩, (write_var_ne (by decide) _).trans h.2⟩,
      ?_⟩).mono (fun _ h => h) (fun _ h => h) (by simp [Expression.length])
    rw [write_var_self]
    exact Term.val_mul_nat (Term.val_mul_nat (Term.val_ofNat 3) (Term.val_var_nat
      (hf.c1 σ h.1.1)) (by have := Nat.le_mul_of_pos_right (3 * c1B d) hr1; omega))
      (Term.val_var_nat (hf.scale σ h.1.1)) (by omega)
  have v3 : ∀ k, PrepVar k → k ≠ 121 → k ≠ 124 → k ≠ 90 → VarStable X3 k :=
    fun k hk h1 h2 h3 σ v h => ⟨⟨⟨hf.vars k hk σ v h.1.1.1,
      (write_var_ne (Ne.symm h1) _).trans h.1.1.2⟩, (write_var_ne (Ne.symm h2) _).trans h.1.2⟩,
      (write_var_ne (Ne.symm h3) _).trans h.2⟩
  have a3s : ∀ b, b = 9 ∨ b = 11 ∨ b = 52 ∨ b = 56 → ArrayStable X3 b :=
    fun b hb' σ i v h => ⟨⟨⟨hf.arrays b hb' σ i v h.1.1.1, arrayStable_var _ _ _ σ i v h.1.1.2⟩,
      arrayStable_var _ _ _ σ i v h.1.2⟩, arrayStable_var _ _ _ σ i v h.2⟩
  have hcount : (2 * (3 * c1B d * (scl K j)) + 1) ^ d ≤ Q :=
    (Nat.pow_le_pow_left (by omega) d).trans hq.count
  have bs := triple_boxSize (Q := Q) (base := base) (F := X3) (R := 3 * c1B d * (scl K j))
    (v3 95 (by unfold PrepVar; omega) (by decide) (by decide) (by decide))
    (v3 99 (by unfold PrepVar; omega) (by decide) (by decide) (by decide))
    (fun σ h => hf.dim σ h.1.1.1) (fun σ h => h.2) (by omega) hcount
  let X4 := fun σ => X3 σ ∧ σ.arrays 1 95 = ((2 * (3 * c1B d * (scl K j)) + 1) ^ d : ℕ)
  have v4 : ∀ k, PrepVar k → k ≠ 121 → k ≠ 124 → k ≠ 90 → k ≠ 95 → VarStable X4 k :=
    fun k hk h1 h2 h3 h4 => (v3 k hk h1 h2 h3).and (varStable_var h4 _)
  have a4s : ∀ b, b = 9 ∨ b = 11 ∨ b = 52 ∨ b = 56 → ArrayStable X4 b :=
    fun b hb' => (a3s b hb').and (arrayStable_var _ _ _)
  have di : DisplacementInput s x (g u) (3 * c1B d * (scl K j)) X4 :=
    { v70 := v4 70 (by unfold PrepVar; omega) (by decide) (by decide) (by decide) (by decide)
      v71 := v4 71 (by unfold PrepVar; omega) (by decide) (by decide) (by decide) (by decide)
      v72 := v4 72 (by unfold PrepVar; omega) (by decide) (by decide) (by decide) (by decide)
      v73 := v4 73 (by unfold PrepVar; omega) (by decide) (by decide) (by decide) (by decide)
      v74 := v4 74 (by unfold PrepVar; omega) (by decide) (by decide) (by decide) (by decide)
      v75 := v4 75 (by unfold PrepVar; omega) (by decide) (by decide) (by decide) (by decide)
      v91 := v4 91 (by unfold PrepVar; omega) (by decide) (by decide) (by decide) (by decide)
      v92 := v4 92 (by unfold PrepVar; omega) (by decide) (by decide) (by decide) (by decide)
      v93 := v4 93 (by unfold PrepVar; omega) (by decide) (by decide) (by decide) (by decide)
      v94 := v4 94 (by unfold PrepVar; omega) (by decide) (by decide) (by decide) (by decide)
      a9 := a4s 9 (by omega)
      a11 := a4s 11 (by omega)
      base := fun σ h => hf.input σ h.1.1.1.1
      center := fun σ h => hf.center σ h.1.1.1.1
      point := fun σ h => h.1.1.1.2
      radius := fun σ h => h.1.2
      size := fun σ h => h.2
      vars := fun k hk => v4 k (by unfold PrepVar; omega) (by omega) (by omega) (by omega)
        (by omega) }
  obtain ⟨hpr, p, hp1, hp2⟩ := mem_earlierCenters.1 hy
  have dp := triple_displacement (ry := (scl K (jOf s K (g u)))) di hb hq.four (by omega) hdR
    (cent_spec hx).1 hr1 hsc2 ⟨p, mem_inter.2 ⟨hp2, hp1⟩⟩
  let X5 := fun σ => X4 σ ∧ Slot d 9 (cfC s x (scl K j) (g u)) σ
  have cp := triple_copy (Q := Q) (base := base) (F := X5) (a := 9) (b := 56)
    (w := cfC s x (scl K j) (g u))
    ((v4 70 (by unfold PrepVar; omega) (by decide) (by decide) (by decide)
      (by decide)).and (varStable_slot _ _ _)) ((a4s 56 (by omega)).and
      (arrayStable_slot (by decide) _)) (fun σ h => hf.dim σ h.1.1.1.1.1) (fun σ h => h.2)
      (by omega)
  let X6 := fun σ => X5 σ ∧ Slot d 56 (cfC s x (scl K j) (g u)) σ
  have ci : CountInput Λ (2 * (scl K j)) (lev Λ (2 * (scl K j))) (scl K (jOf s K (g u))) Q base
      X6 :=
    ⟨fun σ h => hf.dim σ h.1.1.1.1.1.1, fun σ h => hf.chain σ h.1.1.1.1.1.1,
      fun σ h => hf.top σ h.1.1.1.1.1.1, fun σ h => h.1.1.1.1.2,
      fun k hk => ((v4 k (by unfold PrepVar; omega) (by omega) (by omega) (by omega)
        (by omega)).and (varStable_slot _ _ _)).and (varStable_slot _ _ _),
      ((a4s 52 (by omega)).and (arrayStable_slot (by decide) _)).and
        (arrayStable_slot (by decide) _)⟩
  have lc := triple_levelCount ci le_rfl (lev_mono Λ hsc2) hdQ (fun i hi t => by
    obtain ⟨-, hcl⟩ := out_of_lt_lev Λ hi
    have := (natAbs_le_nrm (cv Λ i) t).trans hcl
    rw [Int.abs_eq_natAbs]
    have : 2 * (scl K j) ≤ Q := by
      have := twice_le_orbitMap d (scl K j)
      omega
    exact_mod_cast (show (cv Λ i t).natAbs ≤ Q by omega))
  let X7 := fun σ => X6 σ ∧ σ.arrays 1 191 = lev Λ (scl K (jOf s K (g u)))
  have a8 : Triple Q base (.assign 192 (.var 33 * .var 124)) X7 (PrepDone s K j x (g u) X) 100 := by
    refine (Triple.assign fun σ h => ⟨⟨⟨hf.vars 192 (by unfold PrepVar; omega) σ _
      h.1.1.1.1.1.1.1, ?_⟩, (write_var_ne (by decide) _).trans h.2⟩, ?_⟩).mono
      (fun _ h => h) (fun _ h => h) (by simp [Expression.length])
    · exact varStable_slot _ _ _ σ _ h.1.2
    · rw [write_var_self]
      exact Term.val_mul_nat (Term.val_var_nat (hf.c0 σ h.1.1.1.1.1.1.1))
        (Term.val_var_nat h.1.1.1.1.1.2) (by
          have : c0B d * (scl K (jOf s K (g u))) ≤ c0B d * (2 * (scl K j)) :=
            Nat.mul_le_mul_left _ hsc2
          omega)
  refine (a1.seq (a2.seq (a3.seq (bs.seq (dp.seq (cp.seq (lc.seq a8))))))).mono (fun _ h => h)
    (fun _ h => h) ?_
  simp only [prepCost]
  omega

end B0180.Ram
