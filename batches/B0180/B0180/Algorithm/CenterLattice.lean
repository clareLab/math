module

public import B0180.Algorithm.HeightLoop

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

variable {d n Q base r : ℕ} [NeZero d] {s : Fin d → Equiv.Perm (Fin n)}
variable {x : Fin n} {F : State → Prop}

structure CenterInput (s : Fin d → Equiv.Perm (Fin n)) (x : Fin n) (r : ℕ) (F : State → Prop) :
    Prop where
  base : ∀ σ, F σ → BaseFrame s σ
  center : ∀ σ, F σ → σ.arrays 1 50 = (x.1 : ℤ)
  radius : ∀ σ, F σ → σ.arrays 1 40 = r
  vars : ∀ k, 51 ≤ k → k ≤ 100 → VarStable F k
  arrays : ∀ a, 9 ≤ a → a ≤ 17 → ArrayStable F a

def prepareChain : Command := .seq (.assign 90 (2 * .var 40)) boxSizeCommand

def centerChain : Command := .seq prepareChain chainCommand

def latticeCommand : Command :=
  .seq (.seq centerChain (.seq (.assign 87 (.var 40)) radiusCommand))
    (.seq (.assign 100 (.var 80)) heightsCommand)

def ChainData (F : State → Prop) (Λ : AddSubgroup (Fin d → ℤ)) (l : ℕ) (σ : State) : Prop :=
  (F σ ∧ Tables Λ l σ) ∧ σ.arrays 1 80 = l

def centerChainCost (d r : ℕ) :=
  300 + d * 200 + d * (100 + chainLevelCost d (2 * r))

def latticeCost (d r : ℕ) :=
  centerChainCost d r + (100 + d * (350 + d * 450)) + (20 + heightsCost d (kRho d * r))

structure LatticeBounds (d r Q : ℕ) : Prop where
  four : 4 ≤ Q
  dim : d * d + d < Q
  radius : 2 * (kRho d * r) + 1 ≤ Q
  count : (2 * (kRho d * r) + 1) ^ d ≤ Q
  elim : 2 * (elimBound (kRho d * r) d * elimBound (kRho d * r) d) ≤ Q

theorem triple_centerChain (hf : CenterInput s x r F) (hb : Sizes d n Q base)
    (hx : DefectFree s x (aB d * r)) (hq : LatticeBounds d r Q) :
    Triple Q base centerChain F
      (ChainData F (latC s x r) (lev (latC s x r) (2 * r))) (centerChainCost d r) := by
  have hr := twice_le_orbitMap d r
  have hrad := hq.radius
  let G := fun σ => F σ ∧ σ.arrays 1 90 = ((2 * r : ℕ) : ℤ)
  let K := fun σ => G σ ∧ σ.arrays 1 95 = ((2 * (2 * r) + 1) ^ d : ℕ)
  have init : Triple Q base (.assign 90 (2 * .var 40)) F G 100 := by
    refine (Triple.assign fun σ h => ?_).mono (fun _ h => h) (fun _ h => h)
      (by simp [Expression.length])
    refine ⟨hf.vars 90 (by decide) (by decide) σ _ h, ?_⟩
    rw [write_var_self]
    exact Term.val_mul_nat (Term.val_ofNat 2) (Term.val_var_nat (hf.radius σ h)) (by omega)
  have size := triple_boxSize (F := G)
    ((hf.vars 95 (by decide) (by decide)).and (varStable_var (by decide) _))
    ((hf.vars 99 (by decide) (by decide)).and (varStable_var (by decide) _))
    (fun σ h => val_inputDim (hf.base σ h.1).1 hb) (fun _ h => h.2) (by omega)
    ((Nat.pow_le_pow_left (by omega) _).trans hq.count)
  have outer : ChainOuter s x (2 * r) K :=
    ⟨fun σ h => hf.base σ h.1.1, fun σ h => hf.center σ h.1.1, fun _ h => h.1.2,
      fun _ h => h.2, fun k h1 h2 h3 h4 =>
        ((hf.vars k h1 (by omega)).and (varStable_var h3 _)).and (varStable_var h4 _),
      fun j h1 h2 => ((hf.arrays j h1 (by omega)).and (arrayStable_var _ _ _)).and
        (arrayStable_var _ _ _)⟩
  have he := elimBound_mono_radius hr d
  have chain := triple_chain outer hb hq.four (by omega) (mem_latC_box hx hr) hq.dim
    ((Nat.mul_le_mul_left 2 (Nat.mul_le_mul he he)).trans hq.elim)
  refine ((init.seq size).seq chain).mono (fun _ h => h) (fun σ h => ?_)
    (by unfold centerChainCost; omega)
  obtain ⟨l, rfl, -, f, hc, ht⟩ := h
  exact ⟨⟨hc.1.1.1, ht⟩, hc.2.1⟩

def LatticeData (s : Fin d → Equiv.Perm (Fin n)) (x : Fin n) (r : ℕ) (F : State → Prop)
    (σ : State) : Prop :=
  let M := latC s x r
  let l := lev M (2 * r)
  HeightState (fun τ => (F τ ∧ τ.arrays 1 88 = lev M r) ∧ τ.arrays 1 100 = l) M l l σ

theorem triple_lattice (hf : CenterInput s x r F) (hb : Sizes d n Q base)
    (hx : DefectFree s x (aB d * r)) (hq : LatticeBounds d r Q) :
    Triple Q base latticeCommand F (LatticeData s x r F) (latticeCost d r) := by
  let M := latC s x r
  let l := lev M (2 * r)
  let G := fun σ => ChainData F M l σ ∧ σ.arrays 1 87 = r
  have gv : ∀ k, 51 ≤ k → k ≤ 100 → k ≠ 80 → k ≠ 87 → VarStable G k :=
    fun k h1 h2 h3 h4 => (((hf.vars k h1 h2).and (varStable_tables _ _ _)).and
      (varStable_var h3 _)).and (varStable_var h4 _)
  have ga : ArrayStable G 10 :=
    (((hf.arrays 10 (by decide) (by decide)).and (arrayStable_tables _ _ (by decide)
      (by decide) (by decide))).and (arrayStable_var _ _ _)).and (arrayStable_var _ _ _)
  have init : Triple Q base (.assign 87 (.var 40)) (ChainData F M l) G 20 := by
    refine (Triple.assign fun σ h => ?_).mono (fun _ h => h) (fun _ h => h)
      (by simp [Expression.length])
    exact ⟨⟨⟨hf.vars 87 (by decide) (by decide) σ _ h.1.1, varStable_tables _ _ _ σ _ h.1.2⟩,
      (write_var_ne (by decide) _).trans h.2⟩, (write_var_self _ _ _).trans (hf.radius σ h.1.1)⟩
  have rad := triple_radius (Λ := M) (R := 2 * r) (r := r)
    (by apply gv <;> decide) (by apply gv <;> decide) (by apply gv <;> decide)
    (by apply gv <;> decide) (by apply gv <;> decide) ga
    (fun σ h => val_inputDim (hf.base σ h.1.1.1).1 hb) (fun _ h => h.1.2)
    (fun _ h => h.2) (fun _ h => h.1.1.2.1) (by omega)
    (by have := hq.radius; have := twice_le_orbitMap d r; omega) hq.dim
  let K := fun σ => (F σ ∧ σ.arrays 1 88 = lev M r) ∧ σ.arrays 1 100 = l
  have outer : HeightOuter s x K :=
    ⟨fun σ h => hf.base σ h.1.1, fun σ h => hf.center σ h.1.1,
      fun k h1 h2 _ h4 => ((hf.vars k h1 (by omega)).and (varStable_var h4 _)).and
        (varStable_var (by omega) _),
      fun j h1 h2 _ => ((hf.arrays j h1 h2).and (arrayStable_var _ _ _)).and
        (arrayStable_var _ _ _)⟩
  have save : Triple Q base (.assign 100 (.var 80))
      (fun σ => G σ ∧ σ.arrays 1 88 = lev M r) (ChainData K M l) 20 := by
    refine (Triple.assign fun σ h => ?_).mono (fun _ h => h) (fun _ h => h)
      (by simp [Expression.length])
    have h' := gv 100 (by decide) (by decide) (by decide) (by decide) σ
      ((Term.var 80).val Q base σ) h.1
    exact ⟨⟨⟨⟨h'.1.1.1, (write_var_ne (by decide) _).trans h.2⟩,
      (write_var_self _ _ _).trans h.1.1.2⟩, h'.1.1.2⟩, h'.1.2⟩
  have heights := triple_heights outer hb hx hq.four hq.dim hq.radius hq.count hq.elim
  have h1 := (triple_centerChain hf hb hx hq).seq (init.seq rad)
  refine (h1.seq (save.seq heights)).mono (fun _ h => h) (fun _ h => h) ?_
  unfold latticeCost
  have := Nat.mul_le_mul_right (350 + d * 450) (lev_le_d M (2 * r))
  omega

end B0180.Ram
