module

public import B0180.Algorithm.ChainLevel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open B0041.Statements Finset

variable {d n Q base : ℕ} [NeZero d] {s : Fin d → Equiv.Perm (Fin n)}

def chainLevel : Command :=
  .seq (scanCommand chainTest) (.cond (.var 91) levelStore (.assign 89 0))

def chainCommand : Command :=
  .seq (.seq (.assign 80 0) (.assign 89 1)) (.loop 86 inputDim (.cond (.var 89) chainLevel .skip))

def chainLevelCost (d R : ℕ) : ℕ :=
  1200 + d * (2000 + 300 * d) + (2 * R + 1) ^ d * (1800 + d * (4400 + R * 500 + 300 * d))

def StoppedFrame (K : State → Prop) (Λ : AddSubgroup (Fin d → ℤ)) (i : ℕ) (σ : State) : Prop :=
  Core K i 0 σ ∧ Tables Λ i σ

theorem testSafe_chainTest : TestSafe chainTest := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem scanFrame_level {x : Fin n} {R : ℕ} {K : State → Prop} (hK : ChainOuter s x R K)
    (Λ : AddSubgroup (Fin d → ℤ)) (i : ℕ) : ScanFrame (LevelFrame K Λ i) := by
  have hv : ∀ k, 51 ≤ k → k ≤ 96 → k ≠ 90 → k ≠ 95 → k ≠ 80 → k ≠ 89 →
      VarStable (LevelFrame K Λ i) k := fun k h1 h2 h3 h4 h5 h6 σ v h =>
    ⟨varStable_core hK i 1 h1 h2 h3 h4 h5 h6 σ v h.1, varStable_tables Λ i k σ v h.2⟩
  have ha : ∀ j, 9 ≤ j → j ≤ 11 → ArrayStable (LevelFrame K Λ i) j := fun j h1 h2 σ i' v h =>
    ⟨arrayStable_core hK i 1 h1 (by omega) σ i' v h.1,
      arrayStable_tables Λ i (by omega) (by omega) (by omega) σ i' v h.2⟩
  exact ⟨hv 70 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hv 71 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hv 72 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hv 73 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hv 74 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hv 75 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hv 91 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hv 92 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hv 93 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hv 94 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    ha 9 (by decide) (by decide), ha 11 (by decide) (by decide)⟩

theorem triple_chainLevel {x : Fin n} {R : ℕ} {K : State → Prop} (hK : ChainOuter s x R K)
    {Λ : AddSubgroup (Fin d → ℤ)} {i : ℕ} (hb : Sizes d n Q base) (h4 : 4 ≤ Q)
    (hRQ : 2 * R + 1 ≤ Q) (hmem : ∀ w ∈ box R, (w ∈ Λ ↔ orbitMap s x w = x)) (hid : i < d)
    (hout : ∀ m < i, Out Λ (Wc Λ m) ∧ cl Λ m ≤ R) (hdQ : d * d + d < Q)
    (hBQ : 2 * (elimBound R d * elimBound R d) ≤ Q) :
    Triple Q base chainLevel (LevelFrame K Λ i)
      (fun σ => (LevelFrame K Λ (i + 1) σ ∧ Out Λ (Wc Λ i) ∧ cl Λ i ≤ R) ∨
        (StoppedFrame K Λ i σ ∧ ¬ (Out Λ (Wc Λ i) ∧ cl Λ i ≤ R))) (chainLevelCost d R) := by
  have hdd : d < Q := by nlinarith
  have hBi : elimBound R i ≤ elimBound R d := elimBound_mono R hid.le
  have hBQi : 2 * (elimBound R i * elimBound R i) ≤ Q := by
    have := Nat.mul_le_mul hBi hBi
    omega
  have hv : ∀ m < i, nrm (cv Λ m) ≤ R := fun m hm => (hout m hm).2
  have hout' : ∀ m < i, Out Λ (Wc Λ m) := fun m hm => (hout m hm).1
  have hscan := triple_scan (F := LevelFrame K Λ i) (P := ChainCand Λ i) (R := R)
    (T := 1000 + d * (3000 + R * 500 + 300 * d)) (test := chainTest) (Q := Q) (base := base)
    (scanFrame_level hK Λ i) (fun σ h => val_inputDim (hK.base σ h.1.1).1 hb)
    (fun σ h => hK.radius σ h.1.1) (fun σ h => hK.size σ h.1.1)
    (fun w hw => triple_chainTest (chainFrame_level hK Λ i) hb h4 (by omega) hmem hid.le hv
      hdQ hBQi hw) testSafe_chainTest hRQ hdd
  have hstop : Triple Q base (.assign 89 0)
      (fun σ => (LevelFrame K Λ i σ ∧ σ.arrays 1 91 = 0 ∧ ∀ w ∈ box R, ¬ ChainCand Λ i w))
      (fun σ => (LevelFrame K Λ (i + 1) σ ∧ Out Λ (Wc Λ i) ∧ cl Λ i ≤ R) ∨
        (StoppedFrame K Λ i σ ∧ ¬ (Out Λ (Wc Λ i) ∧ cl Λ i ≤ R))) 8 := by
    refine (Triple.assign fun σ h => ?_).mono (fun _ h => h) (fun _ h => h)
      (by simp [Expression.length])
    refine Or.inr ⟨⟨⟨hK.vars 89 (by decide) (by decide) (by decide) (by decide) σ _ h.1.1.1,
      (write_var_ne (by decide) _).trans h.1.1.2.1, ?_⟩, varStable_tables Λ i 89 σ _ h.1.2⟩,
      not_found hout' h.2.2⟩
    rw [write_var_self, Term.val_ofNat, Nat.cast_zero]
  have hfound : ∀ j₀ : ℕ, Triple Q base levelStore
      (fun σ => LevelFrame K Λ i σ ∧ σ.arrays 1 91 = 1 ∧ σ.arrays 1 92 = j₀ ∧
        j₀ < (2 * R + 1) ^ d ∧ ChainCand Λ i (boxVec R j₀) ∧
        minNormLex (ChainCand Λ i) = boxVec R j₀)
      (fun σ => (LevelFrame K Λ (i + 1) σ ∧ Out Λ (Wc Λ i) ∧ cl Λ i ≤ R) ∨
        (StoppedFrame K Λ i σ ∧ ¬ (Out Λ (Wc Λ i) ∧ cl Λ i ≤ R)))
      (1000 + d * (2000 + 300 * d)) := by
    intro j₀ σ h
    obtain ⟨hL, -, h92, -, hc, hmin⟩ := h
    obtain ⟨ho, hcv, hcl⟩ := cv_of_found hout' (boxVec_mem R j₀) hc hmin
    have hcl' : ∀ m ≤ i, nrm (cv Λ m) ≤ R := fun m hm => by
      rcases Nat.lt_or_eq_of_le hm with hm | hm
      · exact hv m hm
      · rw [hm]
        exact hcl
    obtain ⟨h1, h2⟩ := triple_levelStore hK hb hid hcv hcl' hRQ hdQ hBQi σ ⟨hL, h92⟩
    exact ⟨Or.inl ⟨h1, ho, hcl⟩, h2⟩
  have hcond : Triple Q base (.cond (.var 91) levelStore (.assign 89 0))
      (fun σ => LevelFrame K Λ i σ ∧ ScanResult (ChainCand Λ i) R (σ.arrays 1 91)
        (σ.arrays 1 92) (σ.arrays 1 93))
      (fun σ => (LevelFrame K Λ (i + 1) σ ∧ Out Λ (Wc Λ i) ∧ cl Λ i ≤ R) ∨
        (StoppedFrame K Λ i σ ∧ ¬ (Out Λ (Wc Λ i) ∧ cl Λ i ≤ R)))
      (1100 + d * (2000 + 300 * d)) := by
    refine Triple.split (P₁ := fun σ => LevelFrame K Λ i σ ∧ σ.arrays 1 91 = 0 ∧
        ∀ w ∈ box R, ¬ ChainCand Λ i w)
      (P₂ := fun σ => ∃ j₀ : ℕ, LevelFrame K Λ i σ ∧ σ.arrays 1 91 = 1 ∧ σ.arrays 1 92 = j₀ ∧
        j₀ < (2 * R + 1) ^ d ∧ ChainCand Λ i (boxVec R j₀) ∧
        minNormLex (ChainCand Λ i) = boxVec R j₀) (fun σ h => ?_) ?_ ?_
    · rcases h.2 with ⟨h0, hn⟩ | ⟨h1, j₀, hj₀, hb', hc, -, hmin⟩
      · exact Or.inl ⟨h.1, h0, hn⟩
      · exact Or.inr ⟨j₀, h.1, h1, hb', hj₀, hc, hmin⟩
    · exact (Triple.cond_false (fun σ h => h.2.1) hstop).mono (fun _ h => h) (fun _ h => h)
        (by simp [Expression.length]; nlinarith)
    · refine Triple.exists_pre fun j₀ => (Triple.cond_true (fun σ h => ?_) (hfound j₀)).mono
        (fun _ h => h) (fun _ h => h) (by simp [Expression.length]; omega)
      rw [Term.val_var, h.2.1]
      exact one_ne_zero
  refine (hscan.seq hcond).mono (fun _ h => h) (fun _ h => h) ?_
  unfold chainLevelCost
  nlinarith

def ChainInv (K : State → Prop) (Λ : AddSubgroup (Fin d → ℤ)) (R u : ℕ) (σ : State) : Prop :=
  ∃ i ≤ u, (∀ m < i, Out Λ (Wc Λ m) ∧ cl Λ m ≤ R) ∧
    ((LevelFrame K Λ i σ ∧ i = u) ∨ (StoppedFrame K Λ i σ ∧ ¬ (Out Λ (Wc Λ i) ∧ cl Λ i ≤ R)))

theorem ChainInv.write86 {x : Fin n} {R : ℕ} {K : State → Prop} (hK : ChainOuter s x R K)
    {Λ : AddSubgroup (Fin d → ℤ)} {u : ℕ} {σ : State} (h : ChainInv K Λ R u σ) (v : ℤ) :
    ChainInv K Λ R u (σ.write 1 86 v) := by
  obtain ⟨i, hi, hout, hc⟩ := h
  refine ⟨i, hi, hout, ?_⟩
  rcases hc with ⟨hL, he⟩ | ⟨hS, hn⟩
  · exact Or.inl ⟨⟨varStable_core hK i 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) σ v hL.1, varStable_tables Λ i 86 σ v hL.2⟩, he⟩
  · exact Or.inr ⟨⟨varStable_core hK i 0 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) σ v hS.1, varStable_tables Λ i 86 σ v hS.2⟩, hn⟩

theorem ChainInv.baseFrame {x : Fin n} {R : ℕ} {K : State → Prop} (hK : ChainOuter s x R K)
    {Λ : AddSubgroup (Fin d → ℤ)} {u : ℕ} {σ : State} (h : ChainInv K Λ R u σ) :
    BaseFrame s σ := by
  obtain ⟨i, -, -, hc⟩ := h
  rcases hc with ⟨hL, -⟩ | ⟨hS, -⟩
  · exact hK.base σ hL.1.1
  · exact hK.base σ hS.1.1

theorem triple_chainStep {x : Fin n} {R : ℕ} {K : State → Prop} (hK : ChainOuter s x R K)
    {Λ : AddSubgroup (Fin d → ℤ)} {u : ℕ} (hb : Sizes d n Q base) (h4 : 4 ≤ Q)
    (hRQ : 2 * R + 1 ≤ Q) (hmem : ∀ w ∈ box R, (w ∈ Λ ↔ orbitMap s x w = x)) (hu : u < d)
    (hdQ : d * d + d < Q) (hBQ : 2 * (elimBound R d * elimBound R d) ≤ Q) :
    Triple Q base (.cond (.var 89) chainLevel .skip)
      (fun σ => ∃ τ, ChainInv K Λ R u τ ∧ σ = τ.write 1 86 u) (ChainInv K Λ R (u + 1))
      (chainLevelCost d R + 10) := by
  refine Triple.split (P₁ := fun σ => ∃ i, (∀ m < i, Out Λ (Wc Λ m) ∧ cl Λ m ≤ R) ∧
      LevelFrame K Λ i σ ∧ i = u)
    (P₂ := fun σ => ∃ i, i ≤ u ∧ (∀ m < i, Out Λ (Wc Λ m) ∧ cl Λ m ≤ R) ∧
      StoppedFrame K Λ i σ ∧ ¬ (Out Λ (Wc Λ i) ∧ cl Λ i ≤ R)) (fun σ h => ?_) ?_ ?_
  · obtain ⟨τ, hτ, rfl⟩ := h
    obtain ⟨i, hi, hout, hc⟩ := hτ.write86 hK (u : ℤ)
    rcases hc with ⟨hL, he⟩ | ⟨hS, hn⟩
    · exact Or.inl ⟨i, hout, hL, he⟩
    · exact Or.inr ⟨i, hi, hout, hS, hn⟩
  · refine Triple.exists_pre fun i => fun σ h => ?_
    obtain ⟨hout, hL, he⟩ := h
    have hc : (Term.var 89).val Q base σ ≠ 0 := by
      rw [Term.val_var, hL.1.2.2]
      exact one_ne_zero
    rw [Command.exec_cond, Command.cost_cond, ite_eq_left hc, ite_eq_left hc]
    obtain ⟨hpost, hcost⟩ := triple_chainLevel hK hb h4 hRQ hmem (he ▸ hu) hout hdQ hBQ σ hL
    refine ⟨?_, by simp only [Term.toExpression_var, Expression.length]; omega⟩
    rcases hpost with ⟨hL', ho, hcl⟩ | ⟨hS, hn⟩
    · refine ⟨i + 1, by omega, fun m hm => ?_, Or.inl ⟨hL', by omega⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | hm
      · exact hout m hm
      · rw [hm]
        exact ⟨ho, hcl⟩
    · exact ⟨i, by omega, hout, Or.inr ⟨hS, hn⟩⟩
  · refine Triple.exists_pre fun i => fun σ h => ?_
    obtain ⟨hi, hout, hS, hn⟩ := h
    have hc : (Term.var 89).val Q base σ = 0 := by
      rw [Term.val_var, hS.1.2.2]
    rw [Command.exec_cond, Command.cost_cond, ite_eq_right (not_not.2 hc),
      ite_eq_right (not_not.2 hc)]
    exact ⟨⟨i, by omega, hout, Or.inr ⟨hS, hn⟩⟩, by
      simp only [Command.cost, Term.toExpression_var, Expression.length]
      omega⟩

theorem triple_chain {x : Fin n} {R : ℕ} {K : State → Prop} (hK : ChainOuter s x R K)
    {Λ : AddSubgroup (Fin d → ℤ)} (hb : Sizes d n Q base) (h4 : 4 ≤ Q)
    (hRQ : 2 * R + 1 ≤ Q) (hmem : ∀ w ∈ box R, (w ∈ Λ ↔ orbitMap s x w = x))
    (hdQ : d * d + d < Q) (hBQ : 2 * (elimBound R d * elimBound R d) ≤ Q) :
    Triple Q base chainCommand K
      (fun σ => ∃ L, lev Λ R = L ∧ (∀ m < L, Out Λ (Wc Λ m) ∧ cl Λ m ≤ R) ∧
        ∃ f : ℤ, Core K L f σ ∧ Tables Λ L σ)
      (100 + d * (100 + chainLevelCost d R)) := by
  have h1 : Triple Q base (.seq (.assign 80 0) (.assign 89 1)) K (ChainInv K Λ R 0) 20 := by
    intro σ hσ
    refine ⟨⟨0, le_rfl, fun m hm => absurd hm (Nat.not_lt_zero m), Or.inl ⟨⟨⟨hK.vars 89
      (by decide) (by decide) (by decide) (by decide) _ _ (hK.vars 80 (by decide) (by decide)
        (by decide) (by decide) σ _ hσ), ?_, ?_⟩, fun m hm => absurd hm (Nat.not_lt_zero m),
      fun m hm => absurd hm (Nat.not_lt_zero m), fun m hm => absurd hm (Nat.not_lt_zero m)⟩,
      rfl⟩⟩, by simp [Command.cost, Expression.length]⟩
    · simp only [Command.exec_seq, Command.exec_assign]
      rw [write_var_ne (by decide), write_var_self, Term.val_ofNat]
    · simp only [Command.exec_seq, Command.exec_assign]
      rw [write_var_self, Term.val_ofNat, Nat.cast_one]
  have h2 := Triple.loop (Q := Q) (base := base) (k := 86) (e := inputDim) (N := d)
    (b := .cond (.var 89) chainLevel .skip) (T := chainLevelCost d R + 10)
    (P := ChainInv K Λ R 0) (I := ChainInv K Λ R)
    (fun σ h => by rw [val_inputDim (ChainInv.baseFrame hK h).1 hb, Int.toNat_natCast])
    (fun σ h => h)
    fun u hu => triple_chainStep hK hb h4 hRQ hmem hu hdQ hBQ
  refine (h1.seq h2).mono (fun _ h => h) (fun σ h => ?_) ?_
  · obtain ⟨i, hi, hout, hc⟩ := h
    rcases hc with ⟨hL, he⟩ | ⟨hS, hn⟩
    · refine ⟨i, lev_eq_of hout fun h' => absurd (lt_d_of_out Λ h'.1) (by omega), hout, 1,
        hL.1, hL.2⟩
    · exact ⟨i, lev_eq_of hout hn, hout, 0, hS.1, hS.2⟩
  · have := Nat.mul_le_mul_left d (show 47 + (chainLevelCost d R + 10) ≤
      100 + chainLevelCost d R by omega)
    simp only [inputDim, Term.toExpression_input, Term.toExpression_ofNat, Expression.length,
      length_systemCell]
    omega

end B0180.Ram
