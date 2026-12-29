module

public import B0180.Algorithm.Descent

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open Finset

variable {d Q base : ℕ} [NeZero d] {Λ : AddSubgroup (Fin d → ℤ)}

def upperStep : Command :=
  .seq (.assign 155 (.var 191 - .var 197))
    (.seq levelSetup (.seq (levelPass 51) (.seq (.assign 152 (.var 153)) (.assign 153 (.var 150)))))

def upperPhase : Command :=
  .seq (.seq (.assign 152 0) (.assign 153 (.var 150))) (.loop 197 (.var 191 - .var 140) upperStep)

def UpperVar (k : ℕ) : Prop :=
  k = 70 ∨ (72 ≤ k ∧ k ≤ 73) ∨ (101 ≤ k ∧ k ≤ 103) ∨ k = 106 ∨ (109 ≤ k ∧ k ≤ 111) ∨
    (116 ≤ k ∧ k ≤ 117) ∨ k = 150 ∨ (152 ≤ k ∧ k ≤ 153) ∨ (155 ≤ k ∧ k ≤ 162) ∨
    (164 ≤ k ∧ k ≤ 165) ∨ k = 170 ∨ k = 197

structure UpperFrame (Λ : AddSubgroup (Fin d → ℤ)) (l b R B K : ℕ) (Q base : ℕ)
    (G : State → Prop) : Prop where
  level : LevelInput Λ B (lev Λ R) Q base G
  heights : ∀ σ, G σ → RowsTable d 15 (hv Λ) (lev Λ R) σ
  tables : ∀ σ, G σ → ReductionTables Λ B (lev Λ R + 1) σ
  low : ∀ σ, G σ → σ.arrays 1 140 = l
  high : ∀ σ, G σ → σ.arrays 1 191 = b
  width : ∀ σ, G σ → σ.arrays 1 166 = K
  count : ∀ σ, G σ → σ.arrays 1 167 = qB d
  vars : ∀ k, UpperVar k → VarStable G k
  arrays : ∀ b, b = 41 ∨ b = 51 ∨ (52 ≤ b ∧ b ≤ 55) → ArrayStable G b

structure UpperBounds (Λ : AddSubgroup (Fin d → ℤ)) (l b R B K θ Y H : ℕ) (S : Finset (Cut d))
    (cap : ℕ → ℕ) (Q : ℕ) : Prop where
  sizes : ReductionSizes d B Q
  level : b ≤ lev Λ R
  low : l ≤ b
  rows : ∀ t ≤ b - l, ∀ a ∈ levelSets Λ l K (b - l) S t, nrm a.1 ≤ reductionRadius d B (b - t) ∧
    a.2.2.natAbs ≤ θ ∧ nrm (redS Λ (b - t) a.1) ≤ Y
  chain : ∀ i < lev Λ R, ∀ t : Fin d, |cv Λ i t| ≤ Q
  products : ∀ i < b, sgB d * cl Λ i ≤ Q ∧ tau d * cl Λ i + 1 ≤ Q ∧
    θ + Y + sgB d * cl Λ i ≤ Q ∧ nrm (hv Λ i) ≤ H ∧ ExpandBounds d i K Y H Q
  capacity : (cap (b - l) + 1) * (d + 2) < Q ∧ 3 * cap (b - l) + 3 ≤ Q
  succ : ∀ t, cap (t + 1) = cap t * ((2 * K + 1) * (qB d + 3) + 1)

theorem UpperBounds.cap_mono {l b R B K θ Y H : ℕ} {S : Finset (Cut d)} {cap : ℕ → ℕ}
    (hb : UpperBounds Λ l b R B K θ Y H S cap Q) {t t' : ℕ} (h : t ≤ t') : cap t ≤ cap t' :=
  cap_le (fun u => by
    rw [hb.succ u]
    exact Nat.le_mul_of_pos_right _ (by omega)) h

def UpperState (Λ : AddSubgroup (Fin d → ℤ)) (l K T : ℕ) (S : Finset (Cut d)) (cap : ℕ → ℕ)
    (G : State → Prop) (t : ℕ) (σ : State) : Prop :=
  G σ ∧ ∃ (f : ℕ → Cut d) (p0 p1 : ℕ), p0 ≤ p1 ∧ p1 ≤ cap t ∧
    SegmentIs f p0 p1 (levelSets Λ l K T S t) ∧ CutList 51 p1 0 f (fun _ => False) σ ∧
    σ.arrays 1 152 = p0 ∧ σ.arrays 1 153 = p1

theorem segment_step {f : ℕ → Cut d} {p0 p1 i K : ℕ} {S : Finset (Cut d)}
    (h : SegmentIs f p0 p1 S) (e : Cut d) :
    (False ∨ ∃ u, p0 ≤ u ∧ u < p1 ∧ e ∈ expand Λ i K (nrmA Λ (i + 1) (f u))) ↔
      e ∈ stepSet Λ i K S := by
  rw [mem_stepSet, false_or]
  constructor
  · rintro ⟨u, h1, h2, h3⟩
    exact ⟨f u, h.mem h1 h2, h3⟩
  · rintro ⟨a, ha, h3⟩
    obtain ⟨u, h1, h2, rfl⟩ := (h a).2 ha
    exact ⟨u, h1, h2, h3⟩

def upperStepCost (d K N : ℕ) := 200 + levelCostBound d + passCost d K N

theorem triple_upperStep {G : State → Prop} {l b R B K θ Y H : ℕ} {S : Finset (Cut d)}
    {cap : ℕ → ℕ} (hf : UpperFrame Λ l b R B K Q base G)
    (hb : UpperBounds Λ l b R B K θ Y H S cap Q) {t : ℕ} (ht : t < b - l) :
    Triple Q base upperStep (fun σ => UpperState Λ l K (b - l) S cap G t σ ∧ σ.arrays 1 197 = t)
      (UpperState Λ l K (b - l) S cap G (t + 1)) (upperStepCost d K (cap (b - l))) := by
  rintro σ ⟨⟨hG, f, p0, p1, hp01, hcap, hseg, hA, h152, h153⟩, h197⟩
  obtain ⟨i, hi⟩ : ∃ i, b - t = i + 1 := ⟨b - t - 1, by omega⟩
  have hlb := hb.low
  have hiR : i + 1 ≤ lev Λ R := by have := hb.level; omega
  have hid : i + 1 ≤ d := hiR.trans (lev_le_d Λ R)
  have hdQ := hb.sizes.dim
  obtain ⟨hc1, hc2⟩ := hb.capacity
  obtain ⟨hp1, hp2, hp4, hp5, hp6⟩ := hb.products i (by omega)
  have hcapt : cap t ≤ cap (b - l) := hb.cap_mono ht.le
  have hcapt' : cap (t + 1) ≤ cap (b - l) := hb.cap_mono ht
  have hsucc := hb.succ t
  obtain ⟨E, hEd⟩ : ∃ E, (2 * K + 1) * (qB d + 3) = E := ⟨_, rfl⟩
  have hE : p1 + (p1 - p0) * E ≤ cap (t + 1) := by
    have h1 : (p1 - p0) * E ≤ cap t * E := Nat.mul_le_mul_right _ (by omega)
    have h2 : cap t * (E + 1) = cap t * E + cap t := by ring
    rw [hsucc, hEd, h2]
    omega
  let Base := fun τ : State => ((G τ ∧ τ.arrays 1 152 = p0 ∧ τ.arrays 1 153 = p1) ∧
    τ.arrays 1 197 = t) ∧ τ.arrays 1 155 = ((i + 1 : ℕ) : ℤ)
  have bv : ∀ k, UpperVar k → k ≠ 152 → k ≠ 153 → k ≠ 155 → k ≠ 197 → VarStable Base k := by
    intro k hk h1 h2 h3 h4 τ v h
    exact ⟨⟨⟨hf.vars k hk τ v h.1.1.1, (write_var_ne (Ne.symm h1) v).trans h.1.1.2.1,
      (write_var_ne (Ne.symm h2) v).trans h.1.1.2.2⟩, (write_var_ne (Ne.symm h4) v).trans h.1.2⟩,
      (write_var_ne (Ne.symm h3) v).trans h.2⟩
  have ba : ∀ b', b' = 41 ∨ b' = 51 ∨ (52 ≤ b' ∧ b' ≤ 55) → ArrayStable Base b' := by
    intro b' hb' τ w v h
    exact ⟨⟨⟨hf.arrays b' hb' τ w v h.1.1.1, arrayStable_var _ _ _ τ w v h.1.1.2.1,
      arrayStable_var _ _ _ τ w v h.1.1.2.2⟩, arrayStable_var _ _ _ τ w v h.1.2⟩,
      arrayStable_var _ _ _ τ w v h.2⟩
  let AL0 := CutList 51 p1 0 f (fun _ => False)
  let X0 := fun τ : State => (G τ ∧ τ.arrays 1 152 = p0 ∧ τ.arrays 1 153 = p1) ∧
    τ.arrays 1 197 = t
  have s1 : Triple Q base (.assign 155 (.var 191 - .var 197)) (fun τ => X0 τ ∧ AL0 τ)
      (fun τ => Base τ ∧ AL0 τ) 50 := by
    refine (Triple.assign fun τ h => ?_).mono (fun _ h => h) (fun _ h => h)
      (by simp [Expression.length])
    have hv : (Term.var 191 - .var 197).val Q base τ = ((i + 1 : ℕ) : ℤ) := by
      rw [Term.val_sub_nat (Term.val_var_nat (hf.high τ h.1.1.1)) (Term.val_var_nat h.1.2)
        (by omega) (by have := hb.level; have := lev_le_d Λ R; omega), hi]
    rw [hv]
    exact ⟨⟨⟨⟨hf.vars 155 (by unfold UpperVar; omega) τ _ h.1.1.1,
      (write_var_ne (by decide) _).trans h.1.1.2.1, (write_var_ne (by decide) _).trans h.1.1.2.2⟩,
      (write_var_ne (by decide) _).trans h.1.2⟩, write_var_self _ _ _⟩,
      h.2.write_var (by decide) _⟩
  have hL2 : LevelInput Λ B (lev Λ R) Q base (fun τ => Base τ ∧ AL0 τ) :=
    hf.level.of (fun τ h => h.1.1.1.1) (fun k hk => (bv k (by unfold UpperVar; omega)
      (by omega) (by omega) (by omega) (by omega)).and (varStable_cutList (by omega)))
      ((ba 52 (by omega)).and (arrayStable_cutList (by decide)))
  have s2 := triple_levelSetup (m := i + 1) hL2 hb.sizes (fun τ h => h.1.2) (by omega)
    (show i + 1 - 1 < lev Λ R by omega) (hb.chain i (by omega)) hp1 hp2
  let G5 := fun τ : State => (Base τ ∧ TableLevel d B (i + 1) τ) ∧ LevelParams Λ (i + 1) τ
  have g5v : ∀ k, UpperVar k → k ≠ 152 → k ≠ 153 → k ≠ 155 → k ≠ 197 → k ≠ 103 → k ≠ 106 →
      k ≠ 164 → k ≠ 72 → k ≠ 165 → k ≠ 162 → k ≠ 161 → VarStable G5 k :=
    fun k hk h1 h2 h3 h4 h6 h7 h8 h9 h10 h11 h12 τ v h =>
      ⟨⟨bv k hk h1 h2 h3 h4 τ v h.1.1, varStable_tableLevel h6 h7 τ v h.1.2⟩,
        varStable_levelParams ⟨h8, h9, h10, h11, h12⟩ τ v h.2⟩
  have g5a : ∀ b', b' = 41 ∨ b' = 51 ∨ (52 ≤ b' ∧ b' ≤ 55) → ArrayStable G5 b' :=
    fun b' hb' τ w v h => ⟨⟨ba b' hb' τ w v h.1.1, arrayStable_tableLevel τ w v h.1.2⟩,
      arrayStable_levelParams τ w v h.2⟩
  have hpass : PassInput Λ 51 (i + 1) B (cl Λ i) p0 p1 Q base G5 :=
    { dim := fun τ h => hf.level.dim τ h.1.1.1.1.1
      first := fun τ h => h.1.1.1.1.2.1
      offset := fun τ h => h.1.2.1
      radius := fun τ h => h.1.2.2
      table := fun τ h => hf.tables τ h.1.1.1.1.1 (i + 1) (by omega)
      shift := fun τ h => h.2.2.2.1
      vars := fun k hk => g5v k (by unfold UpperVar; omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      arrays := fun b' hb' => g5a b' (by omega)
      last := fun τ h => h.1.1.1.1.2.2
      more := fun k hk => g5v k (by unfold UpperVar; omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      slots := fun b' hb' => g5a b' (by omega)
      cuts := g5a 51 (by omega)
      records := fun τ w v _ h => g5a 41 (by omega) τ w v h
      ne := by decide }
  have hexp : ExpandInput Λ 51 i K Q base G5 :=
    { dim := fun τ h => hf.level.dim τ h.1.1.1.1.1
      level := fun τ h => h.2.1
      rows := fun τ h m hm t' => hf.heights τ h.1.1.1.1.1 m (by omega) t'
      pivot := fun τ h => h.2.2.2.2.2
      top := fun τ h => h.2.2.2.2.1
      width := fun τ h => hf.width τ h.1.1.1.1.1
      count := fun τ h => hf.count τ h.1.1.1.1.1
      vars := fun k hk => g5v k (by unfold UpperVar; omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      arrays := fun b' hb' => g5a b' (by omega)
      cuts := g5a 51 (by omega)
      ne := by decide }
  have hrows : ∀ u, p0 ≤ u → u < p1 → nrm (f u).1 ≤ reductionRadius d B (i + 1) ∧
      (f u).2.2.natAbs ≤ θ ∧ nrm (redS Λ (i + 1) (f u).1) ≤ Y := by
    intro u h1 h2
    have := hb.rows t ht.le (f u) (hseg.mem h1 h2)
    rwa [hi] at this
  have pass := triple_levelPass (Λ := Λ) (G := G5) (a := 51) (i := i) (K := K) (B := B)
    (L := cl Λ i) (p0 := p0) (p1 := p1) (c := 0) (θ := θ) (Y := Y) (H := H) (f0 := f)
    (P := fun _ => False) hpass hexp
    (passBounds_of hb.sizes hid hp4 ⟨by omega, lt_of_le_of_lt
      (Nat.mul_le_mul_right _ (by omega)) hc1⟩)
    hp6 hp5 hp01 hrows (le_trans (Nat.mul_le_mul_right _ (by rw [hEd]; omega)) hc1.le)
  let ALf := CutList 51 p1 (0 + (p1 - p0) * ((2 * K + 1) * (qB d + 3))) f
    (fun e => (fun _ => False) e ∨ ∃ u, p0 ≤ u ∧ u < p1 ∧
      e ∈ expand Λ i K (nrmA Λ (i + 1) (f u)))
  let Keep := fun τ : State => (G τ ∧ ALf τ) ∧ τ.arrays 1 197 = t
  have keepv : ∀ k, k = 152 ∨ k = 153 → VarStable Keep k := by
    intro k hk τ v h
    exact ⟨⟨hf.vars k (by unfold UpperVar; omega) τ v h.1.1, h.1.2.write_var (by omega) v⟩,
      (write_var_ne (by omega) v).trans h.2⟩
  have a152 : Triple Q base (.assign 152 (.var 153)) (fun τ => Keep τ ∧ τ.arrays 1 153 = p1)
      (fun τ => Keep τ ∧ τ.arrays 1 152 = p1) 20 :=
    (Triple.assign fun τ h => ⟨keepv 152 (by omega) τ _ h.1, by
      rw [write_var_self, Term.val_var]; exact h.2⟩).mono (fun _ h => h) (fun _ h => h)
      (by simp [Expression.length])
  have a153 : Triple Q base (.assign 153 (.var 150)) (fun τ => Keep τ ∧ τ.arrays 1 152 = p1)
      (fun τ => (Keep τ ∧ τ.arrays 1 152 = p1) ∧ τ.arrays 1 153 = τ.arrays 1 150) 20 :=
    (Triple.assign fun τ h => ⟨⟨keepv 153 (by omega) τ _ h.1,
      (write_var_ne (show (152 : ℕ) ≠ 153 by decide) _).trans h.2⟩, by
        rw [write_var_self, Term.val_var, write_var_ne (show (150 : ℕ) ≠ 153 by decide)]⟩).mono
      (fun _ h => h) (fun _ h => h) (by simp [Expression.length])
  have toKeep : ∀ τ, (G5 τ ∧ ALf τ ∧ RecordRows p0 (p1 - p0)
      (segmentRecords Λ (i + 1) (cl Λ i) p0 f) τ) → Keep τ ∧ τ.arrays 1 153 = p1 :=
    fun τ h => ⟨⟨⟨h.1.1.1.1.1.1, h.2.1⟩, h.1.1.1.1.2⟩, h.1.1.1.1.1.2.2⟩
  have main := s1.seq (s2.seq ((pass.mono (fun τ h => ⟨⟨⟨h.1.1.1, h.1.2⟩, h.2⟩, h.1.1.2⟩)
    toKeep le_rfl).seq (a152.seq a153)))
  have pre0 : X0 σ ∧ AL0 σ := ⟨⟨⟨hG, h152, h153⟩, h197⟩, hA⟩
  obtain ⟨hpost, hcost⟩ := main σ pre0
  refine ⟨?_, le_trans hcost ?_⟩
  · obtain ⟨⟨⟨⟨hG', hAL⟩, -⟩, h52⟩, h53⟩ := hpost
    obtain ⟨f', top, htop1, htop2, -, hmem, hAL'⟩ := hAL.exists_empty_suffix
    obtain ⟨top', h150, htop3, htop4⟩ := hAL'.top_le
    have htop : top' = top := by omega
    subst htop
    refine ⟨hG', f', p1, top', htop1, ?_, fun e => ?_, hAL', h52, h53.trans h150⟩
    · rw [hEd] at htop2
      omega
    · have e2 : levelSets Λ l K (b - l) S (t + 1) =
          stepSet Λ i K (levelSets Λ l K (b - l) S t) := by
        rw [levelSets, show l + (b - l) - 1 - t = i by omega]
      rw [e2]
      exact (hmem e).trans (segment_step hseg e)
  · have hN : passCost d K (p1 - p0) ≤ passCost d K (cap (b - l)) := by
      unfold passCost
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
    simp only [upperStepCost]
    omega

theorem upperState_var {G : State → Prop} {l b R B K : ℕ} {S : Finset (Cut d)}
    {cap : ℕ → ℕ} (hf : UpperFrame Λ l b R B K Q base G) (t : ℕ) :
    VarStable (UpperState Λ l K (b - l) S cap G t) 197 := by
  rintro σ v ⟨hG, f, p0, p1, h1, h2, h3, h4, h5, h6⟩
  exact ⟨hf.vars 197 (by unfold UpperVar; omega) σ v hG, f, p0, p1, h1, h2, h3,
    h4.write_var (by decide) v, (write_var_ne (by decide) v).trans h5,
    (write_var_ne (by decide) v).trans h6⟩

def upperCost (d K T N : ℕ) := 200 + T * (47 + upperStepCost d K N)

theorem triple_upperPhase {G : State → Prop} {l b R B K θ Y H c : ℕ} {S : Finset (Cut d)}
    {cap : ℕ → ℕ} {f0 : ℕ → Cut d} (hf : UpperFrame Λ l b R B K Q base G)
    (hb : UpperBounds Λ l b R B K θ Y H S cap Q) (hc : c ≤ cap 0) :
    Triple Q base upperPhase (fun σ => G σ ∧ CutList 51 0 c f0 (· ∈ S) σ)
      (UpperState Λ l K (b - l) S cap G (b - l)) (upperCost d K (b - l) (cap (b - l))) := by
  have hbQ : b ≤ Q := by
    have := hb.level
    have := lev_le_d Λ R
    have := hb.sizes.dim
    nlinarith
  have init : Triple Q base (.seq (.assign 152 0) (.assign 153 (.var 150)))
      (fun σ => G σ ∧ CutList 51 0 c f0 (· ∈ S) σ) (UpperState Λ l K (b - l) S cap G 0) 40 := by
    rintro σ ⟨hG, hA⟩
    obtain ⟨f, top, h0, htop, -, hmem, hAL⟩ := hA.exists_empty_suffix
    obtain ⟨top', h150, htop3, htop4⟩ := hAL.top_le
    have e : top' = top := by omega
    subst e
    refine ⟨⟨hf.vars 153 (by unfold UpperVar; omega) _ _ (hf.vars 152 (by unfold UpperVar; omega)
      _ _ hG), f, 0, top', by omega, by omega, fun e' => (hmem e'), ?_, ?_, ?_⟩,
      by simp [Command.cost, Expression.length]⟩
    · simp only [Command.exec_seq, Command.exec_assign]
      exact (hAL.write_var (by decide) _).write_var (by decide) _
    · simp only [Command.exec_seq, Command.exec_assign]
      rw [write_var_ne (by decide), write_var_self]
      rfl
    · simp only [Command.exec_seq, Command.exec_assign]
      rw [write_var_self, Term.val_var, write_var_ne (by decide)]
      exact h150
  have loop := Triple.loop_var (Q := Q) (base := base) (k := 197) (e := .var 191 - .var 140)
    (N := b - l) (b := upperStep) (T := upperStepCost d K (cap (b - l)))
    (P := UpperState Λ l K (b - l) S cap G 0) (I := UpperState Λ l K (b - l) S cap G)
    (fun σ h => by rw [Term.val_sub_nat (Term.val_var_nat (hf.high σ h.1))
      (Term.val_var_nat (hf.low σ h.1)) hb.low hbQ, Int.toNat_natCast])
    (fun σ h => h) (fun t _ => upperState_var hf t) fun t ht => triple_upperStep hf hb ht
  refine (init.seq loop).mono (fun _ h => h) (fun _ h => h) ?_
  simp only [upperCost, Term.toExpression_sub, Term.toExpression_var, Expression.length,
    length_wrapExpression]
  omega

end B0180.Ram
