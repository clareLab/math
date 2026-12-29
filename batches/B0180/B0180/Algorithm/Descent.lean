module

public import B0180.Algorithm.DescentLoop

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open Finset

variable {d Q base : ℕ} [NeZero d] {Λ : AddSubgroup (Fin d → ℤ)}

def descentLast : Command :=
  .seq (.assign 155 0) (.seq levelSetupZero (.seq tableEntryZero (recordPass 50)))

def descentCommand : Command := .seq (.loop 172 (.var 140) descentStep) descentLast

def DescentDone (Λ : AddSubgroup (Fin d → ℤ)) (l B : ℕ) (A : Finset (Cut d))
    (cap : ℕ → ℕ) (G : State → Prop) (σ : State) : Prop :=
  G σ ∧ ∃ (f : ℕ → Cut d) (s : ℕ → ℕ), (∀ t' ≤ l, s t' ≤ s (t' + 1)) ∧
    (∀ t' ≤ l, SegmentIs f (s t') (s (t' + 1)) (cutsAt Λ l A t')) ∧
    (∀ t' ≤ l, RecordRows (s t') (s (t' + 1) - s t')
      (segmentRecords Λ (l - t') (levelLength Λ (l - t')) (s t') f) σ) ∧
    (∀ t' ≤ l, LevelEntry Λ B (s t') (s (t' + 1) - s t') (l - t') σ) ∧ s (l + 1) ≤ cap l

def lastCost (d N : ℕ) := 1000 + d * 400 + (100 + N * (47 + rowCost d))

theorem triple_descentLast {G : State → Prop} {l R B θ Y H : ℕ} {A : Finset (Cut d)}
    {cap : ℕ → ℕ} (hf : DescentFrame Λ l R B Q base G)
    (hb : DescentBounds Λ l R B θ Y H A cap Q) :
    Triple Q base descentLast (DescentState Λ l B A cap G l) (DescentDone Λ l B A cap G)
      (lastCost d (cap l)) := by
  rintro σ ⟨hG, f, s, hD, hcap⟩
  have hdQ := hb.sizes.dim
  obtain ⟨hc1, hc2, hc3⟩ := hb.capacity
  have hsm := segs_mono hD.mono
  obtain ⟨p0, hp0⟩ : ∃ p0, s l = p0 := ⟨_, rfl⟩
  obtain ⟨p1, hp1'⟩ : ∃ p1, s (l + 1) = p1 := ⟨_, rfl⟩
  have hp01 : p0 ≤ p1 := by rw [← hp0, ← hp1']; exact hD.mono l le_rfl
  have hp1c : p1 ≤ cap l := by rw [← hp1']; exact hcap
  let Old := fun τ : State => ((τ.arrays 1 152 = p0 ∧ τ.arrays 1 153 = p1) ∧
    (∀ t' < l, RecordRows (s t') (s (t' + 1) - s t')
      (segmentRecords Λ (l - t') (levelLength Λ (l - t')) (s t') f) τ)) ∧
    ∀ t' < l, LevelEntry Λ B (s t') (s (t' + 1) - s t') (l - t') τ
  let AL0 := CutList 50 p1 0 f (fun _ => False)
  let Base := fun τ : State => ((G τ ∧ Old τ) ∧ AL0 τ) ∧ τ.arrays 1 155 = 0
  have bv : ∀ k, DescentVar k → k ≠ 152 → k ≠ 153 → k ≠ 155 → k ≠ 150 → VarStable Base k := by
    intro k hk h1 h2 h3 h4 τ v h
    obtain ⟨⟨⟨hG', ⟨⟨h52, h53⟩, hR⟩, hE'⟩, hA⟩, h55⟩ := h
    exact ⟨⟨⟨hf.vars k hk τ v hG', ⟨⟨(write_var_ne (Ne.symm h1) v).trans h52,
      (write_var_ne (Ne.symm h2) v).trans h53⟩, fun t' ht' => recordRows_write_var (hR t' ht') k v⟩,
      fun t' ht' => levelEntry_write (hE' t' ht') (by omega)⟩, hA.write_var h4 v⟩,
      (write_var_ne (Ne.symm h3) v).trans h55⟩
  have ba : ∀ b, 52 ≤ b → b ≤ 55 → ArrayStable Base b := by
    intro b hb1 hb2 τ w v h
    obtain ⟨⟨⟨hG', ⟨⟨h52, h53⟩, hR⟩, hE'⟩, hA⟩, h55⟩ := h
    exact ⟨⟨⟨hf.arrays b (by omega) τ w v hG', ⟨⟨arrayStable_var _ _ _ τ w v h52,
      arrayStable_var _ _ _ τ w v h53⟩, fun t' ht' =>
        recordRows_write_other (hR t' ht') (by omega) w v⟩,
      fun t' ht' => levelEntry_write (hE' t' ht') (by omega)⟩,
      arrayStable_cutList (by omega) τ w v hA⟩, arrayStable_var _ _ _ τ w v h55⟩
  have bentry : ∀ τ k x, k < 7 → Base τ → Base (τ.write 42 (8 * 0 + k) x) := by
    intro τ k x hk h
    obtain ⟨⟨⟨hG', ⟨⟨h52, h53⟩, hR⟩, hE'⟩, hA⟩, h55⟩ := h
    refine ⟨⟨⟨hf.arrays 40 (by omega) τ _ x hG', ⟨⟨arrayStable_var _ _ 40 τ _ x h52,
      arrayStable_var _ _ 40 τ _ x h53⟩, fun t' ht' =>
        recordRows_write_other (hR t' ht') (by omega) _ x⟩,
      fun t' ht' => levelEntry_write (hE' t' ht') (by omega)⟩,
      arrayStable_cutList (by omega) τ _ x hA⟩, arrayStable_var _ _ 40 τ _ x h55⟩
  have s1 : Triple Q base (.assign 155 0) (fun τ => (G τ ∧ Old τ) ∧ AL0 τ) Base 20 :=
    (Triple.assign fun τ h => ⟨⟨⟨hf.vars 155 (by unfold DescentVar; omega) τ _ h.1.1,
      ⟨⟨(write_var_ne (by decide) _).trans h.1.2.1.1.1,
        (write_var_ne (by decide) _).trans h.1.2.1.1.2⟩,
        fun t' ht' => recordRows_write_var (h.1.2.1.2 t' ht') _ _⟩,
      fun t' ht' => levelEntry_write (h.1.2.2 t' ht') (by omega)⟩, h.2.write_var (by decide) _⟩,
      by rw [write_var_self]; rfl⟩).mono (fun _ h => h) (fun _ h => h)
      (by simp [Expression.length])
  have hL2 : LevelInput Λ B (lev Λ R) Q base Base :=
    hf.level.of (fun τ h => h.1.1.1) (fun k hk => bv k (by unfold DescentVar; omega)
      (by omega) (by omega) (by omega) (by omega)) (ba 52 le_rfl (by omega))
  have s2 := triple_levelSetupZero hL2 hb.sizes
  let H3 := fun τ : State => (Base τ ∧ TableLevel d B 0 τ) ∧ τ.arrays 1 165 = 0
  have eh := triple_entryHead (Q := Q) (base := base) (H := H3) (m := 0) (p0 := p0) (p1 := p1)
    (fun τ k x _ hk h => ⟨⟨bentry τ k x (by omega) h.1.1,
      arrayStable_tableLevel (b := 40) τ _ x h.1.2⟩,
      arrayStable_var _ _ 40 τ _ x h.2⟩) (fun τ h => h.1.1.2)
    (fun τ h => h.1.1.1.1.2.1.1.1) (fun τ h => h.1.1.1.1.2.1.1.2) hp01 (by omega)
  let H4 := fun τ : State => (H3 τ ∧ τ.arrays 42 (8 * 0) = p0) ∧
    τ.arrays 42 (8 * 0 + 1) = ((p1 - p0 : ℕ) : ℤ)
  have et := triple_entryTail (Q := Q) (base := base) (H := H4) (m := 0) (B := B)
    (fun τ k x h1 h2 h => ⟨⟨⟨⟨bentry τ k x (by omega) h.1.1.1.1,
      arrayStable_tableLevel (b := 40) τ _ x h.1.1.1.2⟩, arrayStable_var _ _ 40 τ _ x h.1.1.2⟩, by
        rw [State.write_arrays, ite_eq_right (by omega)]; exact h.1.2⟩, by
        rw [State.write_arrays, ite_eq_right (by omega)]; exact h.2⟩)
    (fun τ h => h.1.1.1.1.2) (fun τ h => h.1.1.1.2) (by omega)
  let G5 := fun τ : State => (((G τ ∧ Old τ) ∧ τ.arrays 1 155 = 0) ∧ TableLevel d B 0 τ) ∧
    τ.arrays 1 165 = 0 ∧ LevelEntry Λ B p0 (p1 - p0) 0 τ
  have toG5 : ∀ τ, ((H4 τ ∧ τ.arrays 42 (8 * 0 + 5) = tableOffset d B 0) ∧
      τ.arrays 42 (8 * 0 + 6) = reductionRadius d B 0) → G5 τ ∧ AL0 τ := by
    intro τ h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hGO, hA⟩, h55⟩, hT⟩, h165⟩, c0⟩, c1⟩, c5⟩, c6⟩ := h
    exact ⟨⟨⟨⟨hGO, h55⟩, hT⟩, h165, c0, c1, fun h => absurd h (by omega), c5, c6⟩, hA⟩
  have g5v : ∀ k, DescentVar k → k ≠ 152 → k ≠ 153 → k ≠ 155 → k ≠ 103 → k ≠ 106 →
      k ≠ 165 → VarStable G5 k :=
    fun k hk h1 h2 h3 h4 h5 h6 τ v h => ⟨⟨⟨⟨hf.vars k hk τ v h.1.1.1.1,
      ⟨⟨(write_var_ne (Ne.symm h1) v).trans h.1.1.1.2.1.1.1,
        (write_var_ne (Ne.symm h2) v).trans h.1.1.1.2.1.1.2⟩,
        fun t' ht' => recordRows_write_var (h.1.1.1.2.1.2 t' ht') k v⟩,
      fun t' ht' => levelEntry_write (h.1.1.1.2.2 t' ht') (by omega)⟩,
      (write_var_ne (Ne.symm h3) v).trans h.1.1.2⟩, varStable_tableLevel h4 h5 τ v h.1.2⟩,
      (write_var_ne (Ne.symm h6) v).trans h.2.1, levelEntry_write h.2.2 (by omega)⟩
  have g5a : ∀ b, b = 41 ∨ b = 50 ∨ (52 ≤ b ∧ b ≤ 55) → ∀ τ w v,
      (b = 41 → 3 * p0 ≤ w) → G5 τ → G5 (τ.write (b + 2) w v) := by
    intro b hb' τ w v hw h
    refine ⟨⟨⟨⟨hf.arrays b (by omega) τ w v h.1.1.1.1,
      ⟨⟨arrayStable_var _ _ _ τ w v h.1.1.1.2.1.1.1,
        arrayStable_var _ _ _ τ w v h.1.1.1.2.1.1.2⟩, fun t' ht' => ?_⟩,
      fun t' ht' => levelEntry_write (h.1.1.1.2.2 t' ht') (by omega)⟩,
      arrayStable_var _ _ _ τ w v h.1.1.2⟩, arrayStable_tableLevel (b := b) τ w v h.1.2⟩,
      arrayStable_var _ _ _ τ w v h.2.1, levelEntry_write h.2.2 (by omega)⟩
    by_cases h41 : b = 41
    · subst h41
      refine recordRows_write_high (h.1.1.1.2.1.2 t' ht') ?_ v
      have := hsm (t' + 1) l (by omega) (by omega)
      have := hsm t' (t' + 1) (by omega) (by omega)
      have := hw rfl
      omega
    · exact recordRows_write_other (h.1.1.1.2.1.2 t' ht') h41 w v
  have hpass : PassInput Λ 50 0 B 0 p0 p1 Q base G5 :=
    { dim := fun τ h => hf.level.dim τ h.1.1.1.1
      first := fun τ h => h.1.1.1.2.1.1.1
      offset := fun τ h => h.1.2.1
      radius := fun τ h => h.1.2.2
      table := fun τ h => hf.tables τ h.1.1.1.1 0 (by omega)
      shift := fun τ h => by rw [h.2.1]; simp
      vars := fun k hk => g5v k (by unfold DescentVar; omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
      arrays := fun b hb' τ w v h => g5a b (by omega) τ w v (by omega) h
      last := fun τ h => h.1.1.1.2.1.1.2
      more := fun k hk => g5v k (by unfold DescentVar; omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
      slots := fun b hb' τ w v h => g5a b (by omega) τ w v (by omega) h
      cuts := fun τ w v h => g5a 50 (by omega) τ w v (by omega) h
      records := fun τ w v hw h => g5a 41 (by omega) τ w v (fun _ => hw) h
      ne := by decide }
  have hrows : ∀ u, p0 ≤ u → u < p1 → nrm (f u).1 ≤ reductionRadius d B 0 ∧
      (f u).2.2.natAbs ≤ θ ∧ nrm (redS Λ 0 (f u).1) ≤ Y := by
    intro u h1 h2
    have hm := (hD.segs l le_rfl).mem (u := u) (by omega) (by omega)
    have := hb.rows l le_rfl (f u) hm
    rwa [Nat.sub_self] at this
  have rp := triple_recordPass (G := G5) (a := 50) (c := 0) (f0 := f) (P := fun _ => False)
    hpass (passBounds_of hb.sizes (Nat.zero_le d) (by simpa using hb.zero)
      ⟨by omega, lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hc1⟩) hp01 hrows
  have main := s1.seq (s2.seq ((eh.seq (et.mono (fun _ h => h) toG5 le_rfl)).seq rp))
  have pre : (G σ ∧ Old σ) ∧ AL0 σ := by
    refine ⟨⟨hG, ⟨⟨?_, ?_⟩, hD.records⟩, hD.entries⟩, ?_⟩
    · rw [← hp0]; exact hD.first
    · rw [← hp1']; exact hD.last
    · show CutList 50 p1 0 f (fun _ => False) σ
      rw [← hp1']; exact hD.rows
  obtain ⟨hpost, hcost⟩ := main σ pre
  refine ⟨⟨hpost.1.1.1.1.1, f, s, fun t' ht' => hD.mono t' ht', fun t' ht' => hD.segs t' ht',
    fun t' ht' => ?_, fun t' ht' => ?_, hcap⟩, le_trans hcost ?_⟩
  · rcases Nat.lt_or_eq_of_le ht' with h' | h'
    · exact hpost.1.1.1.1.2.1.2 t' h'
    · subst t'
      rw [hp0, hp1', Nat.sub_self]
      have e : levelLength Λ 0 = 0 := by simp [levelLength]
      rw [e]
      exact hpost.2.2
  · rcases Nat.lt_or_eq_of_le ht' with h' | h'
    · exact hpost.1.1.1.1.2.2 t' h'
    · subst t'
      rw [hp0, hp1', Nat.sub_self]
      exact hpost.1.2.2
  · simp only [lastCost]
    have : (p1 - p0) * (47 + rowCost d) ≤ cap l * (47 + rowCost d) :=
      Nat.mul_le_mul_right _ (by omega)
    omega

theorem descentState_var {G : State → Prop} {l R B : ℕ} {A : Finset (Cut d)} {cap : ℕ → ℕ}
    (hf : DescentFrame Λ l R B Q base G) (t : ℕ) :
    VarStable (DescentState Λ l B A cap G t) 172 := by
  rintro σ v ⟨hG, f, s, hD, hcap⟩
  refine ⟨hf.vars 172 (by unfold DescentVar; omega) σ v hG, f, s,
    ⟨hD.zero, hD.mono, hD.segs, hD.rows.write_var (by decide) v,
      (write_var_ne (by decide) v).trans hD.first, (write_var_ne (by decide) v).trans hD.last,
      fun t' ht' => recordRows_write_var (hD.records t' ht') 172 v,
      fun t' ht' => levelEntry_write (hD.entries t' ht') (by omega)⟩, hcap⟩

def descentCost (d l N : ℕ) := 39 + l * (47 + stepCost d N) + lastCost d N

theorem triple_descent {G : State → Prop} {l R B θ Y H : ℕ} {A : Finset (Cut d)}
    {cap : ℕ → ℕ} (hf : DescentFrame Λ l R B Q base G)
    (hb : DescentBounds Λ l R B θ Y H A cap Q) :
    Triple Q base descentCommand (DescentState Λ l B A cap G 0) (DescentDone Λ l B A cap G)
      (descentCost d l (cap l)) := by
  have hl : l ≤ Q := by have := hb.capacity.2.2; omega
  have loop := Triple.loop_var (Q := Q) (base := base) (k := 172) (e := .var 140) (N := l)
    (b := descentStep) (T := stepCost d (cap l)) (P := DescentState Λ l B A cap G 0)
    (I := DescentState Λ l B A cap G)
    (fun σ h => by rw [Term.val_var, hf.top σ h.1, Int.toNat_natCast]) (fun σ h => h)
    (fun t _ => descentState_var hf t) fun t ht => triple_descentStep hf hb ht
  refine (loop.seq (triple_descentLast hf hb)).mono (fun _ h => h) (fun _ h => h) ?_
  simp only [descentCost, Term.toExpression_var, Expression.length]
  omega

end B0180.Ram
