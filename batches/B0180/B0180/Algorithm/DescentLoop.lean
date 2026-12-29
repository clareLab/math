module

public import B0180.Algorithm.DescentStep

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open Finset

variable {d Q base : ℕ} [NeZero d] {Λ : AddSubgroup (Fin d → ℤ)}

def descentStep : Command :=
  .seq (.assign 155 (.var 140 - .var 172))
    (.seq levelSetup (.seq tauLevel (.seq tableEntry (.seq (levelPass 50)
      (.seq (baseRow 50) (.seq (.assign 152 (.var 153)) (.assign 153 (.var 150))))))))

structure DescentBounds (Λ : AddSubgroup (Fin d → ℤ)) (l R B θ Y H : ℕ) (A : Finset (Cut d))
    (cap : ℕ → ℕ) (Q : ℕ) : Prop where
  sizes : ReductionSizes d B Q
  tauQ : 2 ^ ((d + 3) ^ 2) ≤ Q
  level : l ≤ lev Λ R
  rows : ∀ t ≤ l, ∀ a ∈ cutsAt Λ l A t, nrm a.1 ≤ reductionRadius d B (l - t) ∧
    a.2.2.natAbs ≤ θ ∧ nrm (redS Λ (l - t) a.1) ≤ Y
  chain : ∀ i < lev Λ R, ∀ t : Fin d, |cv Λ i t| ≤ Q
  products : ∀ i < l, sgB d * cl Λ i ≤ Q ∧ tau d * cl Λ i + 1 ≤ Q ∧ tau i * cl Λ i ≤ Q ∧
    θ + Y + sgB d * cl Λ i ≤ Q ∧ nrm (hv Λ i) ≤ H ∧ ExpandBounds d i (kD d) Y H Q
  zero : θ + Y ≤ Q
  capacity : (cap l + 1) * (d + 2) < Q ∧ 3 * cap l + 3 ≤ Q ∧ 8 * l + 8 + cap l ≤ Q
  succ : ∀ t, cap (t + 1) = cap t * ((2 * kD d + 1) * (qB d + 3) + 1) + qB d

theorem DescentBounds.cap_mono {l R B θ Y H : ℕ} {A : Finset (Cut d)} {cap : ℕ → ℕ}
    (hb : DescentBounds Λ l R B θ Y H A cap Q) {t t' : ℕ} (h : t ≤ t') : cap t ≤ cap t' :=
  cap_le (fun u => by
    rw [hb.succ u]
    exact Nat.le_add_right_of_le (Nat.le_mul_of_pos_right _ (by omega))) h

theorem LevelInput.of {B L : ℕ} {G X : State → Prop} (h : LevelInput Λ B L Q base G)
    (hX : ∀ σ, X σ → G σ)
    (hv : ∀ k, k = 70 ∨ k = 72 ∨ k = 73 ∨ k = 103 ∨ k = 106 ∨ (109 ≤ k ∧ k ≤ 111) ∨ k = 116 ∨
      k = 117 ∨ k = 161 ∨ k = 162 ∨ k = 164 ∨ k = 165 → VarStable X k)
    (ha : ArrayStable X 52) : LevelInput Λ B L Q base X :=
  ⟨fun σ h' => h.dim σ (hX σ h'), fun σ h' => h.chain σ (hX σ h'),
    fun σ h' => h.pivots σ (hX σ h'), fun σ h' => h.sg σ (hX σ h'),
    fun σ h' => h.tau σ (hX σ h'), fun σ h' => h.factor σ (hX σ h'),
    fun σ h' => h.bound σ (hX σ h'), fun σ h' => h.stride σ (hX σ h'), hv, ha⟩

theorem segs_mono {s : ℕ → ℕ} {t : ℕ} (h : ∀ t' ≤ t, s t' ≤ s (t' + 1)) :
    ∀ a b : ℕ, a ≤ b → b ≤ t + 1 → s a ≤ s b := by
  intro a b hab hb
  induction hab with
  | refl => exact le_rfl
  | step hle ih => exact (ih (by omega)).trans (h _ (by omega))

def stepCost (d N : ℕ) :=
  100 + levelCostBound d + (100 + d * 200) + 700 + passCost d (kD d) N + baseCost d + 100

theorem triple_descentStep {G : State → Prop} {l R B θ Y H : ℕ} {A : Finset (Cut d)}
    {cap : ℕ → ℕ} (hf : DescentFrame Λ l R B Q base G)
    (hb : DescentBounds Λ l R B θ Y H A cap Q) {t : ℕ} (ht : t < l) :
    Triple Q base descentStep (fun σ => DescentState Λ l B A cap G t σ ∧ σ.arrays 1 172 = t)
      (DescentState Λ l B A cap G (t + 1)) (stepCost d (cap l)) := by
  rintro σ ⟨⟨hG, f, s, hD, hcap⟩, h172⟩
  obtain ⟨i, hi⟩ : ∃ i, l - t = i + 1 := ⟨l - t - 1, by omega⟩
  have hil : i + 1 ≤ l := by omega
  have hiR : i + 1 ≤ lev Λ R := hil.trans hb.level
  have hid : i + 1 ≤ d := hiR.trans (lev_le_d Λ R)
  have hdQ := hb.sizes.dim
  obtain ⟨hc1, hc2, hc3⟩ := hb.capacity
  obtain ⟨hp1, hp2, hp3, hp4, hp5, hp6⟩ := hb.products i (by omega)
  have hsm := segs_mono hD.mono
  have hcapl : cap t ≤ cap l := hb.cap_mono ht.le
  have hcapl' : cap (t + 1) ≤ cap l := hb.cap_mono ht
  have hsucc := hb.succ t
  obtain ⟨p0, hp0⟩ : ∃ p0, s t = p0 := ⟨_, rfl⟩
  obtain ⟨p1, hp1'⟩ : ∃ p1, s (t + 1) = p1 := ⟨_, rfl⟩
  have hp01 : p0 ≤ p1 := by rw [← hp0, ← hp1']; exact hD.mono t le_rfl
  have hp1c : p1 ≤ cap l := by rw [← hp1']; exact hcap.trans hcapl
  obtain ⟨E, hEd⟩ : ∃ E, (2 * kD d + 1) * (qB d + 3) = E := ⟨_, rfl⟩
  have hE : p1 + (p1 - p0) * E + qB d ≤ cap l := by
    have h1 : (p1 - p0) * E ≤ cap t * E := Nat.mul_le_mul_right _ (by omega)
    have h2 : cap t * (E + 1) = cap t * E + cap t := by ring
    have := hcapl'
    rw [hsucc, hEd, h2] at this
    omega
  obtain ⟨L, hLd⟩ : ∃ L, levelLength Λ (i + 1) = L := ⟨_, rfl⟩
  have hL : L = cl Λ i := by rw [← hLd]; simp [levelLength]
  let Old := fun τ : State => ((τ.arrays 1 152 = p0 ∧ τ.arrays 1 153 = p1) ∧
    (∀ t' < t, RecordRows (s t') (s (t' + 1) - s t')
      (segmentRecords Λ (l - t') (levelLength Λ (l - t')) (s t') f) τ)) ∧
    ∀ t' < t, LevelEntry Λ B (s t') (s (t' + 1) - s t') (l - t') τ
  let Base := fun τ : State => ((G τ ∧ Old τ) ∧ τ.arrays 1 172 = t) ∧
    τ.arrays 1 155 = ((i + 1 : ℕ) : ℤ)
  have bv : ∀ k, DescentVar k → k ≠ 152 → k ≠ 153 → k ≠ 155 → k ≠ 172 → VarStable Base k := by
    intro k hk h1 h2 h3 h4 τ v h
    obtain ⟨⟨⟨hG', ⟨⟨h52, h53⟩, hR⟩, hE'⟩, h72⟩, h55⟩ := h
    exact ⟨⟨⟨hf.vars k hk τ v hG', ⟨⟨(write_var_ne (Ne.symm h1) v).trans h52,
      (write_var_ne (Ne.symm h2) v).trans h53⟩, fun t' ht' => recordRows_write_var (hR t' ht') k v⟩,
      fun t' ht' => levelEntry_write (hE' t' ht') (by omega)⟩,
      (write_var_ne (Ne.symm h4) v).trans h72⟩, (write_var_ne (Ne.symm h3) v).trans h55⟩
  have ba : ∀ b, b = 50 ∨ (52 ≤ b ∧ b ≤ 55) → ArrayStable Base b := by
    intro b hb' τ w v h
    obtain ⟨⟨⟨hG', ⟨⟨h52, h53⟩, hR⟩, hE'⟩, h72⟩, h55⟩ := h
    exact ⟨⟨⟨hf.arrays b (by omega) τ w v hG', ⟨⟨arrayStable_var _ _ _ τ w v h52,
      arrayStable_var _ _ _ τ w v h53⟩, fun t' ht' =>
        recordRows_write_other (hR t' ht') (by omega) w v⟩,
      fun t' ht' => levelEntry_write (hE' t' ht') (by omega)⟩,
      arrayStable_var _ _ _ τ w v h72⟩, arrayStable_var _ _ _ τ w v h55⟩
  have brec : ∀ τ w v, 3 * p0 ≤ w → Base τ → Base (τ.write 43 w v) := by
    intro τ w v hw h
    obtain ⟨⟨⟨hG', ⟨⟨h52, h53⟩, hR⟩, hE'⟩, h72⟩, h55⟩ := h
    refine ⟨⟨⟨hf.arrays 41 (by omega) τ w v hG', ⟨⟨arrayStable_var _ _ 41 τ w v h52,
      arrayStable_var _ _ 41 τ w v h53⟩, fun t' ht' => recordRows_write_high (hR t' ht') ?_ v⟩,
      fun t' ht' => levelEntry_write (hE' t' ht') (by omega)⟩,
      arrayStable_var _ _ 41 τ w v h72⟩, arrayStable_var _ _ 41 τ w v h55⟩
    have := hsm (t' + 1) t (by omega) (by omega)
    have := hsm t' (t' + 1) (by omega) (by omega)
    omega
  have bentry : ∀ τ k x, k < 7 → Base τ → Base (τ.write 42 (8 * (i + 1) + k) x) := by
    intro τ k x hk h
    obtain ⟨⟨⟨hG', ⟨⟨h52, h53⟩, hR⟩, hE'⟩, h72⟩, h55⟩ := h
    refine ⟨⟨⟨hf.arrays 40 (by omega) τ _ x hG', ⟨⟨arrayStable_var _ _ 40 τ _ x h52,
      arrayStable_var _ _ 40 τ _ x h53⟩, fun t' ht' =>
        recordRows_write_other (hR t' ht') (by omega) _ x⟩,
      fun t' ht' => levelEntry_write (hE' t' ht') ?_⟩,
      arrayStable_var _ _ 40 τ _ x h72⟩, arrayStable_var _ _ 40 τ _ x h55⟩
    right
    left
    omega
  let AL0 := CutList 50 p1 0 f (fun _ => False)
  let X0 := fun τ : State => (G τ ∧ Old τ) ∧ τ.arrays 1 172 = t
  have s1 : Triple Q base (.assign 155 (.var 140 - .var 172)) (fun τ => X0 τ ∧ AL0 τ)
      (fun τ => Base τ ∧ AL0 τ) 50 := by
    refine (Triple.assign fun τ h => ?_).mono (fun _ h => h) (fun _ h => h)
      (by simp [Expression.length])
    obtain ⟨⟨⟨hG', ⟨⟨h52, h53⟩, hR⟩, hE'⟩, h72⟩, hA⟩ := h
    have hv : (Term.var 140 - .var 172).val Q base τ = ((i + 1 : ℕ) : ℤ) := by
      rw [Term.val_sub_nat (Term.val_var_nat (hf.top τ hG')) (Term.val_var_nat h72) ht.le
        (by omega), hi]
    rw [hv]
    exact ⟨⟨⟨⟨hf.vars 155 (by unfold DescentVar; omega) τ _ hG',
      ⟨⟨(write_var_ne (by decide) _).trans h52, (write_var_ne (by decide) _).trans h53⟩,
        fun t' ht' => recordRows_write_var (hR t' ht') _ _⟩,
      fun t' ht' => levelEntry_write (hE' t' ht') (by omega)⟩,
      (write_var_ne (by decide) _).trans h72⟩, write_var_self _ _ _⟩,
      hA.write_var (by decide) _⟩
  have hL2 : LevelInput Λ B (lev Λ R) Q base (fun τ => Base τ ∧ AL0 τ) :=
    hf.level.of (fun τ h => h.1.1.1.1) (fun k hk => (bv k (by unfold DescentVar; omega)
      (by omega) (by omega) (by omega) (by omega)).and (varStable_cutList (by omega)))
      ((ba 52 (by omega)).and (arrayStable_cutList (by decide)))
  have s2 := triple_levelSetup (m := i + 1) hL2 hb.sizes (fun τ h => h.1.2) (by omega)
    (show i + 1 - 1 < lev Λ R by omega) (hb.chain i (by omega)) hp1 hp2
  let F3 := fun τ : State => ((Base τ ∧ AL0 τ) ∧ TableLevel d B (i + 1) τ) ∧
    LevelParams Λ (i + 1) τ
  have f3v : ∀ k, DescentVar k → k ≠ 152 → k ≠ 153 → k ≠ 155 → k ≠ 172 → k ≠ 150 →
      k ≠ 103 → k ≠ 106 → k ≠ 164 → k ≠ 72 → k ≠ 165 → k ≠ 162 → k ≠ 161 →
      VarStable F3 k := fun k hk h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
    (((bv k hk h1 h2 h3 h4).and (varStable_cutList h5)).and
      (varStable_tableLevel h6 h7)).and (varStable_levelParams ⟨h8, h9, h10, h11, h12⟩)
  have s3 := triple_tauLevel (Q := Q) (base := base) (F := F3) (D := d) (i := i)
    (fun k h1 h2 => f3v k (by unfold DescentVar; omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)) hb.tauQ (by omega) (fun τ h => h.2.1)
  let H4 := fun τ : State => F3 τ ∧ τ.arrays 1 180 = (tau i : ℤ)
  have h4e : ∀ τ k x, k < 7 → H4 τ → H4 (τ.write 42 (8 * (i + 1) + k) x) := by
    intro τ k x hk h
    exact ⟨⟨⟨⟨bentry τ k x hk h.1.1.1.1, arrayStable_cutList (by decide) τ _ x h.1.1.1.2⟩,
      arrayStable_tableLevel τ _ x h.1.1.2⟩, arrayStable_levelParams τ _ x h.1.2⟩,
      arrayStable_var _ _ 40 τ _ x h.2⟩
  have h4155 : ∀ τ, H4 τ → τ.arrays 1 155 = ((i + 1 : ℕ) : ℤ) := fun τ h => h.1.1.1.1.2
  have eh := triple_entryHead (Q := Q) (base := base) (H := H4) (m := i + 1) (p0 := p0) (p1 := p1)
    (fun τ k x _ hk h => h4e τ k x (by omega) h) h4155 (fun τ h => h.1.1.1.1.1.1.2.1.1.1)
    (fun τ h => h.1.1.1.1.1.1.2.1.1.2) hp01 (by omega)
  let H5 := fun τ : State => (H4 τ ∧ τ.arrays 42 (8 * (i + 1)) = p0) ∧
    τ.arrays 42 (8 * (i + 1) + 1) = ((p1 - p0 : ℕ) : ℤ)
  have em := triple_entryMiddle (Q := Q) (base := base) (H := H5) (m := i + 1) (Λ := Λ)
    (fun τ k x h1 h2 h => ⟨⟨h4e τ k x (by omega) h.1.1, by
      rw [State.write_arrays, ite_eq_right (by omega)]; exact h.1.2⟩, by
      rw [State.write_arrays, ite_eq_right (by omega)]; exact h.2⟩)
    (fun τ h => h4155 τ h.1.1) (fun τ h => h.1.1.1.2) (fun τ h => h.1.1.2) (by omega) hp3
  let H6 := fun τ : State => ((H5 τ ∧ τ.arrays 42 (8 * (i + 1) + 2) = cl Λ (i + 1 - 1)) ∧
      τ.arrays 42 (8 * (i + 1) + 3) = ((tau (i + 1 - 1) * cl Λ (i + 1 - 1) : ℕ) : ℤ)) ∧
      τ.arrays 42 (8 * (i + 1) + 4) = ((pv (cv Λ) (i + 1 - 1) : Fin d) : ℕ)
  have cell : ∀ (τ : State) (x : ℤ) (k k' : ℕ) (v : ℤ), k' < 5 → 5 ≤ k → k < 7 →
      τ.arrays 42 (8 * (i + 1) + k') = v →
      (τ.write 42 (8 * (i + 1) + k) x).arrays 42 (8 * (i + 1) + k') = v := by
    intro τ x k k' v h1 h2 h3 h
    rw [State.write_arrays, ite_eq_right (by omega)]
    exact h
  have et := triple_entryTail (Q := Q) (base := base) (H := H6) (m := i + 1) (B := B)
    (fun τ k x h1 h2 h => ⟨⟨⟨⟨⟨h4e τ k x (by omega) h.1.1.1.1.1, cell τ x k 0 _ (by omega) h1 h2
      h.1.1.1.1.2⟩, cell τ x k 1 _ (by omega) h1 h2 h.1.1.1.2⟩, cell τ x k 2 _ (by omega) h1 h2
      h.1.1.2⟩, cell τ x k 3 _ (by omega) h1 h2 h.1.2⟩, cell τ x k 4 _ (by omega) h1 h2 h.2⟩)
    (fun τ h => h4155 τ h.1.1.1.1.1) (fun τ h => h.1.1.1.1.1.1.1.2) (by omega)
  let G5 := fun τ : State => ((((Base τ ∧ TableLevel d B (i + 1) τ) ∧ LevelParams Λ (i + 1) τ) ∧
    τ.arrays 1 180 = (tau i : ℤ)) ∧ LevelEntry Λ B p0 (p1 - p0) (i + 1) τ)
  have toG5 : ∀ τ, ((H6 τ ∧ τ.arrays 42 (8 * (i + 1) + 5) = tableOffset d B (i + 1)) ∧
      τ.arrays 42 (8 * (i + 1) + 6) = reductionRadius d B (i + 1)) → G5 τ ∧ AL0 τ := by
    intro τ h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hB, hA⟩, hT⟩, hP⟩, h180⟩, c0⟩, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩ := h
    exact ⟨⟨⟨⟨⟨hB, hT⟩, hP⟩, h180⟩, levelEntry_of_cells c0 c1 c2 c3 c4 c5 c6⟩, hA⟩
  have g5v : ∀ k, DescentVar k → k ≠ 152 → k ≠ 153 → k ≠ 155 → k ≠ 172 → k ≠ 103 → k ≠ 106 →
      k ≠ 164 → k ≠ 72 → k ≠ 165 → k ≠ 162 → k ≠ 161 → k ≠ 180 → VarStable G5 k :=
    fun k hk h1 h2 h3 h4 h6 h7 h8 h9 h10 h11 h12 h13 τ v h =>
      ⟨⟨⟨⟨bv k hk h1 h2 h3 h4 τ v h.1.1.1.1, varStable_tableLevel h6 h7 τ v h.1.1.1.2⟩,
        varStable_levelParams ⟨h8, h9, h10, h11, h12⟩ τ v h.1.1.2⟩,
        (write_var_ne (Ne.symm h13) v).trans h.1.2⟩, levelEntry_write h.2 (by omega)⟩
  have g5a : ∀ b, b = 50 ∨ (52 ≤ b ∧ b ≤ 55) → ArrayStable G5 b :=
    fun b hb' τ w v h => ⟨⟨⟨⟨ba b hb' τ w v h.1.1.1.1, arrayStable_tableLevel τ w v h.1.1.1.2⟩,
      arrayStable_levelParams τ w v h.1.1.2⟩, arrayStable_var _ _ _ τ w v h.1.2⟩,
      levelEntry_write h.2 (by omega)⟩
  have g5r : ∀ τ w v, 3 * p0 ≤ w → G5 τ → G5 (τ.write 43 w v) :=
    fun τ w v hw h => ⟨⟨⟨⟨brec τ w v hw h.1.1.1.1,
      arrayStable_tableLevel (b := 41) τ w v h.1.1.1.2⟩,
      arrayStable_levelParams (b := 41) τ w v h.1.1.2⟩, arrayStable_var _ _ 41 τ w v h.1.2⟩,
      levelEntry_write h.2 (by omega)⟩
  have hpass : PassInput Λ 50 (i + 1) B L p0 p1 Q base G5 :=
    { dim := fun τ h => hf.level.dim τ h.1.1.1.1.1.1.1
      first := fun τ h => h.1.1.1.1.1.1.2.1.1.1
      offset := fun τ h => h.1.1.1.2.1
      radius := fun τ h => h.1.1.1.2.2
      table := fun τ h => hf.tables τ h.1.1.1.1.1.1.1 (i + 1) (by omega)
      shift := fun τ h => by rw [hL]; exact h.1.1.2.2.2.1
      vars := fun k hk => g5v k (by unfold DescentVar; omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)
      arrays := fun b hb' => g5a b (by omega)
      last := fun τ h => h.1.1.1.1.1.1.2.1.1.2
      more := fun k hk => g5v k (by unfold DescentVar; omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)
      slots := fun b hb' => g5a b (by omega)
      cuts := g5a 50 (by omega)
      records := g5r
      ne := by decide }
  have hexp : ExpandInput Λ 50 i (kD d) Q base G5 :=
    { dim := fun τ h => hf.level.dim τ h.1.1.1.1.1.1.1
      level := fun τ h => h.1.1.2.1
      rows := fun τ h m hm t' => hf.heights τ h.1.1.1.1.1.1.1 m (by omega) t'
      pivot := fun τ h => h.1.1.2.2.2.2.2
      top := fun τ h => h.1.1.2.2.2.2.1
      width := fun τ h => hf.width τ h.1.1.1.1.1.1.1
      count := fun τ h => hf.count τ h.1.1.1.1.1.1.1
      vars := fun k hk => g5v k (by unfold DescentVar; omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)
      arrays := fun b hb' => g5a b (by omega)
      cuts := g5a 50 (by omega)
      ne := by decide }
  have hrows : ∀ u, p0 ≤ u → u < p1 → nrm (f u).1 ≤ reductionRadius d B (i + 1) ∧
      (f u).2.2.natAbs ≤ θ ∧ nrm (redS Λ (i + 1) (f u).1) ≤ Y := by
    intro u h1 h2
    have hm := (hD.segs t le_rfl).mem (u := u) (by omega) (by omega)
    have := hb.rows t ht.le (f u) hm
    rwa [hi] at this
  have pass := triple_levelPass (Λ := Λ) (G := G5) (a := 50) (i := i) (K := kD d) (B := B)
    (L := L) (p0 := p0) (p1 := p1) (c := 0) (θ := θ) (Y := Y) (H := H) (f0 := f)
    (P := fun _ => False) hpass hexp
    (passBounds_of hb.sizes hid (by rw [hL]; exact hp4)
      ⟨by omega, lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hc1⟩)
    hp6 hp5 hp01 hrows (le_trans (Nat.mul_le_mul_right _ (by rw [hEd]; omega)) hc1.le)
  let RR := RecordRows p0 (p1 - p0) (segmentRecords Λ (i + 1) L p0 f)
  have hexp6 : ExpandInput Λ 50 i (kD d) Q base (fun τ => G5 τ ∧ RR τ) :=
    hexp.and (fun _ _ => varStable_recordRows) (fun b hb' => arrayStable_recordRows (by omega))
      (arrayStable_recordRows (by decide))
  let P1 := fun e : Cut d => False ∨ ∃ u, p0 ≤ u ∧ u < p1 ∧
    e ∈ expand Λ i (kD d) (nrmA Λ (i + 1) (f u))
  have br := triple_baseRow (G := fun τ => G5 τ ∧ RR τ) (a := 50) (i := i) (K := kD d)
    (s := p1) (c := 0 + (p1 - p0) * ((2 * kD d + 1) * (qB d + 3))) (f0 := f) (P := P1)
    hexp6 hp6 hp5 (le_trans (Nat.mul_le_mul_right _ (by rw [hEd]; omega)) hc1.le)
  let ALf := CutList 50 p1 (0 + (p1 - p0) * ((2 * kD d + 1) * (qB d + 3)) + qB d) f
    (fun e => P1 e ∨ e ∈ baseA Λ i)
  let Keep := fun τ : State => ((((((G τ ∧ ∀ t' < t, RecordRows (s t') (s (t' + 1) - s t')
      (segmentRecords Λ (l - t') (levelLength Λ (l - t')) (s t') f) τ) ∧
    ∀ t' < t, LevelEntry Λ B (s t') (s (t' + 1) - s t') (l - t') τ) ∧
    LevelEntry Λ B p0 (p1 - p0) (i + 1) τ) ∧ RR τ) ∧ ALf τ) ∧ τ.arrays 1 172 = t)
  have keepv : ∀ k, k = 152 ∨ k = 153 → VarStable Keep k := by
    intro k hk τ v h
    obtain ⟨⟨⟨⟨⟨⟨hG', hR⟩, hE'⟩, hL'⟩, hRR⟩, hA⟩, h72⟩ := h
    exact ⟨⟨⟨⟨⟨⟨hf.vars k (by unfold DescentVar; omega) τ v hG',
      fun t' ht' => recordRows_write_var (hR t' ht') k v⟩,
      fun t' ht' => levelEntry_write (hE' t' ht') (by omega)⟩, levelEntry_write hL' (by omega)⟩,
      recordRows_write_var hRR k v⟩, hA.write_var (by omega) v⟩,
      (write_var_ne (by omega) v).trans h72⟩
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
  have toKeep : ∀ τ, ((G5 τ ∧ RR τ) ∧ ALf τ) → Keep τ ∧ τ.arrays 1 153 = p1 := by
    intro τ h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hG', ⟨⟨h52, h53⟩, hR⟩, hE'⟩, h72⟩, h55⟩, hT⟩, hP⟩, h180⟩, hLE⟩, hRR⟩, hA⟩ := h
    exact ⟨⟨⟨⟨⟨⟨⟨hG', hR⟩, hE'⟩, hLE⟩, hRR⟩, hA⟩, h72⟩, h53⟩
  have main := s1.seq (s2.seq (s3.seq ((eh.seq (em.seq (et.mono (fun _ h => h) toG5 le_rfl))).seq
    (pass.seq ((br.mono (fun τ h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩) toKeep le_rfl).seq
      (a152.seq a153))))))
  have pre0 : X0 σ ∧ AL0 σ := by
    refine ⟨⟨⟨hG, ⟨⟨?_, ?_⟩, hD.records⟩, hD.entries⟩, h172⟩, ?_⟩
    · rw [← hp0]; exact hD.first
    · rw [← hp1']; exact hD.last
    · show CutList 50 p1 0 f (fun _ => False) σ
      rw [← hp1']; exact hD.rows
  obtain ⟨hpost, hcost⟩ := main σ pre0
  refine ⟨?_, le_trans hcost ?_⟩
  · obtain ⟨⟨⟨⟨⟨⟨⟨⟨hG', hR⟩, hE'⟩, hLE⟩, hRR⟩, hA⟩, h72⟩, h52⟩, h53⟩ := hpost
    obtain ⟨f', top, htop1, htop2, hf0, hmem, hAL'⟩ := hA.exists_empty_suffix
    obtain ⟨top', h150, htop3, htop4⟩ := hAL'.top_le
    have htop : top' = top := by omega
    subst htop
    let s' := fun u => if u ≤ t + 1 then s u else top'
    have hs1 : ∀ u, u ≤ t + 1 → s' u = s u := fun u hu => ite_eq_left hu
    have hs2 : s' (t + 1 + 1) = top' := ite_eq_right (by omega)
    have hagree : ∀ u, u < p1 → f' u = f u := hf0
    refine ⟨hG', f', s', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [hs1 0 (by omega)]
      exact hD.zero
    · intro t' ht'
      rcases Nat.lt_or_eq_of_le ht' with h' | h'
      · rw [hs1 t' (by omega), hs1 (t' + 1) (by omega)]
        exact hD.mono t' (by omega)
      · subst h'
        rw [hs1 (t + 1) le_rfl, hs2, hp1']
        exact htop1
    · intro t' ht'
      rcases Nat.lt_or_eq_of_le ht' with h' | h'
      · rw [hs1 t' (by omega), hs1 (t' + 1) (by omega)]
        refine (hD.segs t' (by omega)).congr fun u h1 h2 => hagree u ?_
        have := hsm (t' + 1) (t + 1) (by omega) le_rfl
        omega
      · subst h'
        rw [hs1 (t + 1) le_rfl, hs2, hp1']
        intro e
        rw [hmem e]
        have hseg : SegmentIs f p0 p1 (cutsAt Λ l A t) := by
          rw [← hp0, ← hp1']; exact hD.segs t le_rfl
        rw [segment_succ hseg e, cutsAt_succ, show l - t - 1 = i by omega]
    · rw [hs2]
      exact hAL'
    · rw [hs1 (t + 1) le_rfl, hp1']
      exact h52
    · rw [hs2]
      exact h53.trans h150
    · intro t' ht'
      rcases Nat.lt_succ_iff_lt_or_eq.1 ht' with h' | h'
      · rw [hs1 t' (by omega), hs1 (t' + 1) (by omega)]
        refine recordRows_congr (hR t' h') fun u hu => ?_
        simp only [segmentRecords]
        rw [hagree _ (by have := hsm (t' + 1) (t + 1) (by omega) le_rfl; omega)]
      · subst t'
        rw [hs1 t (by omega), hs1 (t + 1) le_rfl, hp0, hp1', hi, hLd]
        refine recordRows_congr hRR fun u hu => ?_
        simp only [segmentRecords]
        rw [hagree _ (by omega)]
    · intro t' ht'
      rcases Nat.lt_succ_iff_lt_or_eq.1 ht' with h' | h'
      · rw [hs1 t' (by omega), hs1 (t' + 1) (by omega)]
        exact hE' t' h'
      · subst t'
        rw [hs1 t (by omega), hs1 (t + 1) le_rfl, hp0, hp1', hi]
        exact hLE
    · rw [hs2]
      have h1 : (p1 - p0) * ((2 * kD d + 1) * (qB d + 3)) ≤ cap t * E := by
        rw [hEd]; exact Nat.mul_le_mul_right _ (by omega)
      have h2 : cap t * (E + 1) = cap t * E + cap t := by ring
      rw [hsucc, hEd, h2]
      omega
  · have hN : passCost d (kD d) (p1 - p0) ≤ passCost d (kD d) (cap l) := by
      unfold passCost
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
    simp only [stepCost]
    omega

end B0180.Ram
