module

public import B0180.Algorithm.ExpandRow

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open Finset

variable {d Q base : ℕ} [NeZero d] {Λ : AddSubgroup (Fin d → ℤ)}

def RecordAt (w : ℕ) (c : Fin d × ℤ × ℤ) (σ : State) : Prop :=
  σ.arrays 43 (3 * w) = (c.1.1 : ℤ) ∧ σ.arrays 43 (3 * w + 1) = c.2.1 ∧
    σ.arrays 43 (3 * w + 2) = c.2.2

omit [NeZero d] in
theorem recordRows_write_var {st ln : ℕ} {R : ℕ → Fin d × ℤ × ℤ} {σ : State}
    (h : RecordRows st ln R σ) (k : ℕ) (v : ℤ) : RecordRows st ln R (σ.write 1 k v) := by
  intro u hu
  obtain ⟨h1, h2, h3⟩ := h u hu
  have e : ∀ i', (σ.write 1 k v).arrays 43 i' = σ.arrays 43 i' := fun i' => by
    rw [State.write_arrays, ite_eq_right (by omega)]
  rw [e, e, e]
  exact ⟨h1, h2, h3⟩

omit [NeZero d] in
theorem recordRows_write_other {st ln b : ℕ} {R : ℕ → Fin d × ℤ × ℤ} {σ : State}
    (h : RecordRows st ln R σ) (hb : b ≠ 41) (i : ℕ) (v : ℤ) :
    RecordRows st ln R (σ.write (b + 2) i v) := by
  intro u hu
  obtain ⟨h1, h2, h3⟩ := h u hu
  have e : ∀ i', (σ.write (b + 2) i v).arrays 43 i' = σ.arrays 43 i' := fun i' => by
    rw [State.write_arrays, ite_eq_right (by omega)]
  rw [e, e, e]
  exact ⟨h1, h2, h3⟩

omit [NeZero d] in
theorem varStable_recordRows {st ln k : ℕ} {R : ℕ → Fin d × ℤ × ℤ} :
    VarStable (RecordRows st ln R) k := fun _ v h => recordRows_write_var h k v

omit [NeZero d] in
theorem arrayStable_recordRows {st ln b : ℕ} {R : ℕ → Fin d × ℤ × ℤ} (hb : b ≠ 41) :
    ArrayStable (RecordRows st ln R) b := fun _ i v h => recordRows_write_other h hb i v

omit [NeZero d] in
theorem recordRows_write_high {st ln w : ℕ} {R : ℕ → Fin d × ℤ × ℤ} {σ : State}
    (h : RecordRows st ln R σ) (hw : 3 * (st + ln) ≤ w) (v : ℤ) :
    RecordRows st ln R (σ.write 43 w v) := by
  intro u hu
  obtain ⟨h1, h2, h3⟩ := h u hu
  have e : ∀ i', i' < 3 * (st + ln) → (σ.write 43 w v).arrays 43 i' = σ.arrays 43 i' :=
    fun i' hi => by rw [State.write_arrays, ite_eq_right (by omega)]
  rw [e _ (by omega), e _ (by omega), e _ (by omega)]
  exact ⟨h1, h2, h3⟩

omit [NeZero d] in
theorem RecordRows.succ {st ln : ℕ} {R : ℕ → Fin d × ℤ × ℤ} {σ : State}
    (h : RecordRows st ln R σ) (h' : RecordAt (st + ln) (R ln) σ) :
    RecordRows st (ln + 1) R σ := by
  intro u hu
  rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hu | hu
  · exact h u hu
  · subst hu
    exact h'

omit [NeZero d] in
theorem recordRows_zero (st : ℕ) (R : ℕ → Fin d × ℤ × ℤ) (σ : State) : RecordRows st 0 R σ :=
  fun _ h => absurd h (Nat.not_lt_zero _)

def recordRow : Command :=
  .seq (.put 41 (3 * .var 170) (.var 156))
    (.seq (.put 41 (3 * .var 170 + 1) (.var 157 - .get 53 (.var 156) - .var 165))
      (.put 41 (3 * .var 170 + 2) (.var 157 - .get 53 (.var 156) + .var 165)))

theorem triple_recordRow {H : State → Prop} {m L u θ Y : ℕ} {e : Cut d}
    (hu : ∀ σ, H σ → σ.arrays 1 170 = u) (hq : ∀ σ, H σ → σ.arrays 1 156 = (e.2.1.1 : ℤ))
    (ht : ∀ σ, H σ → σ.arrays 1 157 = e.2.2)
    (hy : ∀ σ, H σ → Slot d 53 (redS Λ m e.1) σ)
    (hs : ∀ σ, H σ → σ.arrays 1 165 = ((sgB d * L : ℕ) : ℤ))
    (hrec : ∀ σ w v, 3 * u ≤ w → H σ → H (σ.write 43 w v))
    (hθ : e.2.2.natAbs ≤ θ) (hY : nrm (redS Λ m e.1) ≤ Y)
    (hQ : θ + Y + sgB d * L ≤ Q) (hu3 : 3 * u + 3 ≤ Q) (hdQ : d < Q) :
    Triple Q base recordRow H (fun σ => H σ ∧ RecordAt u (cutRecord Λ m L e) σ) 400 := by
  have hyq : |redS Λ m e.1 e.2.1| ≤ (Y : ℤ) := entry_le hY _
  have hth : |e.2.2| ≤ (θ : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast hθ
  have hQ' : (θ : ℤ) + Y + ((sgB d * L : ℕ) : ℤ) ≤ Q := by exact_mod_cast hQ
  have hS : (0 : ℤ) ≤ ((sgB d * L : ℕ) : ℤ) := by positivity
  have base0 : ∀ σ, H σ → (3 * Term.var 170).val Q base σ = ((3 * u : ℕ) : ℤ) := fun σ h =>
    Term.val_mul_nat (Term.val_ofNat 3) (Term.val_var_nat (hu σ h)) (by omega)
  have base1 : ∀ σ, H σ → (3 * Term.var 170 + 1).val Q base σ = ((3 * u + 1 : ℕ) : ℤ) :=
    fun σ h => Term.val_add_nat (base0 σ h) (Term.val_ofNat 1) (by omega)
  have base2 : ∀ σ, H σ → (3 * Term.var 170 + 2).val Q base σ = ((3 * u + 2 : ℕ) : ℤ) :=
    fun σ h => Term.val_add_nat (base0 σ h) (Term.val_ofNat 2) (by omega)
  have diff : ∀ σ, H σ → (Term.var 157 - .get 53 (.var 156)).val Q base σ =
      e.2.2 - redS Λ m e.1 e.2.1 := by
    intro σ h
    refine val_sub_int (val_var_int (ht σ h)) (val_get_slot (hy σ h) (hq σ h) hdQ) ?_
    rw [abs_le] at hyq hth ⊢
    constructor <;> linarith
  have low : ∀ σ, H σ → (Term.var 157 - .get 53 (.var 156) - .var 165).val Q base σ =
      (cutRecord Λ m L e).2.1 := by
    intro σ h
    refine (val_sub_int (diff σ h) (val_var_int (hs σ h)) ?_).trans rfl
    rw [abs_le] at hyq hth ⊢
    constructor <;> linarith
  have high : ∀ σ, H σ → (Term.var 157 - .get 53 (.var 156) + .var 165).val Q base σ =
      (cutRecord Λ m L e).2.2 := by
    intro σ h
    refine (val_add_int (diff σ h) (val_var_int (hs σ h)) ?_).trans rfl
    rw [abs_le] at hyq hth ⊢
    constructor <;> linarith
  let H1 := fun σ => H σ ∧ σ.arrays 43 (3 * u) = ((cutRecord Λ m L e).1.1 : ℤ)
  have p1 : Triple Q base (.put 41 (3 * .var 170) (.var 156)) H H1 60 := by
    refine (Triple.put fun σ h => ?_).mono (fun _ h => h) (fun _ h => h)
      (by simp [Expression.length])
    rw [base0 σ h, emod_nat (by omega), Term.val_var]
    refine ⟨hrec σ _ _ le_rfl h, ?_⟩
    rw [State.write_arrays, ite_eq_left ⟨rfl, rfl⟩, hq σ h]
    rfl
  let H2 := fun σ => H1 σ ∧ σ.arrays 43 (3 * u + 1) = (cutRecord Λ m L e).2.1
  have p2 : Triple Q base (.put 41 (3 * .var 170 + 1) (.var 157 - .get 53 (.var 156) - .var 165))
      H1 H2 170 := by
    refine (Triple.put fun σ h => ?_).mono (fun _ h => h) (fun _ h => h)
      (by simp [Expression.length])
    rw [base1 σ h.1, emod_nat (by omega), low σ h.1]
    refine ⟨⟨hrec σ _ _ (by omega) h.1, ?_⟩, ?_⟩
    · rw [State.write_arrays, ite_eq_right (by omega)]
      exact h.2
    · rw [State.write_arrays, ite_eq_left ⟨rfl, rfl⟩]
  have p3 : Triple Q base (.put 41 (3 * .var 170 + 2) (.var 157 - .get 53 (.var 156) + .var 165))
      H2 (fun σ => H σ ∧ RecordAt u (cutRecord Λ m L e) σ) 170 := by
    refine (Triple.put fun σ h => ?_).mono (fun _ h => h) (fun _ h => h)
      (by simp [Expression.length])
    rw [base2 σ h.1.1, emod_nat (by omega), high σ h.1.1]
    refine ⟨hrec σ _ _ (by omega) h.1.1, ?_, ?_, ?_⟩
    · rw [State.write_arrays, ite_eq_right (by omega)]
      exact h.1.2
    · rw [State.write_arrays, ite_eq_right (by omega)]
      exact h.2
    · rw [State.write_arrays, ite_eq_left ⟨rfl, rfl⟩]
  exact (p1.seq (p2.seq p3)).mono (fun _ h => h) (fun _ h => h) (by omega)

def rowHead (a : ℕ) : Command :=
  .seq (.assign 170 (.var 152 + .var 158))
    (.seq (loadCut a) (.seq (lookupCommand 23 52 53) recordRow))

def rowCost (d : ℕ) := 1200 + d * 900

structure HeadInput (Λ : AddSubgroup (Fin d → ℤ)) (m B L p0 : ℕ) (Q base : ℕ)
    (G : State → Prop) : Prop where
  dim : ∀ σ, G σ → inputDim.val Q base σ = d
  first : ∀ σ, G σ → σ.arrays 1 152 = p0
  offset : ∀ σ, G σ → σ.arrays 1 103 = tableOffset d B m
  radius : ∀ σ, G σ → σ.arrays 1 106 = reductionRadius d B m
  table : ∀ σ, G σ → VectorTable 23 (tableOffset d B m) (reductionRadius d B m) (redS Λ m) σ
  shift : ∀ σ, G σ → σ.arrays 1 165 = ((sgB d * L : ℕ) : ℤ)
  vars : ∀ k, k = 70 ∨ k = 101 ∨ k = 102 ∨ k = 156 ∨ k = 157 ∨ k = 170 → VarStable G k
  arrays : ∀ b, b = 52 ∨ b = 53 → ArrayStable G b

theorem HeadInput.and {m B L p0 : ℕ} {G X : State → Prop}
    (h : HeadInput Λ m B L p0 Q base G)
    (hv : ∀ k, k = 70 ∨ k = 101 ∨ k = 102 ∨ k = 156 ∨ k = 157 ∨ k = 170 → VarStable X k)
    (ha : ∀ b, b = 52 ∨ b = 53 → ArrayStable X b) :
    HeadInput Λ m B L p0 Q base (fun σ => G σ ∧ X σ) :=
  ⟨fun σ h' => h.dim σ h'.1, fun σ h' => h.first σ h'.1, fun σ h' => h.offset σ h'.1,
    fun σ h' => h.radius σ h'.1, fun σ h' => h.table σ h'.1, fun σ h' => h.shift σ h'.1,
    fun k hk => (h.vars k hk).and (hv k hk), fun b hb => (h.arrays b hb).and (ha b hb)⟩

structure PassBounds (d m B p1 θ Y S Q : ℕ) : Prop where
  dim : d * d + d < Q
  radius : 2 * reductionRadius d B m + 1 ≤ Q
  table : (tableOffset d B m + (2 * reductionRadius d B m + 1) ^ d) * d + d < Q
  count : (2 * reductionRadius d B m + 1) ^ d ≤ Q
  record : θ + Y + S ≤ Q
  rows : 3 * p1 + 3 ≤ Q ∧ (p1 + 1) * (d + 2) < Q

theorem triple_rowHead {H : State → Prop} {a m B L p0 p1 j θ Y : ℕ} {e : Cut d}
    (hp : HeadInput Λ m B L p0 Q base H) (hb : PassBounds d m B p1 θ Y (sgB d * L) Q)
    (h158 : ∀ σ, H σ → σ.arrays 1 158 = j) (hj : p0 + j < p1)
    (hrow : ∀ σ, H σ → RowIs a (p0 + j) e σ)
    (hrec : ∀ σ w v, 3 * (p0 + j) ≤ w → H σ → H (σ.write 43 w v))
    (hR : nrm e.1 ≤ reductionRadius d B m) (hθ : e.2.2.natAbs ≤ θ)
    (hY : nrm (redS Λ m e.1) ≤ Y) :
    Triple Q base (rowHead a) H
      (fun σ => ((((H σ ∧ σ.arrays 1 170 = ((p0 + j : ℕ) : ℤ)) ∧ Slot d 52 e.1 σ) ∧
        σ.arrays 1 156 = (e.2.1.1 : ℤ)) ∧ σ.arrays 1 157 = e.2.2) ∧
        Slot d 53 (redS Λ m e.1) σ ∧ RecordAt (p0 + j) (cutRecord Λ m L e) σ) (rowCost d) := by
  have hdQ := hb.dim
  obtain ⟨hr1, hr2⟩ := hb.rows
  let H0 := fun σ => H σ ∧ σ.arrays 1 170 = ((p0 + j : ℕ) : ℤ)
  have as : Triple Q base (.assign 170 (.var 152 + .var 158)) H H0 50 := by
    refine (Triple.assign fun σ h => ⟨hp.vars 170 (by decide) σ _ h, ?_⟩).mono (fun _ h => h)
      (fun _ h => h) (by simp [Expression.length])
    rw [write_var_self]
    exact Term.val_add_nat (Term.val_var_nat (hp.first σ h)) (Term.val_var_nat (h158 σ h))
      (by omega)
  have v0 : ∀ k, k = 70 ∨ k = 101 ∨ k = 102 ∨ k = 156 ∨ k = 157 → VarStable H0 k :=
    fun k hk => (hp.vars k (by omega)).and (varStable_var (by omega) _)
  have a0 : ∀ b, b = 52 ∨ b = 53 → ArrayStable H0 b :=
    fun b hb' => (hp.arrays b hb').and (arrayStable_var _ _ _)
  have ld := triple_loadCut (G := H0) (a := a) (u := p0 + j) (e := e) (v0 70 (by decide))
    (v0 156 (by decide)) (v0 157 (by decide)) (a0 52 (by decide)) (fun σ h => hp.dim σ h.1)
    (fun σ h => h.2) (fun σ h => hrow σ h.1)
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hr2)
  let H1 := fun σ => ((H0 σ ∧ Slot d 52 e.1 σ) ∧ σ.arrays 1 156 = (e.2.1.1 : ℤ)) ∧
    σ.arrays 1 157 = e.2.2
  have v1 : ∀ k, k = 70 ∨ k = 101 ∨ k = 102 → VarStable H1 k := fun k hk =>
    (((v0 k (by omega)).and (varStable_slot _ _ _)).and (varStable_var (by omega) _)).and
      (varStable_var (by omega) _)
  have a1 : ArrayStable H1 53 := (((a0 53 (by decide)).and (arrayStable_slot (by decide) _)).and
    (arrayStable_var _ _ _)).and (arrayStable_var _ _ _)
  have lk := triple_lookup (F := H1) (a := 23) (b := 52) (c := 53) (w := e.1) (f := redS Λ m)
    (v1 70 (by decide)) (v1 101 (by decide)) (v1 102 (by decide)) a1
    (fun σ h => hp.dim σ h.1.1.1.1) (fun σ h => hp.offset σ h.1.1.1.1)
    (fun σ h => hp.radius σ h.1.1.1.1) (fun σ h => hp.table σ h.1.1.1.1) (fun σ h => h.1.1.2)
    hR (by omega) hb.radius hb.table hb.count
  let H2 := fun σ => H1 σ ∧ Slot d 53 (redS Λ m e.1) σ
  have rc := triple_recordRow (base := base) (H := H2) (Λ := Λ) (m := m) (L := L) (u := p0 + j)
    (e := e)
    (θ := θ) (Y := Y) (fun σ h => h.1.1.1.1.2) (fun σ h => h.1.1.2) (fun σ h => h.1.2)
    (fun σ h => h.2) (fun σ h => hp.shift σ h.1.1.1.1.1)
    (fun σ w v hw h => ⟨⟨⟨⟨⟨hrec σ w v hw h.1.1.1.1.1,
      arrayStable_var _ _ 41 σ w v h.1.1.1.1.2⟩, arrayStable_slot (by decide) _ σ w v h.1.1.1.2⟩,
      arrayStable_var _ _ 41 σ w v h.1.1.2⟩, arrayStable_var _ _ 41 σ w v h.1.2⟩,
      arrayStable_slot (by decide) _ σ w v h.2⟩)
    hθ hY hb.record (by omega) (by omega)
  refine (as.seq (ld.seq (lk.seq rc))).mono (fun _ h => h) (fun σ h => ⟨h.1.1, h.1.2, h.2⟩) ?_
  simp only [rowCost]
  omega

structure PassInput (Λ : AddSubgroup (Fin d → ℤ)) (a m B L p0 p1 : ℕ) (Q base : ℕ)
    (G : State → Prop) : Prop extends HeadInput Λ m B L p0 Q base G where
  last : ∀ σ, G σ → σ.arrays 1 153 = p1
  more : ∀ k, k = 150 ∨ k = 158 ∨ k = 159 ∨ k = 160 → VarStable G k
  slots : ∀ b, b = 54 ∨ b = 55 → ArrayStable G b
  cuts : ArrayStable G a
  records : ∀ σ w v, 3 * p0 ≤ w → G σ → G (σ.write 43 w v)
  ne : a ≠ 41 ∧ a ≠ 52 ∧ a ≠ 53 ∧ a ≠ 54 ∧ a ≠ 55

def levelPass (a : ℕ) : Command := .loop 158 (.var 153 - .var 152) (.seq (rowHead a) (expandRow a))

def recordPass (a : ℕ) : Command := .loop 158 (.var 153 - .var 152) (rowHead a)

noncomputable def segmentRecords (Λ : AddSubgroup (Fin d → ℤ)) (m L p0 : ℕ) (f : ℕ → Cut d) :
    ℕ → Fin d × ℤ × ℤ :=
  fun u => cutRecord Λ m L (f (p0 + u))

theorem val_segment {G : State → Prop} {a m B L p0 p1 : ℕ}
    (hp : PassInput Λ a m B L p0 p1 Q base G) (hp01 : p0 ≤ p1) (hQ : p1 ≤ Q) {σ : State}
    (h : G σ) : ((Term.var 153 - .var 152).val Q base σ).toNat = p1 - p0 := by
  rw [Term.val_sub_nat (Term.val_var_nat (hp.last σ h)) (Term.val_var_nat (hp.first σ h)) hp01
    hQ, Int.toNat_natCast]

theorem triple_recordPass {G : State → Prop} {a m B L p0 p1 c θ Y : ℕ} {f0 : ℕ → Cut d}
    {P : Cut d → Prop} (hp : PassInput Λ a m B L p0 p1 Q base G)
    (hb : PassBounds d m B p1 θ Y (sgB d * L) Q) (hp01 : p0 ≤ p1)
    (hrows : ∀ u, p0 ≤ u → u < p1 → nrm (f0 u).1 ≤ reductionRadius d B m ∧
      (f0 u).2.2.natAbs ≤ θ ∧ nrm (redS Λ m (f0 u).1) ≤ Y) :
    Triple Q base (recordPass a) (fun σ => G σ ∧ CutList a p1 c f0 P σ)
      (fun σ => G σ ∧ CutList a p1 c f0 P σ ∧
        RecordRows p0 (p1 - p0) (segmentRecords Λ m L p0 f0) σ)
      (100 + (p1 - p0) * (47 + rowCost d)) := by
  have hdQ := hb.dim
  have hr1 := hb.rows.1
  obtain ⟨n41, n52, n53, n54, n55⟩ := hp.ne
  let I := fun j σ => G σ ∧ CutList a p1 c f0 P σ ∧
    RecordRows p0 j (segmentRecords Λ m L p0 f0) σ
  have step : ∀ j < p1 - p0, Triple Q base (rowHead a) (fun σ => I j σ ∧ σ.arrays 1 158 = j)
      (I (j + 1)) (rowCost d) := by
    intro j hj
    obtain ⟨hR, hθ, hY⟩ := hrows (p0 + j) (by omega) (by omega)
    have hh : HeadInput Λ m B L p0 Q base (fun σ => I j σ ∧ σ.arrays 1 158 = j) :=
      (hp.toHeadInput.and (X := fun σ => CutList a p1 c f0 P σ ∧
        RecordRows p0 j (segmentRecords Λ m L p0 f0) σ)
        (fun k hk => (varStable_cutList (by omega)).and varStable_recordRows)
        (fun b hb' => (arrayStable_cutList (by omega)).and
          (arrayStable_recordRows (by omega)))).and
        (X := fun σ => σ.arrays 1 158 = j) (fun k hk => varStable_var (by omega) _)
        (fun b _ => arrayStable_var _ _ _)
    have head := triple_rowHead (a := a) (p1 := p1) (j := j) (e := f0 (p0 + j)) hh hb
      (fun σ h => h.2) (by omega) (fun σ h => h.1.2.1.old_row (by omega))
      (fun σ w v hw h => ⟨⟨hp.records σ w v (by omega) h.1.1,
        arrayStable_cutList hp.ne.1.symm σ w v h.1.2.1,
        recordRows_write_high h.1.2.2 (by omega) v⟩, arrayStable_var _ _ 41 σ w v h.2⟩)
      hR hθ hY
    exact head.mono (fun _ h => h) (fun σ h => ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2.1,
      h.1.1.1.1.1.1.2.2.succ h.2.2⟩) le_rfl
  have h158 : ∀ j < p1 - p0, VarStable (I j) 158 := fun j _ =>
    (hp.more 158 (by decide)).and ((varStable_cutList (by decide)).and varStable_recordRows)
  refine (Triple.loop_var (N := p1 - p0) (I := I) (fun σ h => val_segment hp hp01 (by omega) h.1)
    (fun σ h => ⟨h.1, h.2, recordRows_zero _ _ _⟩) h158 step).mono (fun _ h => h)
    (fun _ h => h) ?_
  simp only [Term.toExpression_sub, Term.toExpression_var, length_wrapExpression,
    Expression.length]
  omega

theorem ExpandInput.and {a i K : ℕ} {G X : State → Prop} (h : ExpandInput Λ a i K Q base G)
    (hv : ∀ k, k = 70 ∨ k = 150 ∨ k = 160 → VarStable X k)
    (ha : ∀ b, b = 54 ∨ b = 55 → ArrayStable X b) (hx : ArrayStable X a) :
    ExpandInput Λ a i K Q base (fun σ => G σ ∧ X σ) :=
  ⟨fun σ h' => h.dim σ h'.1, fun σ h' => h.level σ h'.1, fun σ h' => h.rows σ h'.1,
    fun σ h' => h.pivot σ h'.1, fun σ h' => h.top σ h'.1, fun σ h' => h.width σ h'.1,
    fun σ h' => h.count σ h'.1, fun k hk => (h.vars k hk).and (hv k hk),
    fun b hb => (h.arrays b hb).and (ha b hb), h.cuts.and hx, h.ne⟩

def passCost (d K N : ℕ) := 100 + N * (47 + (rowCost d + expandCost d K))

theorem triple_levelPass {G : State → Prop} {a i K B L p0 p1 c θ Y H : ℕ} {f0 : ℕ → Cut d}
    {P : Cut d → Prop} (hp : PassInput Λ a (i + 1) B L p0 p1 Q base G)
    (he : ExpandInput Λ a i K Q base G)
    (hb : PassBounds d (i + 1) B p1 θ Y (sgB d * L) Q) (hx : ExpandBounds d i K Y H Q)
    (hH : nrm (hv Λ i) ≤ H) (hp01 : p0 ≤ p1)
    (hrows : ∀ u, p0 ≤ u → u < p1 → nrm (f0 u).1 ≤ reductionRadius d B (i + 1) ∧
      (f0 u).2.2.natAbs ≤ θ ∧ nrm (redS Λ (i + 1) (f0 u).1) ≤ Y)
    (hcap : (p1 + c + (p1 - p0) * ((2 * K + 1) * (qB d + 3))) * (d + 2) ≤ Q) :
    Triple Q base (levelPass a) (fun σ => G σ ∧ CutList a p1 c f0 P σ)
      (fun σ => G σ ∧ CutList a p1 (c + (p1 - p0) * ((2 * K + 1) * (qB d + 3))) f0
        (fun e => P e ∨ ∃ u, p0 ≤ u ∧ u < p1 ∧ e ∈ expand Λ i K (nrmA Λ (i + 1) (f0 u))) σ ∧
        RecordRows p0 (p1 - p0) (segmentRecords Λ (i + 1) L p0 f0) σ)
      (passCost d K (p1 - p0)) := by
  have hdQ := hb.dim
  have hr1 := hb.rows.1
  obtain ⟨n41, n52, n53, n54, n55⟩ := hp.ne
  let I := fun j σ => G σ ∧ CutList a p1 (c + j * ((2 * K + 1) * (qB d + 3))) f0
    (fun e => P e ∨ ∃ u, p0 ≤ u ∧ u < p0 + j ∧ e ∈ expand Λ i K (nrmA Λ (i + 1) (f0 u))) σ ∧
    RecordRows p0 j (segmentRecords Λ (i + 1) L p0 f0) σ
  have step : ∀ j < p1 - p0, Triple Q base (.seq (rowHead a) (expandRow a))
      (fun σ => I j σ ∧ σ.arrays 1 158 = j) (I (j + 1)) (rowCost d + expandCost d K) := by
    intro j hj
    obtain ⟨hR, hθ, hY⟩ := hrows (p0 + j) (by omega) (by omega)
    let e := f0 (p0 + j)
    let Pj := fun e' => P e' ∨ ∃ u, p0 ≤ u ∧ u < p0 + j ∧
      e' ∈ expand Λ i K (nrmA Λ (i + 1) (f0 u))
    have hh : HeadInput Λ (i + 1) B L p0 Q base (fun σ => I j σ ∧ σ.arrays 1 158 = j) :=
      (hp.toHeadInput.and (X := fun σ =>
        CutList a p1 (c + j * ((2 * K + 1) * (qB d + 3))) f0 Pj σ ∧
        RecordRows p0 j (segmentRecords Λ (i + 1) L p0 f0) σ)
        (fun k hk => (varStable_cutList (by omega)).and varStable_recordRows)
        (fun b hb' => (arrayStable_cutList (by omega)).and
          (arrayStable_recordRows (by omega)))).and
        (X := fun σ => σ.arrays 1 158 = j) (fun k hk => varStable_var (by omega) _)
        (fun b _ => arrayStable_var _ _ _)
    have head := triple_rowHead (a := a) (p1 := p1) (j := j) (e := e) hh hb
      (fun σ h => h.2) (by omega) (fun σ h => h.1.2.1.old_row (by omega))
      (fun σ w v hw h => ⟨⟨hp.records σ w v (by omega) h.1.1,
        arrayStable_cutList hp.ne.1.symm σ w v h.1.2.1,
        recordRows_write_high h.1.2.2 (by omega) v⟩, arrayStable_var _ _ 41 σ w v h.2⟩)
      hR hθ hY
    let X := fun σ => ((RecordRows p0 (j + 1) (segmentRecords Λ (i + 1) L p0 f0) σ ∧
      Slot d 53 (redS Λ (i + 1) e.1) σ) ∧ σ.arrays 1 156 = (e.2.1.1 : ℤ)) ∧
      σ.arrays 1 157 = e.2.2
    have hex : ExpandInput Λ a i K Q base (fun σ => G σ ∧ X σ) :=
      he.and (fun k hk => ((varStable_recordRows.and (varStable_slot _ _ _)).and
        (varStable_var (by omega) _)).and (varStable_var (by omega) _))
        (fun b hb' => ((arrayStable_recordRows (by omega)).and (arrayStable_slot (by omega) _)).and
          (arrayStable_var _ _ _) |>.and (arrayStable_var _ _ _))
        (((arrayStable_recordRows hp.ne.1).and (arrayStable_slot hp.ne.2.2.1 _)).and
          (arrayStable_var _ _ _) |>.and (arrayStable_var _ _ _))
    have ex := triple_expandRow (s := p1) (c := c + j * ((2 * K + 1) * (qB d + 3))) (f0 := f0)
      (P := Pj)
      (y := redS Λ (i + 1) e.1) (q := e.2.1) (th := e.2.2) hex
      ((hp.more 159 (by decide)).and (((varStable_recordRows.and (varStable_slot _ _ _)).and
        (varStable_var (by decide) _)).and (varStable_var (by decide) _)))
      hx (fun σ h => h.2.1.1.2) (fun σ h => h.2.1.2) (fun σ h => h.2.2) hY hH
      (le_trans (Nat.mul_le_mul_right _ (by
        have : (j + 1) * ((2 * K + 1) * (qB d + 3)) ≤ (p1 - p0) * ((2 * K + 1) * (qB d + 3)) :=
          Nat.mul_le_mul_right _ (by omega)
        rw [add_one_mul j] at this
        omega)) hcap)
    have key : ∀ e' : Cut d, (Pj e' ∨ e' ∈ expand Λ i K (redS Λ (i + 1) e.1, e.2.1, e.2.2)) ↔
        P e' ∨ ∃ u, p0 ≤ u ∧ u < p0 + (j + 1) ∧ e' ∈ expand Λ i K (nrmA Λ (i + 1) (f0 u)) := by
      intro e'
      constructor
      · rintro ((h | ⟨u, h1, h2, h3⟩) | h)
        · exact Or.inl h
        · exact Or.inr ⟨u, h1, by omega, h3⟩
        · exact Or.inr ⟨p0 + j, by omega, by omega, h⟩
      · rintro (h | ⟨u, h1, h2, h3⟩)
        · exact Or.inl (Or.inl h)
        · rcases Nat.lt_succ_iff_lt_or_eq.1 (show u < p0 + j + 1 by omega) with h' | h'
          · exact Or.inl (Or.inr ⟨u, h1, h', h3⟩)
          · subst h'
            exact Or.inr h3
    exact (head.seq (ex.mono (fun σ h => ⟨⟨h.1.1.1.1.1.1.1, ⟨⟨h.1.1.1.1.1.1.2.2.succ h.2.2,
      h.2.1⟩, h.1.1.2⟩, h.1.2⟩, h.1.1.1.1.1.1.2.1⟩) (fun σ h => ⟨h.1.1, h.2.mono
        (by rw [add_one_mul j]; omega) key, h.1.2.1.1.1⟩) le_rfl)).mono (fun _ h => h)
      (fun _ h => h) le_rfl
  have h158 : ∀ j < p1 - p0, VarStable (I j) 158 := fun j _ =>
    (hp.more 158 (by decide)).and ((varStable_cutList (by decide)).and varStable_recordRows)
  have fin : ∀ σ, I (p1 - p0) σ → G σ ∧
      CutList a p1 (c + (p1 - p0) * ((2 * K + 1) * (qB d + 3))) f0
      (fun e => P e ∨ ∃ u, p0 ≤ u ∧ u < p1 ∧ e ∈ expand Λ i K (nrmA Λ (i + 1) (f0 u))) σ ∧
      RecordRows p0 (p1 - p0) (segmentRecords Λ (i + 1) L p0 f0) σ := by
    intro σ h
    refine ⟨h.1, h.2.1.mono le_rfl fun e => ?_, h.2.2⟩
    rw [show p0 + (p1 - p0) = p1 by omega]
  have start : ∀ σ, G σ ∧ CutList a p1 c f0 P σ → I 0 σ := by
    intro σ h
    refine ⟨h.1, h.2.mono (by omega) fun e => ?_, recordRows_zero _ _ _⟩
    constructor
    · intro h
      exact Or.inl h
    · rintro (h | ⟨u, h1, h2, -⟩)
      · exact h
      · omega
  refine (Triple.loop_var (N := p1 - p0) (I := I) (fun σ h => val_segment hp hp01 (by omega) h.1)
    start h158 step).mono (fun _ h => h) fin ?_
  simp only [passCost, Term.toExpression_sub, Term.toExpression_var, length_wrapExpression,
    Expression.length]
  omega

end B0180.Ram
