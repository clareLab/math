module

public import B0180.Algorithm.LevelTable

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open Finset

variable {d Q base : ℕ} [NeZero d] {Λ : AddSubgroup (Fin d → ℤ)}

def SegmentIs (f : ℕ → Cut d) (p0 p1 : ℕ) (S : Finset (Cut d)) : Prop :=
  ∀ e, (∃ u, p0 ≤ u ∧ u < p1 ∧ f u = e) ↔ e ∈ S

omit [NeZero d] in
theorem SegmentIs.congr {f f' : ℕ → Cut d} {p0 p1 : ℕ} {S : Finset (Cut d)}
    (h : SegmentIs f p0 p1 S) (he : ∀ u, p0 ≤ u → u < p1 → f' u = f u) :
    SegmentIs f' p0 p1 S := by
  intro e
  rw [← h e]
  constructor
  · rintro ⟨u, h1, h2, h3⟩
    exact ⟨u, h1, h2, (he u h1 h2).symm.trans h3⟩
  · rintro ⟨u, h1, h2, h3⟩
    exact ⟨u, h1, h2, (he u h1 h2).trans h3⟩

omit [NeZero d] in
theorem SegmentIs.mem {f : ℕ → Cut d} {p0 p1 u : ℕ} {S : Finset (Cut d)}
    (h : SegmentIs f p0 p1 S) (h1 : p0 ≤ u) (h2 : u < p1) : f u ∈ S :=
  (h (f u)).1 ⟨u, h1, h2, rfl⟩

theorem segment_succ {f : ℕ → Cut d} {p0 p1 i K : ℕ} {S : Finset (Cut d)}
    (h : SegmentIs f p0 p1 S) (e : Cut d) :
    ((False ∨ ∃ u, p0 ≤ u ∧ u < p1 ∧ e ∈ expand Λ i K (nrmA Λ (i + 1) (f u))) ∨
      e ∈ baseA Λ i) ↔ e ∈ stepSet Λ i K S ∪ baseA Λ i := by
  rw [mem_union, mem_stepSet, false_or]
  constructor
  · rintro (⟨u, h1, h2, h3⟩ | h3)
    · exact Or.inl ⟨f u, h.mem h1 h2, h3⟩
    · exact Or.inr h3
  · rintro (⟨a, ha, h3⟩ | h3)
    · obtain ⟨u, h1, h2, rfl⟩ := (h a).2 ha
      exact Or.inl ⟨u, h1, h2, h3⟩
    · exact Or.inr h3

omit [NeZero d] in
theorem recordRows_congr {st ln : ℕ} {R R' : ℕ → Fin d × ℤ × ℤ} {σ : State}
    (h : RecordRows st ln R σ) (he : ∀ u < ln, R' u = R u) : RecordRows st ln R' σ := by
  intro u hu
  rw [he u hu]
  exact h u hu

theorem segment_records_image {f : ℕ → Cut d} {p0 p1 m L : ℕ} {S : Finset (Cut d)}
    (h : SegmentIs f p0 p1 S) (hp : p0 ≤ p1) :
    (range (p1 - p0)).image (segmentRecords Λ m L p0 f) = S.image (cutRecord Λ m L) := by
  ext c
  simp only [mem_image, mem_range, segmentRecords]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨f (p0 + u), h.mem (by omega) (by omega), rfl⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨u, h1, h2, rfl⟩ := (h a).2 ha
    exact ⟨u - p0, by omega, by rw [show p0 + (u - p0) = u by omega]⟩

theorem cutsAt_bounded {l r t0 θ : ℕ} {A : Finset (Cut d)} (hl : l ≤ lev Λ (2 * r))
    (hθ : tau d * (2 * r) + 1 ≤ θ) (hA : ∀ a ∈ A, CutBounded (cutRadius d r t0) θ a) :
    ∀ t ≤ l, ∀ a ∈ cutsAt Λ l A t, CutBounded (cutRadius d r (t0 + t)) θ a
  | 0, _ => hA
  | t + 1, ht => by
    intro a ha
    rw [cutsAt_succ, mem_union] at ha
    rcases ha with ha | ha
    · exact stepSet_bounded (by omega) (by unfold kNorm; omega) hθ
        (cutsAt_bounded hl hθ hA t (by omega)) ha
    · exact baseA_bounded (t := t0 + t) (by omega) ha

theorem passBounds_of {m B p1 θ Y S : ℕ} (hq : ReductionSizes d B Q) (hm : m ≤ d)
    (hrec : θ + Y + S ≤ Q) (hrows : 3 * p1 + 3 ≤ Q ∧ (p1 + 1) * (d + 2) < Q) :
    PassBounds d m B p1 θ Y S Q := by
  have hb := hq.bounds hm
  have hd : 1 ≤ d := NeZero.one_le
  have h1 : (2 * reductionRadius d B m + 1) ^ d ≤
      (tableOffset d B m + (2 * reductionRadius d B m + 1) ^ d) * d :=
    (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ (by omega))
  exact ⟨hq.dim, hb.radius, hb.address, by have := hb.address; omega, hrec, hrows⟩

def DescentVar (k : ℕ) : Prop :=
  k = 70 ∨ (72 ≤ k ∧ k ≤ 73) ∨ (101 ≤ k ∧ k ≤ 103) ∨ k = 106 ∨ (109 ≤ k ∧ k ≤ 111) ∨
    (116 ≤ k ∧ k ≤ 117) ∨ k = 150 ∨ (152 ≤ k ∧ k ≤ 153) ∨ (155 ≤ k ∧ k ≤ 162) ∨
    (164 ≤ k ∧ k ≤ 165) ∨ k = 170 ∨ k = 172 ∨ (180 ≤ k ∧ k ≤ 182)

structure DescentFrame (Λ : AddSubgroup (Fin d → ℤ)) (l R B : ℕ) (Q base : ℕ)
    (G : State → Prop) : Prop where
  level : LevelInput Λ B (lev Λ R) Q base G
  heights : ∀ σ, G σ → RowsTable d 15 (hv Λ) (lev Λ R) σ
  tables : ∀ σ, G σ → ReductionTables Λ B (lev Λ R + 1) σ
  top : ∀ σ, G σ → σ.arrays 1 140 = l
  width : ∀ σ, G σ → σ.arrays 1 166 = kD d
  count : ∀ σ, G σ → σ.arrays 1 167 = qB d
  vars : ∀ k, DescentVar k → VarStable G k
  arrays : ∀ b, b = 40 ∨ b = 41 ∨ b = 50 ∨ (52 ≤ b ∧ b ≤ 55) → ArrayStable G b

structure DescentData (Λ : AddSubgroup (Fin d → ℤ)) (l B : ℕ) (A : Finset (Cut d))
    (f : ℕ → Cut d) (s : ℕ → ℕ) (t : ℕ) (σ : State) : Prop where
  zero : s 0 = 0
  mono : ∀ t' ≤ t, s t' ≤ s (t' + 1)
  segs : ∀ t' ≤ t, SegmentIs f (s t') (s (t' + 1)) (cutsAt Λ l A t')
  rows : CutList 50 (s (t + 1)) 0 f (fun _ => False) σ
  first : σ.arrays 1 152 = s t
  last : σ.arrays 1 153 = s (t + 1)
  records : ∀ t' < t, RecordRows (s t') (s (t' + 1) - s t')
    (segmentRecords Λ (l - t') (levelLength Λ (l - t')) (s t') f) σ
  entries : ∀ t' < t, LevelEntry Λ B (s t') (s (t' + 1) - s t') (l - t') σ

def descentCap (c0 E q : ℕ) : ℕ → ℕ
  | 0 => c0
  | t + 1 => descentCap c0 E q t * (E + 1) + q

def DescentState (Λ : AddSubgroup (Fin d → ℤ)) (l B : ℕ) (A : Finset (Cut d))
    (cap : ℕ → ℕ) (G : State → Prop) (t : ℕ) (σ : State) : Prop :=
  G σ ∧ ∃ (f : ℕ → Cut d) (s : ℕ → ℕ), DescentData Λ l B A f s t σ ∧ s (t + 1) ≤ cap t

theorem levelEntry_of_eq {B st ln i : ℕ} {σ σ' : State} (h : LevelEntry Λ B st ln i σ)
    (he : ∀ k < 7, σ'.arrays 42 (8 * i + k) = σ.arrays 42 (8 * i + k)) :
    LevelEntry Λ B st ln i σ' := by
  obtain ⟨h0, h1, h2, h5, h6⟩ := h
  refine ⟨(he 0 (by omega)).trans h0, (he 1 (by omega)).trans h1, fun hi => ?_,
    (he 5 (by omega)).trans h5, (he 6 (by omega)).trans h6⟩
  obtain ⟨h2', h3', h4'⟩ := h2 hi
  exact ⟨(he 2 (by omega)).trans h2', (he 3 (by omega)).trans h3', (he 4 (by omega)).trans h4'⟩

theorem levelEntry_write {B st ln i a w : ℕ} {σ : State} {v : ℤ}
    (h : LevelEntry Λ B st ln i σ) (hw : a ≠ 42 ∨ w < 8 * i ∨ 8 * i + 7 ≤ w) :
    LevelEntry Λ B st ln i (σ.write a w v) :=
  levelEntry_of_eq h fun k hk => by rw [State.write_arrays, ite_eq_right (by omega)]

theorem levelEntry_of_cells {B st ln i : ℕ} {σ : State}
    (h0 : σ.arrays 42 (8 * i) = st) (h1 : σ.arrays 42 (8 * i + 1) = ((ln : ℕ) : ℤ))
    (h2 : σ.arrays 42 (8 * i + 2) = cl Λ (i - 1))
    (h3 : σ.arrays 42 (8 * i + 3) = ((tau (i - 1) * cl Λ (i - 1) : ℕ) : ℤ))
    (h4 : σ.arrays 42 (8 * i + 4) = ((pv (cv Λ) (i - 1) : Fin d) : ℕ))
    (h5 : σ.arrays 42 (8 * i + 5) = tableOffset d B i)
    (h6 : σ.arrays 42 (8 * i + 6) = reductionRadius d B i) : LevelEntry Λ B st ln i σ :=
  ⟨h0, h1, fun _ => ⟨h2, h3, h4⟩, h5, h6⟩

theorem LevelInput.and {B L : ℕ} {G X : State → Prop} (h : LevelInput Λ B L Q base G)
    (hv : ∀ k, k = 70 ∨ k = 72 ∨ k = 73 ∨ k = 103 ∨ k = 106 ∨ (109 ≤ k ∧ k ≤ 111) ∨ k = 116 ∨
      k = 117 ∨ k = 161 ∨ k = 162 ∨ k = 164 ∨ k = 165 → VarStable X k)
    (ha : ArrayStable X 52) : LevelInput Λ B L Q base (fun σ => G σ ∧ X σ) :=
  ⟨fun σ h' => h.dim σ h'.1, fun σ h' => h.chain σ h'.1, fun σ h' => h.pivots σ h'.1,
    fun σ h' => h.sg σ h'.1, fun σ h' => h.tau σ h'.1, fun σ h' => h.factor σ h'.1,
    fun σ h' => h.bound σ h'.1, fun σ h' => h.stride σ h'.1,
    fun k hk => (h.vars k hk).and (hv k hk), h.slot.and ha⟩

theorem cap_le {cap : ℕ → ℕ} (hc : ∀ t, cap t ≤ cap (t + 1)) {t l : ℕ} (h : t ≤ l) :
    cap t ≤ cap l := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (hc _)

end B0180.Ram
