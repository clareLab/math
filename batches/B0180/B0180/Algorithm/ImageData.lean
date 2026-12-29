module

public import B0180.Algorithm.FinalStep
public import B0180.Cover.BlockMap
public import B0180.Algorithm.ReductionSize

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open Finset

variable {d : ℕ} [NeZero d]

noncomputable def cutsAt (Λ : AddSubgroup (Fin d → ℤ)) (l : ℕ) (A : Finset (Cut d)) :
    ℕ → Finset (Cut d)
  | 0 => A
  | u + 1 => descA Λ (l - u - 1) (cutsAt Λ l A u)

noncomputable def levelLength (Λ : AddSubgroup (Fin d → ℤ)) (i : ℕ) : ℕ :=
  if i = 0 then 0 else cl Λ (i - 1)

theorem cutsAt_free (Λ : AddSubgroup (Fin d → ℤ)) {l : ℕ} (hg : HasPivots (cv Λ) l)
    {A : Finset (Cut d)} (hA : ∀ a ∈ A, a.2.1 ∉ Piv Λ l) :
    ∀ u ≤ l, ∀ a ∈ cutsAt Λ l A u, a.2.1 ∉ Piv Λ (l - u)
  | 0, _ => by simpa [cutsAt] using hA
  | u + 1, hu => by
    intro a ha
    have h := cutsAt_free Λ hg hA u (by omega)
    have e : l - u = l - u - 1 + 1 := by omega
    rw [e] at h
    rw [show l - (u + 1) = l - u - 1 by omega]
    exact descA_free (Λ := Λ) (i := l - u - 1) (fun m hm => hg m (by omega)) h a ha

theorem recordCuts_eq {Λ : AddSubgroup (Fin d → ℤ)} {i L len : ℕ} {A : Finset (Cut d)}
    {rec : ℕ → Fin d × ℤ × ℤ} (h : (range len).image rec = A.image (cutRecord Λ i L)) :
    recordCuts rec len = cutsOf Λ i L A := by
  rw [cutsOf_eq, ← h]
  ext κ
  simp only [recordCuts, mem_biUnion, mem_image, mem_range]
  constructor
  · rintro ⟨u, hu, h⟩
    exact ⟨_, ⟨u, hu, rfl⟩, h⟩
  · rintro ⟨c, ⟨u, hu, rfl⟩, h⟩
    exact ⟨u, hu, h⟩

theorem stripBelow_iff {Λ : AddSubgroup (Fin d → ℤ)} {i L len : ℕ} {A : Finset (Cut d)}
    {rec : ℕ → Fin d × ℤ × ℤ} (h : (range len).image rec = A.image (cutRecord Λ i L))
    (lo up : Fin d → ℤ) :
    StripBelow lo up rec len ↔ StripCell Λ i L A lo (fun t => up t - 1) := by
  rw [stripCell_iff, ← h]
  simp only [mem_image, mem_range]
  constructor
  · rintro ⟨u, hu, h1, h2⟩
    exact ⟨rec u, ⟨u, hu, rfl⟩, h1, by omega⟩
  · rintro ⟨c, ⟨u, hu, rfl⟩, h1, h2⟩
    exact ⟨u, hu, h1, by omega⟩

theorem cellHi_eq (Λ : AddSubgroup (Fin d → ℤ)) (i L : ℕ) (A : Finset (Cut d))
    (lo hi z : Fin d → ℤ) :
    cellHi Λ i L A lo hi z = fun t => upperCut (Piv Λ i)ᶜ (cutsOf Λ i L A) lo hi z t - 1 :=
  funext fun _ => cellUpper_cellLower

def LevelEntry (Λ : AddSubgroup (Fin d → ℤ)) (B st ln i : ℕ) (σ : State) : Prop :=
  σ.arrays 42 (8 * i) = st ∧ σ.arrays 42 (8 * i + 1) = ln ∧
    (0 < i → σ.arrays 42 (8 * i + 2) = cl Λ (i - 1) ∧
      σ.arrays 42 (8 * i + 3) = ((tau (i - 1) * cl Λ (i - 1) : ℕ) : ℤ) ∧
      σ.arrays 42 (8 * i + 4) = (pv (cv Λ) (i - 1)).1) ∧
    σ.arrays 42 (8 * i + 5) = tableOffset d B i ∧ σ.arrays 42 (8 * i + 6) = reductionRadius d B i

structure ImageTables (Λ : AddSubgroup (Fin d → ℤ)) (l B : ℕ) (st ln : ℕ → ℕ)
    (recs : ℕ → ℕ → Fin d × ℤ × ℤ) (σ : State) : Prop where
  level : σ.arrays 1 140 = l
  entries : ∀ i ≤ l, LevelEntry Λ B (st i) (ln i) i σ
  flags : ∀ i ≤ l, PivFlags i (Piv Λ i) σ
  tables : ∀ i ≤ l, VectorTable 23 (tableOffset d B i) (reductionRadius d B i) (redS Λ i) σ
  rows : ∀ i ≤ l, RecordRows (st i) (ln i) (recs i) σ

structure RecordSpec (Λ : AddSubgroup (Fin d → ℤ)) (l N W : ℕ) (A : Finset (Cut d))
    (st ln : ℕ → ℕ) (recs : ℕ → ℕ → Fin d × ℤ × ℤ) : Prop where
  image : ∀ i ≤ l, (range (ln i)).image (recs i) =
    (cutsAt Λ l A (l - i)).image (cutRecord Λ i (levelLength Λ i))
  bound : ∀ i ≤ l, ∀ u < ln i, |(recs i u).2.1| ≤ W ∧ |(recs i u).2.2| ≤ W
  size : ∀ i ≤ l, 3 * (st i + ln i) + 3 ≤ N

theorem imageTables_var {Λ : AddSubgroup (Fin d → ℤ)} {l B : ℕ} {st ln : ℕ → ℕ}
    {recs : ℕ → ℕ → Fin d × ℤ × ℤ} {k : ℕ} (hk : k ≠ 140) :
    VarStable (ImageTables Λ l B st ln recs) k := by
  intro σ v h
  have e : ∀ a i, a ≠ 1 → (σ.write 1 k v).arrays a i = σ.arrays a i := fun a i ha => by
    rw [State.write_arrays, ite_eq_right (fun h' => ha h'.1)]
  refine ⟨(write_var_ne (Ne.symm hk) _).trans h.level, fun i hi => ?_, fun i hi t => ?_,
    fun i hi m hm t => ?_, fun i hi u hu => ?_⟩
  · obtain ⟨h0, h1, h2, h5, h6⟩ := h.entries i hi
    simp only [LevelEntry, e 42 _ (by decide)]
    exact ⟨h0, h1, h2, h5, h6⟩
  · rw [e 50 _ (by decide)]
    exact h.flags i hi t
  · rw [e 25 _ (by decide)]
    exact h.tables i hi m hm t
  · simp only [e 43 _ (by decide)]
    exact h.rows i hi u hu

theorem imageTables_array {Λ : AddSubgroup (Fin d → ℤ)} {l B : ℕ} {st ln : ℕ → ℕ}
    {recs : ℕ → ℕ → Fin d × ℤ × ℤ} {b : ℕ} (hb : b ≠ 23 ∧ b ≠ 40 ∧ b ≠ 41 ∧ b ≠ 48) :
    ArrayStable (ImageTables Λ l B st ln recs) b := by
  intro σ m v h
  have e : ∀ a i, a ≠ b + 2 → (σ.write (b + 2) m v).arrays a i = σ.arrays a i := fun a i ha => by
    rw [State.write_arrays, ite_eq_right (fun h' => ha h'.1)]
  refine ⟨(e 1 _ (by omega)).trans h.level, fun i hi => ?_, fun i hi t => ?_,
    fun i hi m' hm t => ?_, fun i hi u hu => ?_⟩
  · obtain ⟨h0, h1, h2, h5, h6⟩ := h.entries i hi
    simp only [LevelEntry, e 42 _ (by omega)]
    exact ⟨h0, h1, h2, h5, h6⟩
  · rw [e 50 _ (by omega)]
    exact h.flags i hi t
  · rw [e 25 _ (by omega)]
    exact h.tables i hi m' hm t
  · simp only [e 43 _ (by omega)]
    exact h.rows i hi u hu

end B0180.Ram
