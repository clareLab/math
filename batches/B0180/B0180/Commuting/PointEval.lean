module

public import B0180.Commuting.Permutation

@[expose] public section

open B0041 B0041.Statements

namespace B0180

open Finset

variable {d : ℕ}

section Cells

variable {F : Finset (Fin d)} {K : Finset (Fin d × ℤ)} {lo hi z : Fin d → ℤ} {t : Fin d}

def upperCut (F : Finset (Fin d)) (K : Finset (Fin d × ℤ)) (lo hi z : Fin d → ℤ) (t : Fin d) :
    ℤ :=
  (insert (hi t + 1) ((cutValues F K lo hi t).filter fun v => z t < v)).min' (insert_nonempty _ _)

theorem cutValues_empty : cutValues F ∅ lo hi t = ∅ := by
  unfold cutValues cutsIn
  simp

theorem cellLower_empty : cellLower F ∅ lo hi z t = lo t := by
  unfold cellLower
  simp only [cutValues_empty, filter_empty, insert_empty]
  exact max'_singleton _

theorem upperCut_empty : upperCut F ∅ lo hi z t = hi t + 1 := by
  unfold upperCut
  simp only [cutValues_empty, filter_empty, insert_empty]
  exact min'_singleton _

theorem mem_cutValues_insert {κ : Fin d × ℤ} {v : ℤ} :
    v ∈ cutValues F (insert κ K) lo hi t ↔
      (κ.1 = t ∧ v = κ.2 ∨ (t, v) ∈ K) ∧ t ∈ F ∧ lo t < v ∧ v ≤ hi t := by
  rw [mem_cutValues, mem_insert]
  obtain ⟨a, b⟩ := κ
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨h | h, h'⟩
    · exact ⟨Or.inl ⟨h.1.symm, h.2⟩, h'⟩
    · exact ⟨Or.inr h, h'⟩
  · rintro ⟨h | h, h'⟩
    · exact ⟨Or.inl ⟨h.1.symm, h.2⟩, h'⟩
    · exact ⟨Or.inr h, h'⟩

theorem cellLower_insert (κ : Fin d × ℤ) :
    cellLower F (insert κ K) lo hi z t =
      if κ.1 = t ∧ t ∈ F ∧ lo t < κ.2 ∧ κ.2 ≤ hi t ∧ κ.2 ≤ z t then
        max (cellLower F K lo hi z t) κ.2 else cellLower F K lo hi z t := by
  unfold cellLower
  by_cases h : κ.1 = t ∧ t ∈ F ∧ lo t < κ.2 ∧ κ.2 ≤ hi t ∧ κ.2 ≤ z t
  · rw [ite_eq_left h]
    have e : insert (lo t) ((cutValues F (insert κ K) lo hi t).filter fun v => v ≤ z t) =
        insert κ.2 (insert (lo t) ((cutValues F K lo hi t).filter fun v => v ≤ z t)) := by
      ext v
      simp only [mem_insert, mem_filter, mem_cutValues_insert]
      simp only [mem_cutValues]
      constructor
      · rintro (hv | ⟨⟨hv | hv, hF, h1, h2⟩, h3⟩)
        · exact Or.inr (Or.inl hv)
        · exact Or.inl hv.2
        · exact Or.inr (Or.inr ⟨⟨hv, hF, h1, h2⟩, h3⟩)
      · rintro (hv | hv | ⟨⟨hv, hF, h1, h2⟩, h3⟩)
        · subst hv
          exact Or.inr ⟨⟨Or.inl ⟨h.1, rfl⟩, h.2.1, h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2⟩
        · exact Or.inl hv
        · exact Or.inr ⟨⟨Or.inr hv, hF, h1, h2⟩, h3⟩
    simp only [e]
    exact (max'_insert _ _ _).trans (max_comm _ _)
  · rw [ite_eq_right h]
    have e : insert (lo t) ((cutValues F (insert κ K) lo hi t).filter fun v => v ≤ z t) =
        insert (lo t) ((cutValues F K lo hi t).filter fun v => v ≤ z t) := by
      ext v
      simp only [mem_insert, mem_filter, mem_cutValues_insert]
      simp only [mem_cutValues]
      constructor
      · rintro (hv | ⟨⟨hv | hv, hF, h1, h2⟩, h3⟩)
        · exact Or.inl hv
        · exact absurd ⟨hv.1, hF, hv.2 ▸ h1, hv.2 ▸ h2, hv.2 ▸ h3⟩ h
        · exact Or.inr ⟨⟨hv, hF, h1, h2⟩, h3⟩
      · rintro (hv | ⟨⟨hv, hF, h1, h2⟩, h3⟩)
        · exact Or.inl hv
        · exact Or.inr ⟨⟨Or.inr hv, hF, h1, h2⟩, h3⟩
    simp only [e]

theorem upperCut_insert (κ : Fin d × ℤ) :
    upperCut F (insert κ K) lo hi z t =
      if κ.1 = t ∧ t ∈ F ∧ lo t < κ.2 ∧ κ.2 ≤ hi t ∧ z t < κ.2 then
        min (upperCut F K lo hi z t) κ.2 else upperCut F K lo hi z t := by
  unfold upperCut
  by_cases h : κ.1 = t ∧ t ∈ F ∧ lo t < κ.2 ∧ κ.2 ≤ hi t ∧ z t < κ.2
  · rw [ite_eq_left h]
    have e : insert (hi t + 1) ((cutValues F (insert κ K) lo hi t).filter fun v => z t < v) =
        insert κ.2 (insert (hi t + 1) ((cutValues F K lo hi t).filter fun v => z t < v)) := by
      ext v
      simp only [mem_insert, mem_filter, mem_cutValues_insert]
      simp only [mem_cutValues]
      constructor
      · rintro (hv | ⟨⟨hv | hv, hF, h1, h2⟩, h3⟩)
        · exact Or.inr (Or.inl hv)
        · exact Or.inl hv.2
        · exact Or.inr (Or.inr ⟨⟨hv, hF, h1, h2⟩, h3⟩)
      · rintro (hv | hv | ⟨⟨hv, hF, h1, h2⟩, h3⟩)
        · subst hv
          exact Or.inr ⟨⟨Or.inl ⟨h.1, rfl⟩, h.2.1, h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2⟩
        · exact Or.inl hv
        · exact Or.inr ⟨⟨Or.inr hv, hF, h1, h2⟩, h3⟩
    simp only [e]
    exact (min'_insert _ _ _).trans (min_comm _ _)
  · rw [ite_eq_right h]
    have e : insert (hi t + 1) ((cutValues F (insert κ K) lo hi t).filter fun v => z t < v) =
        insert (hi t + 1) ((cutValues F K lo hi t).filter fun v => z t < v) := by
      ext v
      simp only [mem_insert, mem_filter, mem_cutValues_insert]
      simp only [mem_cutValues]
      constructor
      · rintro (hv | ⟨⟨hv | hv, hF, h1, h2⟩, h3⟩)
        · exact Or.inl hv
        · exact absurd ⟨hv.1, hF, hv.2 ▸ h1, hv.2 ▸ h2, hv.2 ▸ h3⟩ h
        · exact Or.inr ⟨⟨hv, hF, h1, h2⟩, h3⟩
      · rintro (hv | ⟨⟨hv, hF, h1, h2⟩, h3⟩)
        · exact Or.inl hv
        · exact Or.inr ⟨⟨Or.inr hv, hF, h1, h2⟩, h3⟩
    simp only [e]

theorem cellUpper_cellLower :
    cellUpper F K lo hi (cellLower F K lo hi z) t = upperCut F K lo hi z t - 1 := by
  unfold cellUpper upperCut
  congr 2
  ext v
  simp only [mem_insert, mem_filter]
  have key : v ∈ cutValues F K lo hi t → (cellLower F K lo hi z t < v ↔ z t < v) := by
    intro hv
    constructor
    · intro hlt
      by_contra hle
      have := le_cellLower_of_mem (F := F) (K := K) (lo := lo) (hi := hi) (z := z)
        (mem_insert_of_mem (mem_filter.2 ⟨hv, not_lt.1 hle⟩))
      omega
    · intro hzv
      have hm := max'_mem (insert (lo t) ((cutValues F K lo hi t).filter fun v => v ≤ z t))
        (insert_nonempty _ _)
      change cellLower F K lo hi z t ∈ _ at hm
      rcases mem_insert.1 hm with he | he
      · rw [he]
        exact ((mem_cutValues.1 hv).2.2.1)
      · have := (mem_filter.1 he).2
        omega
  constructor
  · rintro (hv | ⟨hv, h⟩)
    · exact Or.inl hv
    · exact Or.inr ⟨hv, (key hv).1 h⟩
  · rintro (hv | ⟨hv, h⟩)
    · exact Or.inl hv
    · exact Or.inr ⟨hv, (key hv).2 h⟩

end Cells

variable [NeZero d] (Λ : AddSubgroup (Fin d → ℤ))

noncomputable def cutRecord (i L : ℕ) (a : Cut d) : Fin d × ℤ × ℤ :=
  (a.2.1, a.2.2 - redS Λ i a.1 a.2.1 - ((sgB d * L : ℕ) : ℤ),
    a.2.2 - redS Λ i a.1 a.2.1 + ((sgB d * L : ℕ) : ℤ))

def cutPair (c : Fin d × ℤ × ℤ) : Finset (Fin d × ℤ) := {(c.1, c.2.1), (c.1, c.2.2)}

theorem cutsOf_eq (i L : ℕ) (A : Finset (Cut d)) :
    cutsOf Λ i L A = (A.image (cutRecord Λ i L)).biUnion cutPair := by
  ext κ
  simp only [cutsOf, mem_biUnion, mem_image]
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨_, ⟨a, ha, rfl⟩, h⟩
  · rintro ⟨c, ⟨a, ha, rfl⟩, h⟩
    exact ⟨a, ha, h⟩

theorem stripCell_iff (i L : ℕ) (A : Finset (Cut d)) (lo hi : Fin d → ℤ) :
    StripCell Λ i L A lo hi ↔
      ∃ c ∈ A.image (cutRecord Λ i L), c.2.1 ≤ lo c.1 ∧ hi c.1 < c.2.2 := by
  unfold StripCell
  simp only [mem_image, cutRecord]
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨_, ⟨a, ha, rfl⟩, h⟩
  · rintro ⟨c, ⟨a, ha, rfl⟩, h⟩
    exact ⟨a, ha, h⟩

noncomputable def cellLo (i L : ℕ) (A : Finset (Cut d)) (lo hi z : Fin d → ℤ) : Fin d → ℤ :=
  cellLower (Piv Λ i)ᶜ (cutsOf Λ i L A) lo hi z

noncomputable def cellHi (i L : ℕ) (A : Finset (Cut d)) (lo hi z : Fin d → ℤ) : Fin d → ℤ :=
  cellUpper (Piv Λ i)ᶜ (cutsOf Λ i L A) lo hi (cellLo Λ i L A lo hi z)

noncomputable def tileLower (i : ℕ) (lo z : Fin d → ℤ) : Fin d → ℤ :=
  Function.update (fun t => lo t + tileIndex (Piv Λ (i + 1))ᶜ lo (cl Λ i) z t * cl Λ i)
    (pv (cv Λ) i) 0

noncomputable def tileUpper (i : ℕ) (lo hi z : Fin d → ℤ) : Fin d → ℤ :=
  Function.update (fun t => min (hi t)
    (lo t + tileIndex (Piv Λ (i + 1))ᶜ lo (cl Λ i) z t * cl Λ i + cl Λ i - 1))
    (pv (cv Λ) i) ((tau i * cl Λ i : ℕ) : ℤ)

theorem cellsMap_apply (i L : ℕ) (A : Finset (Cut d)) (lo hi : Fin d → ℤ)
    (ws : (Fin d → ℤ) → (Fin d → ℤ) → Fin d → (Fin d → ℤ) → Fin d → ℤ) (a : Fin d)
    (z : Fin d → ℤ) :
    cellsMap Λ i L A lo hi ws a z =
      cellChoice Λ i L A ws (cellLo Λ i L A lo hi z) (cellHi Λ i L A lo hi z) a z := rfl

theorem cellChoice_of_strip {i L : ℕ} {A : Finset (Cut d)}
    {ws : (Fin d → ℤ) → (Fin d → ℤ) → Fin d → (Fin d → ℤ) → Fin d → ℤ} {lo hi : Fin d → ℤ}
    (h : StripCell Λ i L A lo hi) : cellChoice Λ i L A ws lo hi = ws lo hi := by
  unfold cellChoice
  rw [ite_eq_left h]

theorem cellChoice_of_not_strip {i L : ℕ} {A : Finset (Cut d)}
    {ws : (Fin d → ℤ) → (Fin d → ℤ) → Fin d → (Fin d → ℤ) → Fin d → ℤ} {lo hi : Fin d → ℤ}
    (h : ¬ StripCell Λ i L A lo hi) : cellChoice Λ i L A ws lo hi = repMap Λ i lo hi := by
  unfold cellChoice
  rw [ite_eq_right h]

theorem tileMap_zero_apply (lo hi : Fin d → ℤ) (A : Finset (Cut d)) (a : Fin d)
    (z : Fin d → ℤ) :
    tileMap Λ 0 lo hi A a z =
      repMap Λ 0 (cellLo Λ 0 0 A lo hi z) (cellHi Λ 0 0 A lo hi z) a z := by
  simp only [tileMap]
  rw [cellsMap_apply]
  by_cases h : StripCell Λ 0 0 A (cellLo Λ 0 0 A lo hi z) (cellHi Λ 0 0 A lo hi z)
  · rw [cellChoice_of_strip Λ h]
  · rw [cellChoice_of_not_strip Λ h]

theorem tileMap_succ_of_strip {i : ℕ} {lo hi : Fin d → ℤ} {A : Finset (Cut d)} (a : Fin d)
    {z : Fin d → ℤ}
    (h : StripCell Λ (i + 1) (cl Λ i) A (cellLo Λ (i + 1) (cl Λ i) A lo hi z)
      (cellHi Λ (i + 1) (cl Λ i) A lo hi z)) :
    tileMap Λ (i + 1) lo hi A a z =
      tileMap Λ i (tileLower Λ i (cellLo Λ (i + 1) (cl Λ i) A lo hi z) z)
        (tileUpper Λ i (cellLo Λ (i + 1) (cl Λ i) A lo hi z)
          (cellHi Λ (i + 1) (cl Λ i) A lo hi z) z) (descA Λ i A) a z := by
  simp only [tileMap]
  rw [cellsMap_apply, cellChoice_of_strip Λ h]
  rfl

theorem tileMap_succ_of_not_strip {i : ℕ} {lo hi : Fin d → ℤ} {A : Finset (Cut d)}
    (a : Fin d) {z : Fin d → ℤ}
    (h : ¬ StripCell Λ (i + 1) (cl Λ i) A (cellLo Λ (i + 1) (cl Λ i) A lo hi z)
      (cellHi Λ (i + 1) (cl Λ i) A lo hi z)) :
    tileMap Λ (i + 1) lo hi A a z =
      repMap Λ (i + 1) (cellLo Λ (i + 1) (cl Λ i) A lo hi z)
        (cellHi Λ (i + 1) (cl Λ i) A lo hi z) a z := by
  simp only [tileMap]
  rw [cellsMap_apply, cellChoice_of_not_strip Λ h]

end B0180
