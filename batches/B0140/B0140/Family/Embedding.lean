module

public import B0140.Construction.Realization
public import B0140.Family.Tripartite

@[expose] public section

namespace B0140

open B0047

section Preimage

variable {L L' : Type} [Fintype L'] [DecidableEq L]

def preimageSet (e : L' → L) (X : Finset L) : Finset L' := Finset.univ.filter fun y => e y ∈ X

def pullbackTable (e : L' → L) (g : Finset L' → ℝ) (X : Finset L) : ℝ := g (preimageSet e X)

theorem preimageSet_union [DecidableEq L'] (e : L' → L) (X Y : Finset L) :
    preimageSet e (X ∪ Y) = preimageSet e X ∪ preimageSet e Y := by
  ext y
  simp [preimageSet]

theorem preimageSet_empty (e : L' → L) : preimageSet e ∅ = ∅ := by
  ext y
  simp [preimageSet]

theorem tripartite_pullbackTable [DecidableEq L'] (e : L' → L) (g : Finset L' → ℝ)
    (X Y Z W : Finset L) :
    tripartite (pullbackTable e g) X Y Z W =
      tripartite g (preimageSet e X) (preimageSet e Y) (preimageSet e Z) (preimageSet e W) := by
  simp only [tripartite, pullbackTable, preimageSet_union]

theorem tripartite_empty_third {M : Type} [DecidableEq M] (g : Finset M → ℝ)
    (X Y W : Finset M) : tripartite g X Y ∅ W = 0 := by
  simp only [tripartite, Finset.union_empty, Finset.empty_union]
  ring

end Preimage

def evenLabels (k : ℕ) : Finset (Label k) := Finset.univ.filter fun y => 8 ≤ y.val ∧ y.val % 2 = 0

def familyZAbove (k y : ℕ) : Finset (Label k) :=
  Finset.univ.filter fun p => p.val = 4 ∨ (y < p.val ∧ p.val % 2 = 1)

def familyPBelow (k y : ℕ) : Finset (Label k) :=
  Finset.univ.filter fun p => p.val = 3 ∨ (8 ≤ p.val ∧ p.val < y ∧ p.val % 2 = 0)

def tailTerm {k : ℕ} (g : Finset (Label k) → ℝ) (y : ℕ) : ℝ :=
  tripartite g (familyZAbove k y) (labelSet k {6}) (labelSet k {y})
    (labelSet k {5} ∪ familyPBelow k y)

theorem sum_range_half (k : ℕ) (f : ℕ → ℝ) :
    ∑ s ∈ Finset.range (k / 2), f (8 + 2 * s) = ∑ y ∈ evenLabels k, f y.val := by
  symm
  refine Finset.sum_bij' (fun y _ => (y.val - 8) / 2)
    (fun s hs => (⟨8 + 2 * s, by rw [Finset.mem_range] at hs; omega⟩ : Label k))
    (fun y hy => ?_) (fun s hs => ?_) (fun y hy => ?_) (fun s hs => ?_) (fun y hy => ?_)
  · simp only [evenLabels, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    have := y.isLt
    rw [Finset.mem_range]
    omega
  · simp only [evenLabels, Finset.mem_filter, Finset.mem_univ, true_and]
    show 8 ≤ 8 + 2 * s ∧ (8 + 2 * s) % 2 = 0
    omega
  · simp only [evenLabels, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    apply Fin.ext
    show 8 + 2 * ((y.val - 8) / 2) = y.val
    omega
  · show (8 + 2 * s - 8) / 2 = s
    omega
  · simp only [evenLabels, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    congr 1
    omega

theorem tripartiteForm_eq_tail (k : ℕ) (g : Finset (Label k) → ℝ) :
    tripartiteForm k g =
      2 * tripartite g (labelSet k {1}) (familyB k) (labelSet k {5}) (labelSet k {4}) +
        tripartite g (labelSet k {1}) (familyB k) (labelSet k {4}) (labelSet k {6}) +
        tripartite g (labelSet k {1, 5}) (labelSet k {6} ∪ familyA k) (labelSet k {4}) ∅ +
        tripartite g (labelSet k {1, 6}) (labelSet k {5} ∪ familyA k) (labelSet k {4}) ∅ +
        tripartite g (familyA k) (labelSet k {5}) (labelSet k {6}) ∅ +
        tripartite g (labelSet k {3}) (familyZAbove k 6) (labelSet k {6}) (labelSet k {5}) +
        ∑ y ∈ evenLabels k, tailTerm g y.val := by
  have hZ : familyZ' k 0 = familyZAbove k 6 := by
    ext p
    simp only [familyZ', familyZAbove, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> intro h <;> omega
  have hlad : ∀ s, tripartite g (familyZ' k (s + 1)) (labelSet k {6}) (labelSet k {8 + 2 * s})
      (labelSet k {5} ∪ familyP k s) = tailTerm g (8 + 2 * s) := by
    intro s
    have h1 : familyZ' k (s + 1) = familyZAbove k (8 + 2 * s) := by
      ext p
      simp only [familyZ', familyZAbove, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor <;> intro h <;> omega
    have h2 : familyP k s = familyPBelow k (8 + 2 * s) := rfl
    rw [tailTerm, h1, h2]
  rw [tripartiteForm, hZ, Finset.sum_congr rfl fun s _ => hlad s,
    sum_range_half k fun y => tailTerm g y]

section Embedding

variable {k' k : ℕ} {e : Label k' → Label k} (he : StrictMono e)
  (hbase : ∀ x : Label k', x.val < 7 → (e x).val = x.val)
  (hpar : ∀ x : Label k', (e x).val % 2 = x.val % 2)

include he hbase in
theorem le_embedding_of_le {x : Label k'} (hx : 7 ≤ x.val) : 7 ≤ (e x).val := by
  have h6 : (e ⟨6, by omega⟩).val = 6 := hbase ⟨6, by omega⟩ (by norm_num)
  have h6x : (⟨6, by omega⟩ : Label k') < x := Fin.lt_def.mpr (show 6 < x.val by omega)
  have hlt : (e ⟨6, by omega⟩).val < (e x).val := Fin.lt_def.mp (he h6x)
  omega

include he in
theorem embedding_cmp (y z : Label k') :
    (y.val < z.val ∧ (e y).val < (e z).val) ∨ y = z ∨
      (z.val < y.val ∧ (e z).val < (e y).val) := by
  rcases lt_trichotomy y z with h | h | h
  · exact Or.inl ⟨Fin.lt_def.mp h, Fin.lt_def.mp (he h)⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨Fin.lt_def.mp h, Fin.lt_def.mp (he h)⟩)

include he hbase in
theorem preimageSet_labelSet {s : Finset ℕ} (hs : ∀ n ∈ s, n < 7) :
    preimageSet e (labelSet k s) = labelSet k' s := by
  ext y
  simp only [preimageSet, labelSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases lt_or_ge y.val 7 with h | h
  · rw [hbase y h]
  · have h1 := le_embedding_of_le he hbase h
    constructor <;> intro h' <;> have := hs _ h' <;> omega

include he hbase hpar in
theorem preimageSet_familyA : preimageSet e (familyA k) = familyA k' := by
  ext y
  simp only [preimageSet, familyA, Finset.mem_filter, Finset.mem_univ, true_and]
  have h2 := hpar y
  rcases lt_or_ge y.val 7 with h | h
  · have h0 := hbase y h
    constructor <;> intro h' <;> omega
  · have h1 := le_embedding_of_le he hbase h
    constructor <;> intro h' <;> omega

include he hbase hpar in
theorem preimageSet_familyB : preimageSet e (familyB k) = familyB k' := by
  ext y
  simp only [preimageSet, familyB, Finset.mem_filter, Finset.mem_univ, true_and]
  have h2 := hpar y
  rcases lt_or_ge y.val 7 with h | h
  · have h0 := hbase y h
    constructor <;> intro h' <;> omega
  · have h1 := le_embedding_of_le he hbase h
    constructor <;> intro h' <;> omega

include he hbase hpar in
theorem preimageSet_familyZAbove_six :
    preimageSet e (familyZAbove k 6) = familyZAbove k' 6 := by
  ext z
  simp only [preimageSet, familyZAbove, Finset.mem_filter, Finset.mem_univ, true_and]
  have h2 := hpar z
  rcases lt_or_ge z.val 7 with h | h
  · have h0 := hbase z h
    constructor <;> intro h' <;> omega
  · have h1 := le_embedding_of_le he hbase h
    constructor <;> intro h' <;> omega

include he hbase hpar in
theorem preimageSet_familyZAbove {y : Label k'} (hy : 7 ≤ y.val) :
    preimageSet e (familyZAbove k (e y).val) = familyZAbove k' y.val := by
  ext z
  simp only [preimageSet, familyZAbove, Finset.mem_filter, Finset.mem_univ, true_and]
  have h2 := hpar z
  have hy' := le_embedding_of_le he hbase hy
  rcases lt_or_ge z.val 7 with h | h
  · have h0 := hbase z h
    rcases embedding_cmp he y z with ⟨h3, h4⟩ | rfl | ⟨h3, h4⟩ <;>
      constructor <;> intro h' <;> omega
  · have h1 := le_embedding_of_le he hbase h
    rcases embedding_cmp he y z with ⟨h3, h4⟩ | rfl | ⟨h3, h4⟩ <;>
      constructor <;> intro h' <;> omega

include he hbase hpar in
theorem preimageSet_familyPBelow {y : Label k'} (hy : 7 ≤ y.val) :
    preimageSet e (familyPBelow k (e y).val) = familyPBelow k' y.val := by
  ext z
  simp only [preimageSet, familyPBelow, Finset.mem_filter, Finset.mem_univ, true_and]
  have h2 := hpar z
  have hy' := le_embedding_of_le he hbase hy
  rcases lt_or_ge z.val 7 with h | h
  · have h0 := hbase z h
    rcases embedding_cmp he y z with ⟨h3, h4⟩ | rfl | ⟨h3, h4⟩ <;>
      constructor <;> intro h' <;> omega
  · have h1 := le_embedding_of_le he hbase h
    rcases embedding_cmp he y z with ⟨h3, h4⟩ | rfl | ⟨h3, h4⟩ <;>
      constructor <;> intro h' <;> omega

include he in
theorem preimageSet_labelSet_image (y : Label k') :
    preimageSet e (labelSet k {(e y).val}) = labelSet k' {y.val} := by
  ext z
  simp only [preimageSet, labelSet, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  rw [← Fin.ext_iff, ← Fin.ext_iff]
  exact he.injective.eq_iff

theorem preimageSet_labelSet_not_mem {y : ℕ} (hy : ∀ x, (e x).val ≠ y) :
    preimageSet e (labelSet k {y}) = ∅ := by
  ext z
  simp [preimageSet, labelSet, hy z]

include he hbase hpar in
theorem tailTerm_pullbackTable (g : Finset (Label k') → ℝ) (y : Label k')
    (hy : 7 ≤ y.val) : tailTerm (pullbackTable e g) (e y).val = tailTerm g y.val := by
  rw [tailTerm, tailTerm, tripartite_pullbackTable, preimageSet_union,
    preimageSet_familyZAbove he hbase hpar hy, preimageSet_familyPBelow he hbase hpar hy,
    preimageSet_labelSet_image he, preimageSet_labelSet he hbase (by simp),
    preimageSet_labelSet he hbase (by simp)]

include he hbase hpar in
theorem sum_tailTerm_pullbackTable (g : Finset (Label k') → ℝ) :
    ∑ y ∈ evenLabels k, tailTerm (pullbackTable e g) y.val =
      ∑ y ∈ evenLabels k', tailTerm g y.val := by
  have hsub : (evenLabels k').map ⟨e, he.injective⟩ ⊆ evenLabels k := by
    intro y hy
    simp only [Finset.mem_map, evenLabels, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk] at hy ⊢
    obtain ⟨x, ⟨hx1, hx2⟩, rfl⟩ := hy
    have h1 := le_embedding_of_le he hbase (by omega : 7 ≤ x.val)
    have h2 := hpar x
    omega
  rw [← Finset.sum_subset hsub, Finset.sum_map]
  · refine Finset.sum_congr rfl fun x hx => ?_
    simp only [evenLabels, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact tailTerm_pullbackTable he hbase hpar g x (by omega)
  · intro y hy hy'
    have hne : ∀ x, (e x).val ≠ y.val := by
      intro x hx
      simp only [evenLabels, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      apply hy'
      rw [Finset.mem_map]
      refine ⟨x, ?_, Fin.ext hx⟩
      simp only [evenLabels, Finset.mem_filter, Finset.mem_univ, true_and]
      have h2 := hpar x
      rcases lt_or_ge x.val 7 with h | h
      · have := hbase x h
        omega
      · omega
    rw [tailTerm, tripartite_pullbackTable, preimageSet_labelSet_not_mem hne,
      tripartite_empty_third]

include he hbase hpar in
theorem tripartiteForm_pullbackTable (g : Finset (Label k') → ℝ) :
    tripartiteForm k (pullbackTable e g) = tripartiteForm k' g := by
  rw [tripartiteForm_eq_tail, tripartiteForm_eq_tail,
    sum_tailTerm_pullbackTable he hbase hpar]
  simp (disch := simp) only [tripartite_pullbackTable, preimageSet_union, preimageSet_empty,
    preimageSet_familyA he hbase hpar, preimageSet_familyB he hbase hpar,
    preimageSet_familyZAbove_six he hbase hpar, preimageSet_labelSet he hbase]

include he hbase hpar in
theorem familyF_pullbackTable (g : Finset (Label k') → ℝ) :
    familyF k (pullbackTable e g) = familyF k' g := by
  rw [familyF_eq_tripartiteForm, familyF_eq_tripartiteForm,
    tripartiteForm_pullbackTable he hbase hpar, pullbackTable, preimageSet_empty]

end Embedding

section Stars

variable {L L' : Type} [Fintype L] [DecidableEq L] [Fintype L'] [DecidableEq L']

theorem preimageSet_compl (e : L' → L) (X : Finset L) :
    preimageSet e Xᶜ = (preimageSet e X)ᶜ := by
  ext y
  simp [preimageSet]

omit [Fintype L] [DecidableEq L'] in
theorem sum_preimageSet {e : L' → L} (he : Function.Injective e) (w : L → ℕ)
    (hw : ∀ x, w x ≠ 0 → ∃ y, e y = x) (X : Finset L) :
    ∑ y ∈ preimageSet e X, (w (e y) : ℝ) = ∑ x ∈ X, (w x : ℝ) := by
  have hsub : (preimageSet e X).map ⟨e, he⟩ ⊆ X := by
    intro x hx
    simp only [Finset.mem_map, preimageSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact hy
  rw [← Finset.sum_subset hsub, Finset.sum_map]
  · rfl
  · intro x hx hx'
    by_contra hne
    obtain ⟨y, rfl⟩ := hw x fun h => hne (by rw [h, Nat.cast_zero])
    apply hx'
    simp only [Finset.mem_map, preimageSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    exact ⟨y, hx, rfl⟩

theorem starCut_eq_pullbackTable {e : L' → L} (he : Function.Injective e) (w : L → ℕ)
    (hw : ∀ x, w x ≠ 0 → ∃ y, e y = x) :
    starCut w = pullbackTable e (starCut (w ∘ e)) := by
  funext X
  rw [pullbackTable, starCut, starCut, ← preimageSet_compl]
  simp only [Function.comp_apply]
  rw [sum_preimageSet he w hw, sum_preimageSet he w hw]

end Stars

end B0140
