module

public import B0198.Moment.Cube.CubeFaces

@[expose] public section

noncomputable section

namespace B0198.Moment.Cube

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField

section Completion

variable {ι M : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup M]

def cornerParity (ε : ι → Bool) : ℤ := (-1) ^ falseCount (Finset.univ : Finset ι).toList ε

def missingValue (c : (ι → Bool) → M) : M :=
  -∑ ε ∈ Finset.univ.erase (fun _ => true), cornerParity ε • c ε

omit [DecidableEq ι] in
theorem cornerParity_top : cornerParity (fun _ : ι => true) = 1 := by
  simp [cornerParity, falseCount]

theorem sum_cornerParity_eq (c : (ι → Bool) → M) :
    ∑ ε, cornerParity ε • c ε =
      c (fun _ => true) + ∑ ε ∈ Finset.univ.erase (fun _ => true), cornerParity ε • c ε := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (fun _ : ι => true)), cornerParity_top,
    one_smul]

theorem missingValue_eq_of_sum {c u : (ι → Bool) → M} (hu : ∑ ε, cornerParity ε • u ε = 0)
    (h : ∀ ε, ε ≠ (fun _ => true) → c ε = u ε) : missingValue c = u (fun _ => true) := by
  rw [sum_cornerParity_eq] at hu
  unfold missingValue
  rw [Finset.sum_congr rfl fun ε hε => by rw [h ε (Finset.ne_of_mem_erase hε)]]
  exact (eq_neg_of_add_eq_zero_left hu).symm

theorem sum_cornerParity_missing (c : (ι → Bool) → M) :
    ∑ ε, cornerParity ε • Function.update c (fun _ => true) (missingValue c) ε = 0 := by
  rw [sum_cornerParity_eq, Function.update_self]
  have e : ∑ ε ∈ Finset.univ.erase (fun _ => true),
      cornerParity ε • Function.update c (fun _ => true) (missingValue c) ε =
      ∑ ε ∈ Finset.univ.erase (fun _ => true), cornerParity ε • c ε :=
    Finset.sum_congr rfl fun ε hε => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hε)]
  rw [e, missingValue, neg_add_cancel]

theorem sum_eq_mixedDifference (c : (ι → Bool) → M) (ε₀ : ι → Bool) :
    ∑ ε, cornerParity ε • c ε = mixedDifference c (Finset.univ : Finset ι).toList ε₀ := by
  rw [mixedDifference_eq_sum c _ (Finset.nodup_toList _) ε₀,
    Finset.filter_true_of_mem fun ε _ i hi =>
      absurd (Finset.mem_toList.mpr (Finset.mem_univ i)) hi]
  rfl

theorem sum_cornerParity_const [Nonempty ι] (w : M) : ∑ ε : ι → Bool, cornerParity ε • w = 0 := by
  rw [sum_eq_mixedDifference (fun _ => w) (fun _ => true)]
  refine mixedDifference_eq_zero_of_const (fun _ _ => rfl) (fun h => ?_) _
  exact Finset.univ_nonempty.ne_empty (Finset.toList_eq_nil.mp h)

theorem missingValue_const [Nonempty ι] {c : (ι → Bool) → M} (w : M)
    (h : ∀ ε, ε ≠ (fun _ => true) → c ε = w) : missingValue c = w :=
  missingValue_eq_of_sum (u := fun _ => w) (sum_cornerParity_const w) h

theorem missingValue_coord {c : (ι → Bool) → M} (y : ι) (h2 : 2 ≤ Fintype.card ι) (w : M)
    (h : ∀ ε, ε ≠ (fun _ => true) → c ε = if ε y then w else 0) : missingValue c = w := by
  have hu : ∑ ε : ι → Bool, cornerParity ε • (if ε y then w else 0) = 0 := by
    rw [sum_eq_mixedDifference (fun ε => if ε y then w else 0) (fun _ => true)]
    refine mixedDifference_eq_zero_of_coord (y := y) (fun ε ε' e => by rw [e]) _
      (Finset.nodup_toList _) ?_ _
    rw [Finset.length_toList, Finset.card_univ]
    exact h2
  have e := missingValue_eq_of_sum hu h
  simpa using e

theorem missingValue_congr {c c' : (ι → Bool) → M}
    (h : ∀ ε, ε ≠ (fun _ => true) → c ε = c' ε) : missingValue c = missingValue c' := by
  unfold missingValue
  rw [Finset.sum_congr rfl fun ε hε => by rw [h ε (Finset.ne_of_mem_erase hε)]]

theorem missingValue_map {M' : Type} [AddCommGroup M'] (φ : M →+ M') (c : (ι → Bool) → M) :
    missingValue (fun ε => φ (c ε)) = φ (missingValue c) := by
  simp only [missingValue, map_neg, map_sum, map_zsmul]

theorem missingValue_add (c c' : (ι → Bool) → M) :
    missingValue (fun ε => c ε + c' ε) = missingValue c + missingValue c' := by
  simp only [missingValue, smul_add, Finset.sum_add_distrib, neg_add]

theorem missingValue_mem (P : AddSubgroup M) {c : (ι → Bool) → M}
    (h : ∀ ε, ε ≠ (fun _ => true) → c ε ∈ P) : missingValue c ∈ P :=
  neg_mem (sum_mem fun ε hε => zsmul_mem (h ε (Finset.ne_of_mem_erase hε)) _)

theorem missingValue_apply {X : Type} (c : (ι → Bool) → X → M) (x : X) :
    missingValue c x = missingValue fun ε => c ε x := by
  simp only [missingValue, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply]

def faceList (y : ι) : List ι := (Finset.univ : Finset ι).toList.erase y

theorem falseCount_toList (y : ι) (ε : ι → Bool) :
    falseCount (Finset.univ : Finset ι).toList ε =
      (if ε y then 0 else 1) + falseCount (faceList y) ε := by
  have hp := List.perm_cons_erase (Finset.mem_toList.mpr (Finset.mem_univ y))
  unfold falseCount faceList
  rw [(hp.filter _).length_eq, List.filter_cons]
  cases ε y <;> simp [Nat.add_comm]

theorem faceList_nodup (y : ι) : (faceList y).Nodup := (Finset.nodup_toList _).erase y

theorem not_mem_faceList (y : ι) : y ∉ faceList y :=
  fun h => ((Finset.nodup_toList _).mem_erase_iff.mp h).1 rfl

theorem length_faceList (y : ι) : (faceList y).length = Fintype.card ι - 1 := by
  rw [faceList, List.length_erase_of_mem (Finset.mem_toList.mpr (Finset.mem_univ y)),
    Finset.length_toList, Finset.card_univ]

theorem sum_face_eq (c : (ι → Bool) → M) (y : ι) {ε₀ : ι → Bool} (hε₀ : ε₀ y = false) :
    ∑ ε ∈ Finset.univ.filter (fun ε : ι → Bool => ε y = false), cornerParity ε • c ε =
      -mixedDifference c (faceList y) ε₀ := by
  have hmem : ∀ i, i ∉ faceList y ↔ i = y := by
    intro i
    rw [faceList, (Finset.nodup_toList _).mem_erase_iff, Finset.mem_toList]
    simp
  rw [mixedDifference_eq_sum c _ (faceList_nodup y) ε₀,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr ?_ fun ε hε => ?_
  · ext ε
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem]
    constructor
    · intro h i hi
      rw [hi, h, hε₀]
    · intro h
      rw [h y rfl, hε₀]
  · have hεy : ε y = false := ((Finset.mem_filter.mp hε).2 y ((hmem y).mpr rfl)).trans hε₀
    rw [cornerParity, falseCount_toList y, hεy]
    simp only [Bool.false_eq_true, ↓reduceIte, pow_add, pow_one, neg_one_mul, neg_smul]

theorem missingValue_face {c : (ι → Bool) → M} (y : ι)
    (hface : ∑ ε ∈ Finset.univ.filter (fun ε : ι → Bool => ε y = false),
      cornerParity ε • c ε = 0) :
    missingValue c = -∑ ε ∈ (Finset.univ.erase (fun _ => true)).filter
      (fun ε : ι → Bool => ε y = true), cornerParity ε • c ε := by
  have hs : (Finset.univ.erase (fun _ => true)).filter (fun ε : ι → Bool => ¬ ε y = true) =
      Finset.univ.filter (fun ε : ι → Bool => ε y = false) := by
    ext ε
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
      Bool.not_eq_true, true_and]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨fun e => by simp [e] at h, h⟩
  unfold missingValue
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun ε : ι → Bool => ε y = true), hs, hface,
    add_zero]

end Completion

end B0198.Moment.Cube
