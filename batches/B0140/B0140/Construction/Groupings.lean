module

public import B0140.Construction.BoundaryTable
public import B0140.Construction.Realization

@[expose] public section

namespace B0140

open B0047

variable {L : Type} [Fintype L] [DecidableEq L]

def siteSet (U : Finset (Option L)) : Finset L := Finset.univ.filter fun x => some x ∈ U

def extendWeight (d : L → ℕ) (o : Option L) : ℕ := o.elim 1 d

def bulkTable (P : Finset (L → ℕ)) (M : ℕ) (d : L → ℕ) (U : Finset (Option L)) : ℝ :=
  2 * M * ∑ w ∈ P, starCut w (siteSet U) + fullGhzTable (siteSet U) +
    4 * starCut (extendWeight d) U

def boundaryTable (P : Finset (L → ℕ)) (M : ℕ) (d : L → ℕ) (S : Finset L) : ℝ :=
  2 * M * ∑ w ∈ P, starCut w S + fullGhzTable S + 4 * starCut d S

def mergedTable (P : Finset (L → ℕ)) (M : ℕ) (X : Finset L) : ℝ :=
  2 * M * ∑ w ∈ P, starCut w X + fullGhzTable X

def addUnit (d : L → ℕ) (i : L) (x : L) : ℕ := d x + if x = i then 1 else 0

def mergeLabel (i j x : L) : L := if x = j then i else x

theorem starCut_eq_total {V : Type} [Fintype V] [DecidableEq V] (w : V → ℕ) (X : Finset V) :
    starCut w X = min (∑ x ∈ X, (w x : ℝ)) (∑ x, (w x : ℝ) - ∑ x ∈ X, (w x : ℝ)) := by
  have h := Finset.sum_add_sum_compl X fun x => (w x : ℝ)
  rw [starCut]
  congr 1
  linarith

theorem bulkTable_nonneg (P : Finset (L → ℕ)) (M : ℕ) (d : L → ℕ) (U : Finset (Option L)) :
    0 ≤ bulkTable P M d U := by
  unfold bulkTable
  have h1 := Finset.sum_nonneg fun w (_ : w ∈ P) => starCut_nonneg w (siteSet U)
  have h2 := fullGhzTable_nonneg (siteSet U)
  have h3 := starCut_nonneg (extendWeight d) U
  positivity

omit [Fintype L] [DecidableEq L] in
theorem sum_extendWeight_map (d : L → ℕ) (S : Finset L) :
    ∑ o ∈ S.map Function.Embedding.some, (extendWeight d o : ℝ) = ∑ x ∈ S, (d x : ℝ) := by
  rw [Finset.sum_map]
  rfl

omit [DecidableEq L] in
theorem sum_extendWeight_univ (d : L → ℕ) :
    ∑ o, (extendWeight d o : ℝ) = 1 + ∑ x, (d x : ℝ) := by
  rw [Fintype.sum_option]
  simp [extendWeight]

theorem bulkTable_boundary (P : Finset (L → ℕ)) (M : ℕ) (d : L → ℕ) (S : Finset L) :
    min (bulkTable P M d (S.map Function.Embedding.some))
      (bulkTable P M d (insert none (S.map Function.Embedding.some))) =
      boundaryTable P M d S := by
  have hs0 : siteSet (S.map Function.Embedding.some) = S := by
    ext x
    simp [siteSet]
  have hs1 : siteSet (insert none (S.map Function.Embedding.some)) = S := by
    ext x
    simp [siteSet]
  have e1 : ∑ o ∈ insert none (S.map Function.Embedding.some), (extendWeight d o : ℝ) =
      1 + ∑ x ∈ S, (d x : ℝ) := by
    rw [Finset.sum_insert (by simp), sum_extendWeight_map]
    simp [extendWeight]
  unfold bulkTable boundaryTable
  rw [hs0, hs1, starCut_eq_total (extendWeight d) (S.map Function.Embedding.some),
    starCut_eq_total (extendWeight d) (insert none _), starCut_eq_total d S,
    sum_extendWeight_map, e1, sum_extendWeight_univ]
  simp only [min_def]
  split_ifs <;> linarith

theorem minGeneralizedEntropy_bulkTable (P : Finset (L → ℕ)) (M : ℕ) (d : L → ℕ) {c : ℝ}
    (hc : ∀ U, bulkTable P M d U ≤ c) (S : Finset L) :
    minGeneralizedEntropy (siteLabelWeight c) (bulkTable P M d) S = boundaryTable P M d S := by
  rw [minGeneralizedEntropy_siteLabelWeight _ (bulkTable_nonneg P M d) hc, bulkTable_boundary]

theorem isMinCutTable_finsetSum {ι : Type} (s : Finset ι) (f : ι → Finset L → ℝ)
    (hf : ∀ i ∈ s, IsMinCutTable (f i)) : IsMinCutTable fun X => ∑ i ∈ s, f i X := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    convert (isMinCutTable_zero : IsMinCutTable (0 : Finset L → ℝ)) using 1
    funext X
    simp
  | insert a s ha ih =>
    have h := (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    convert h using 1
    funext X
    simp [Finset.sum_insert ha]

theorem isMinCutTable_of_comp {π : Option L → Option L} {ψ : Option L → L}
    (hψ : ∀ v, ψ (π v) = ψ v) {t : Finset (Option L) → ℝ}
    (ht : IsMinCutTable fun Y => t (Finset.univ.filter fun v => π v ∈ Y)) :
    IsMinCutTable fun S => t (Finset.univ.filter fun v => ψ v ∈ S) := by
  have h := ht.pullback ψ
  convert h using 1
  funext S
  show t (Finset.univ.filter fun v => ψ v ∈ S) =
    t (Finset.univ.filter fun v => π v ∈ Finset.univ.filter fun a => ψ a ∈ S)
  congr 1
  ext v
  simp [hψ]

theorem siteSet_filter_none (j : L) (Y : Finset (Option L)) :
    siteSet (Finset.univ.filter fun v : Option L => v.elim (some j) some ∈ Y) = siteSet Y := by
  ext x
  simp [siteSet]

theorem starCut_filter_none (d : L → ℕ) (j : L) (Y : Finset (Option L)) :
    starCut (extendWeight d) (Finset.univ.filter fun v : Option L => v.elim (some j) some ∈ Y) =
      starCut (addUnit d j) (siteSet Y) := by
  rw [starCut_eq_total, starCut_eq_total, sum_extendWeight_univ]
  have e1 : ∑ o ∈ Finset.univ.filter (fun v : Option L => v.elim (some j) some ∈ Y),
      (extendWeight d o : ℝ) = ∑ x ∈ siteSet Y, (addUnit d j x : ℝ) := by
    rw [Finset.sum_filter, Fintype.sum_option, siteSet, Finset.sum_filter]
    have h3 : ∀ x : L, (if some x ∈ Y then ((addUnit d j x : ℕ) : ℝ) else 0) =
        (if some x ∈ Y then (d x : ℝ) else 0) +
          if x = j then (if some j ∈ Y then (1 : ℝ) else 0) else 0 := by
      intro x
      by_cases hx : x = j
      · subst hx
        by_cases hY : some x ∈ Y <;> simp [addUnit, hY]
      · by_cases hY : some x ∈ Y <;> simp [addUnit, hx, hY]
    rw [Finset.sum_congr rfl fun x _ => h3 x, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp [extendWeight, add_comm]
    exact Finset.sum_congr rfl fun x _ => by congr
  have e2 : ∑ x, (addUnit d j x : ℝ) = 1 + ∑ x, (d x : ℝ) := by
    simp only [addUnit]
    push_cast
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp [add_comm]
  rw [e1, e2]

end B0140
