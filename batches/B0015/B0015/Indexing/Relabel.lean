module

public import B0015.Search.Layout

@[expose] public section

namespace B0015.Search

open B0015.Statements

variable {ι κ α β : Type}

def relabel (f : ι → κ) (F : Formula ι) : Formula κ :=
  F.map (List.map fun l => (f l.1, l.2))

theorem number_eq_relabel {N : ℕ} (e : ι ≃ Fin N) (F : Formula ι) :
    number e F = relabel (fun i => (e i).val) F := rfl

theorem relabel_append (f : ι → κ) (F G : Formula ι) :
    relabel f (F ++ G) = relabel f F ++ relabel f G := List.map_append

theorem relabel_flatMap (f : ι → κ) (L : List α) (g : α → Formula ι) :
    relabel f (L.flatMap g) = L.flatMap fun a => relabel f (g a) := List.map_flatMap

theorem relabel_relabel (f : κ → β) (g : ι → κ) (F : Formula ι) :
    relabel f (relabel g F) = relabel (fun i => f (g i)) F := by
  unfold relabel
  rw [List.map_map]
  congr 1
  funext c
  rw [Function.comp_apply, List.map_map]
  rfl

theorem relabel_congr {f g : ι → κ} (h : ∀ i, f i = g i) (F : Formula ι) :
    relabel f F = relabel g F := by
  have eq : f = g := funext h
  rw [eq]

theorem relabel_stepGate (f : ι → κ) (a b c : ι) (use : Bool) :
    relabel f (stepGate a b c use) = stepGate (f a) (f b) (f c) use := by
  cases use <;> rfl

theorem relabel_both (f : ι → κ) (p a b z : ι) :
    relabel f (both p a b z) = both (f p) (f a) (f b) (f z) := rfl

theorem relabel_advance (f : ι → κ) (p a b z : ι) :
    relabel f (advance p a b z) = advance (f p) (f a) (f b) (f z) := rfl

theorem relabel_finish (f : ι → κ) (p a pad : ι) :
    relabel f (finish p a pad) = finish (f p) (f a) (f pad) := rfl

theorem relabel_guard (f : ι → κ) (p gate z : ι) (lo hi : Bool) :
    relabel f (guard p gate z lo hi) = guard (f p) (f gate) (f z) lo hi := rfl

theorem map_val_finRange (b : ℕ) : (List.finRange b).map Fin.val = List.range b := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

theorem flatMap_val {b : ℕ} (L : List (Fin b)) (g : Fin b → List α) (g' : ℕ → List α)
    (h : ∀ i ∈ L, g i = g' i.val) : L.flatMap g = (L.map Fin.val).flatMap g' := by
  rw [List.flatMap_map, List.flatMap_def, List.flatMap_def, List.map_congr_left h]

theorem flatMap_finRange {b : ℕ} (g : Fin b → List α) (g' : ℕ → List α)
    (h : ∀ i : Fin b, g i = g' i.val) :
    (List.finRange b).flatMap g = (List.range b).flatMap g' := by
  rw [flatMap_val _ g g' fun i _ => h i, map_val_finRange]

theorem map_finRange {b : ℕ} (g : Fin b → α) (g' : ℕ → α) (h : ∀ i : Fin b, g i = g' i.val) :
    (List.finRange b).map g = (List.range b).map g' := by
  rw [← map_val_finRange, List.map_map]
  exact List.map_congr_left fun i _ => h i

theorem flatMap_each {A : Type} {b : ℕ} (e : A ≃ Fin b) (g : A → List α) (g' : ℕ → List α)
    (h : ∀ i : Fin b, g (e.symm i) = g' i.val) :
    (each e).flatMap g = (List.range b).flatMap g' := by
  rw [each, List.flatMap_map]
  exact flatMap_finRange _ g' h

theorem range_filter_lt (b k : ℕ) :
    (List.range b).filter (fun i => decide (i < k)) = List.range (min b k) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [List.range_succ, List.filter_append, ih]
    by_cases h : b < k
    · have e : min (b+1) k = min b k + 1 := by omega
      have e' : min b k = b := by omega
      rw [e, List.range_succ, e']
      simp [h]
    · have e : min (b+1) k = min b k := by omega
      rw [e]
      simp [h]

theorem flatMap_prefix {b : ℕ} (k : ℕ) (g : Fin b → List α) (g' : ℕ → List α)
    (h : ∀ i : Fin b, i.val < k → g i = g' i.val) :
    ((List.finRange b).filter fun i => decide (i.val < k)).flatMap g =
      (List.range (min b k)).flatMap g' := by
  have e : ((List.finRange b).filter fun i => decide (i.val < k)).map Fin.val =
      (List.range b).filter (fun i => decide (i < k)) := by
    rw [← map_val_finRange]
    exact (List.filter_map (f := Fin.val) (p := fun i => decide (i < k))
      (l := List.finRange b)).symm
  rw [flatMap_val _ g g' fun i hi => h i (of_decide_eq_true (List.mem_filter.mp hi).2), e,
    range_filter_lt]

def oneHotAt (p : ℕ) (bitAt runAt : ℕ → ℕ) (m : ℕ) : CNF :=
  stepGate (bitAt 0) p (runAt 0) false ++
    (List.range (m-1)).flatMap (fun j => advance p (runAt j) (bitAt (j+1)) (runAt (j+1))) ++
    finish p (runAt (m-1)) (bitAt 0)

theorem relabel_oneHot {m : ℕ} [NeZero m] (f : ι → ℕ) (p : ι) (bitAt runAt : Fin m → ι)
    (g h : ℕ → ℕ) (hg : ∀ i : Fin m, f (bitAt i) = g i.val)
    (hh : ∀ i : Fin m, f (runAt i) = h i.val) :
    relabel f (oneHot p bitAt runAt) = oneHotAt (f p) g h m := by
  have zero : (0 : Fin m).val = 0 := Fin.val_zero m
  have last : (lastIndex m).val = m - 1 := rfl
  rw [oneHot, relabel_append, relabel_append, relabel_stepGate, relabel_flatMap,
    relabel_finish, oneHotAt]
  simp only [hg, hh, zero, last]
  congr 2
  apply flatMap_finRange
  intro j
  rw [stage, relabel_advance, hh, hg, hh]
  rfl

end B0015.Search
