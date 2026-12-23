module

public import B0047.Cut.Basic

@[expose] public section

namespace B0047

variable {V : Type} [Fintype V] [DecidableEq V]

def edgeW (a b : V) (c : ℝ) : V → V → ℝ := fun u v =>
  (if u = a ∧ v = b then c else 0) + (if u = b ∧ v = a then c else 0)

noncomputable def edgeSum : List (V × V × ℕ) → ℝ → V → V → ℝ
  | [], _ => 0
  | e :: E, d => edgeW e.1 e.2.1 (e.2.2 / d) + edgeSum E d

def cutList (E : List (V × V × ℕ)) (X : Finset V) : ℕ :=
  (E.map fun e => if (e.1 ∈ X ↔ e.2.1 ∈ X) then 0 else e.2.2).sum

omit [Fintype V] in
theorem cutList_cons (e : V × V × ℕ) (E : List (V × V × ℕ)) (X : Finset V) :
    cutList (e :: E) X = (if (e.1 ∈ X ↔ e.2.1 ∈ X) then 0 else e.2.2) + cutList E X := by
  simp only [cutList, List.map_cons, List.sum_cons]

theorem sum_sum_ite_and (a b : V) (f : V → V → ℝ) :
    ∑ u, ∑ v, (if u = a ∧ v = b then f u v else 0) = f a b := by
  rw [Fintype.sum_eq_single a, Fintype.sum_eq_single b]
  · simp
  · intro v hv
    simp [hv]
  · intro u hu
    exact Finset.sum_eq_zero fun v _ => by simp [hu]

theorem cutWeight_edgeW (a b : V) (c : ℝ) (X : Finset V) :
    cutWeight (edgeW a b c) X = if (a ∈ X ↔ b ∈ X) then 0 else c := by
  rw [cutWeight_eq_ind]
  have h : ∀ u v, edgeW a b c u v * (ind X u * (1 - ind X v)) =
      (if u = a ∧ v = b then c * (ind X u * (1 - ind X v)) else 0) +
        (if u = b ∧ v = a then c * (ind X u * (1 - ind X v)) else 0) := by
    intro u v
    simp only [edgeW]
    split_ifs <;> ring
  simp only [h, Finset.sum_add_distrib, sum_sum_ite_and]
  by_cases ha : a ∈ X <;> by_cases hb : b ∈ X <;> simp [ind, ha, hb]

theorem cutWeight_edgeSum (E : List (V × V × ℕ)) (d : ℝ) (X : Finset V) :
    cutWeight (edgeSum E d) X = (cutList E X : ℝ) / d := by
  induction E with
  | nil =>
    simp [edgeSum, cutList, cutWeight]
  | cons e E ih =>
    rw [edgeSum, cutWeight_add, ih, cutWeight_edgeW, cutList_cons]
    push_cast
    split_ifs <;> ring

theorem inf'_natCast_div {α : Type} [Fintype α] [Nonempty α] (f : α → ℕ) {d : ℝ} (hd : 0 < d) :
    Finset.univ.inf' Finset.univ_nonempty (fun x => (f x : ℝ) / d) =
      ((Finset.univ.inf' Finset.univ_nonempty f : ℕ) : ℝ) / d :=
  (Finset.apply_inf'_eq_inf'_comp _ (fun n : ℕ => (n : ℝ) / d) fun x y => by
    simp [min_div_div_right hd.le]).symm

end B0047
