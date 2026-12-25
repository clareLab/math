module

public import B0015.Search.Layout
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0015.Search

variable {ι α : Type} {n d : ℕ}

private theorem all_exact {L : List α} {g : α → Formula ι} (h : ∀ a, Exact (g a)) :
    Exact (L.flatMap g) := List.forall_mem_flatMap.mpr fun i _ => h i

private theorem appears {L : List α} {g : α → Formula ι} {i : ι} {a : α}
    (mem : a ∈ L) (seen : Occurs (g a) i) : Occurs (L.flatMap g) i := by
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp seen
  obtain ⟨c, hc, hl⟩ := List.mem_flatten.mp hl
  exact List.mem_map_of_mem (List.mem_flatten.mpr
    ⟨c, List.mem_flatMap.mpr ⟨a, mem, hc⟩, hl⟩)

private theorem selects_exact (n d : ℕ) : Exact (selects n d) := by
  refine Exact.append (Exact.append (oneHot_exact _ _ _ ?_ ?_ ?_ ?_)
    (oneHot_exact _ _ _ ?_ ?_ ?_ ?_)) (all_exact ?_)
  · simp [polarity, uEq]
  · simp [polarity, uLe]
  · simp [uEq, uLe]
  · intro i j h
    simpa [uLe] using h
  · simp [polarity, vEq]
  · simp [polarity, vLe]
  · simp [vEq, vLe]
  · intro i j h
    simpa [vLe] using h
  · intro ij
    apply both_exact
    simp [polarity, uEq, vEq, selector]

theorem compile_exact (F : Formula (Fin n)) (T : Table n d) (k : ℕ) (valid : Exact F) :
    Exact (compile F T k) := by
  refine Exact.append (Exact.append (Exact.append ?_ ?_) (selects_exact n d)) (all_exact ?_)
  · intro c hc
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
    obtain ⟨length, nd⟩ := valid a ha
    refine ⟨(List.length_map _).trans length, ?_⟩
    have inj : Function.Injective (src (n := n) (d := d)) := by
      intro i j h
      simpa [src] using h
    simpa only [List.map_map, Function.comp_def] using nd.map inj
  · intro c hc
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
    simp [polarity, codeVar, src]
  · intro ij
    refine Exact.append (all_exact ?_) (all_exact ?_)
    · intro rs
      simp [Exact, guard, polarity, selector, codeVar]
    · intro i
      simp [Exact, guard, polarity, selector, src]

private theorem selects_occurs (w : Var n d) (inAux : ∃ t, w = Sum.inr t)
    (notCodeVar : ∀ t, w ≠ codeVar t) : Occurs (selects n d) w := by
  have pair (ij : Cell d)
      (hit : w ∈ [polarity, uEq (binary d ij.1), vEq (binary d ij.2), selector ij]) :
      Occurs (selects n d) w :=
    (occurs_append ..).mpr (.inr (appears (mem_each (cellIndex d) ij) ((both_occurs ..).mpr hit)))
  obtain ⟨t, rfl⟩ := inAux
  rcases t with j | i | i | i | i | ij | ij
  · have eq := Fin.eq_zero j
    subst j
    exact pair (zeroCell d) (.head _)
  · apply pair ((binary d).symm i, (zeroCell d).2)
    simp [uEq]
  · exact (occurs_append ..).mpr (.inl ((occurs_append ..).mpr (.inl (oneHot_occurs _ _ _ i))))
  · apply pair ((zeroCell d).1, (binary d).symm i)
    simp [vEq]
  · exact (occurs_append ..).mpr (.inl ((occurs_append ..).mpr (.inr (oneHot_occurs _ _ _ i))))
  · apply pair ij
    simp [selector]
  · exact (notCodeVar ij rfl).elim

theorem compile_occurs (F : Formula (Fin n)) (T : Table n d) (k : ℕ) (i : Var n d) :
    Occurs (compile F T k) i := by
  have sel {w : Var n d} (a : ∃ t, w = Sum.inr t) (b : ∀ t, w ≠ codeVar t) :
      Occurs (compile F T k) w :=
    (occurs_append ..).mpr (.inl ((occurs_append ..).mpr (.inr (selects_occurs w a b))))
  rcases i with t | w
  · refine (occurs_append ..).mpr (.inl ((occurs_append ..).mpr
      (.inl ((occurs_append ..).mpr (.inr ?_)))))
    have mem : [(polarity,true), (codeVar (zeroCell d),false), (src t,true)] ∈ padding n d :=
      List.mem_map_of_mem (List.mem_finRange t)
    exact List.mem_map.mpr ⟨(src t,true), List.mem_flatten.mpr ⟨_,mem, by simp⟩, rfl⟩
  · by_cases field : ∃ t, (Sum.inr w : Var n d) = codeVar t
    · obtain ⟨t, eq⟩ := field
      rw [eq]
      refine (occurs_append ..).mpr (.inr (appears (mem_each (cellIndex d) (zeroCell d))
        ((occurs_append ..).mpr (.inl (appears (mem_each (cellIndex d) t) ?_)))))
      simp [Occurs, guard]
    · exact sel ⟨w,rfl⟩ fun t eq => field ⟨t,eq⟩

private theorem prefix_count (n k : ℕ) :
    ((List.finRange n).filter fun i => decide (i.val < k)).length = min n k := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [List.finRange_succ, List.filter_cons, List.filter_map]
      simp [Function.comp_def, ih]

theorem compile_length (F : Formula (Fin n)) (T : Table n d) (k : ℕ) :
    (compile F T k).length = F.length + n + 16 * 2^d + 6*(2^d)^2 +
      (2^d)^2 * (2*(2^d)^2 + 2*min n k) := by
  have two (p a b : Var n d) (lo hi : Bool) : (guard p a b lo hi).length = 2 := rfl
  simp only [compile, lift, padding, selects, lines, bind, List.length_append, List.length_map,
    List.length_flatMap, List.length_finRange, oneHot_length, both_length, two,
    List.map_const', List.sum_replicate_nat, each_length, prefix_count]
  ring

end B0015.Search
