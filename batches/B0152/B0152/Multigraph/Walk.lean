module

public import B0073.Construction.Cycle
public import B0073.Graph.Potential

@[expose] public section

namespace B0152

open B0073

variable {V A : Type*} {ends : A → V × V}

theorem IsWalk.append {x y z : V} {s t : List (A × V)} (hs : IsWalk ends x s y)
    (ht : IsWalk ends y t z) : IsWalk ends x (s ++ t) z := by
  induction hs with
  | nil u => exact ht
  | cons ha _ ih => exact IsWalk.cons ha (ih ht)

theorem IsWalk.of_append {x z : V} {s t : List (A × V)} (h : IsWalk ends x (s ++ t) z) :
    ∃ y, IsWalk ends x s y ∧ IsWalk ends y t z := by
  induction s generalizing x with
  | nil => exact ⟨x, IsWalk.nil x, h⟩
  | cons q s ih =>
    obtain ⟨a, w⟩ := q
    rw [List.cons_append] at h
    cases h with
    | cons ha hs =>
      obtain ⟨y, h1, h2⟩ := ih hs
      exact ⟨y, IsWalk.cons ha h1, h2⟩

theorem IsWalk.mem_last {x y : V} {s : List (A × V)} (h : IsWalk ends x s y) :
    y ∈ walkVertices x s := by
  induction h with
  | nil u => simp [walkVertices]
  | cons _ _ ih => exact List.mem_cons_of_mem _ ih

theorem IsWalk.ends_mem {x y : V} {s : List (A × V)} (h : IsWalk ends x s y) {r : A × V}
    (hr : r ∈ s) : (ends r.1).1 ∈ walkVertices x s ∧ (ends r.1).2 ∈ walkVertices x s := by
  induction h with
  | nil u => simp at hr
  | @cons u w z a s ha hs ih =>
    have hsub : walkVertices w s ⊆ walkVertices u ((a, w) :: s) :=
      fun t ht => List.mem_cons_of_mem _ ht
    rcases List.mem_cons.1 hr with rfl | hr
    · have hu : u ∈ walkVertices u ((a, w) :: s) := List.mem_cons_self
      have hw : w ∈ walkVertices u ((a, w) :: s) :=
        List.mem_cons_of_mem _ List.mem_cons_self
      show (ends a).1 ∈ _ ∧ (ends a).2 ∈ _
      rcases ha with ha | ha <;> rw [ha]
      · exact ⟨hu, hw⟩
      · exact ⟨hw, hu⟩
    · exact ⟨hsub (ih hr).1, hsub (ih hr).2⟩

theorem IsWalk.exists_reverse {x y : V} {s : List (A × V)} (h : IsWalk ends x s y) :
    ∃ t, IsWalk ends y t x ∧ walkVertices y t = (walkVertices x s).reverse ∧
      t.map Prod.fst = (s.map Prod.fst).reverse := by
  induction h with
  | nil u => exact ⟨[], IsWalk.nil u, by simp [walkVertices], by simp⟩
  | @cons u w z a s ha hs ih =>
    obtain ⟨t, ht, hv, he⟩ := ih
    refine ⟨t ++ [(a, u)], ht.append_step ha.symm, ?_, ?_⟩
    · have e : walkVertices z (t ++ [(a, u)]) = walkVertices z t ++ [u] := by
        simp [walkVertices]
      rw [e, hv]
      simp [walkVertices]
    · simp [he]

theorem IsWalk.exists_suffix {u z w : V} {s : List (A × V)} (h : IsWalk ends u s z)
    (hw : w ∈ walkVertices u s) :
    ∃ t, IsWalk ends w t z ∧ t <:+ s ∧ walkVertices w t <:+ walkVertices u s := by
  induction h with
  | nil u =>
    simp only [walkVertices, List.map_nil, List.mem_singleton] at hw
    subst hw
    exact ⟨[], IsWalk.nil _, List.suffix_refl _, List.suffix_refl _⟩
  | @cons u w' z a s ha hs ih =>
    by_cases hwu : w = u
    · subst hwu
      exact ⟨_, IsWalk.cons ha hs, List.suffix_refl _, List.suffix_refl _⟩
    · have hw' : w ∈ walkVertices w' s := by
        simp only [walkVertices, List.map_cons, List.mem_cons, hwu, false_or] at hw
        exact List.mem_cons.2 hw
      obtain ⟨t, ht, hts, hv⟩ := ih hw'
      exact ⟨t, ht, hts.trans (List.suffix_cons _ _), hv.trans (List.suffix_cons _ _)⟩

theorem IsWalk.exists_path {x y : V} {s : List (A × V)} (h : IsWalk ends x s y) :
    ∃ t, IsWalk ends x t y ∧ (walkVertices x t).Nodup ∧ t.length ≤ s.length ∧
      ∀ q ∈ t, q ∈ s := by
  induction h with
  | nil u => exact ⟨[], IsWalk.nil u, by simp [walkVertices], le_rfl, by simp⟩
  | @cons u w z a s ha hs ih =>
    obtain ⟨t, ht, hnd, hlen, hmem⟩ := ih
    by_cases hu : u ∈ walkVertices w t
    · obtain ⟨t', ht', hts, hv⟩ := IsWalk.exists_suffix ht hu
      refine ⟨t', ht', hnd.sublist hv.sublist, ?_, fun q hq =>
        List.mem_cons_of_mem _ (hmem q (hts.subset hq))⟩
      have := hts.length_le
      simp only [List.length_cons]
      omega
    · refine ⟨(a, w) :: t, IsWalk.cons ha ht, List.nodup_cons.2 ⟨hu, hnd⟩, ?_, ?_⟩
      · simp only [List.length_cons]
        omega
      · intro q hq
        rcases List.mem_cons.1 hq with rfl | hq
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hmem q hq)

theorem IsWalk.not_mem_of_nodup {x y : V} {s₁ s₂ : List (A × V)} {q : A × V}
    (h : IsWalk ends x (s₁ ++ q :: s₂) y) (hnd : (walkVertices x (s₁ ++ q :: s₂)).Nodup) :
    (∀ r ∈ s₁, r.1 ≠ q.1) ∧ ∀ r ∈ s₂, r.1 ≠ q.1 := by
  obtain ⟨z, h₁, h₂⟩ := IsWalk.of_append h
  obtain ⟨a, w⟩ := q
  cases h₂ with
  | cons ha hs =>
    have e : walkVertices x (s₁ ++ (a, w) :: s₂) = walkVertices x s₁ ++ walkVertices w s₂ := by
      simp [walkVertices]
    rw [e, List.nodup_append] at hnd
    have hz := IsWalk.mem_last h₁
    have hw : w ∈ walkVertices w s₂ := List.mem_cons_self
    refine ⟨fun r hr hra => ?_, fun r hr hra => ?_⟩
    · have hm := IsWalk.ends_mem h₁ hr
      have hra' : r.1 = a := hra
      rw [hra'] at hm
      rcases ha with ha | ha <;> rw [ha] at hm
      · exact hnd.2.2 w hm.2 w hw rfl
      · exact hnd.2.2 w hm.1 w hw rfl
    · have hm := IsWalk.ends_mem hs hr
      have hra' : r.1 = a := hra
      rw [hra'] at hm
      rcases ha with ha | ha <;> rw [ha] at hm
      · exact hnd.2.2 z hz z hm.1 rfl
      · exact hnd.2.2 z hz z hm.2 rfl

theorem IsWalk.length_pos {x y : V} {s : List (A × V)} (h : IsWalk ends x s y) (hxy : x ≠ y) :
    1 ≤ s.length := by
  cases h with
  | nil u => exact absurd rfl hxy
  | cons _ _ => simp

theorem IsWalk.eq_of_isWalk {x y y' : V} {s : List (A × V)} (h : IsWalk ends x s y)
    (h' : IsWalk ends x s y') : y = y' := by
  induction h with
  | nil u =>
    cases h'
    rfl
  | cons _ _ ih =>
    cases h' with
    | cons _ h'' => exact ih h''

section Cycle

variable {n : ℕ}

def cyclicEdge (c : Fin (n + 1) → A) (t : ℕ) : A :=
  c ⟨t % (n + 1), Nat.mod_lt _ n.succ_pos⟩

theorem joins_cyclicEdge {c : Fin (n + 1) → A} {v : Fin (n + 1) → V} (h : IsCycle ends c v)
    (t : ℕ) : Joins ends (cyclicEdge c t) (cyclicVertex v t) (cyclicVertex v (t + 1)) := by
  have e : (⟨t % (n + 1), Nat.mod_lt _ n.succ_pos⟩ + 1 : Fin (n + 1)) =
      ⟨(t + 1) % (n + 1), Nat.mod_lt _ n.succ_pos⟩ := by
    apply Fin.ext
    rw [Fin.val_add, Fin.val_one', ← Nat.add_mod]
  have := h.2.2 ⟨t % (n + 1), Nat.mod_lt _ n.succ_pos⟩
  rw [e] at this
  exact this

def cycleWalk (c : Fin (n + 1) → A) (v : Fin (n + 1) → V) : ℕ → ℕ → List (A × V)
  | _, 0 => []
  | t, m + 1 => (cyclicEdge c t, cyclicVertex v (t + 1)) :: cycleWalk c v (t + 1) m

variable {c : Fin (n + 1) → A} {v : Fin (n + 1) → V}

theorem isWalk_cycleWalk (h : IsCycle ends c v) (t m : ℕ) :
    IsWalk ends (cyclicVertex v t) (cycleWalk c v t m) (cyclicVertex v (t + m)) := by
  induction m generalizing t with
  | zero => exact IsWalk.nil _
  | succ m ih =>
    have := ih (t + 1)
    rw [show t + 1 + m = t + (m + 1) by omega] at this
    exact IsWalk.cons (joins_cyclicEdge h t) this

theorem walkVertices_cycleWalk (t m : ℕ) :
    walkVertices (cyclicVertex v t) (cycleWalk c v t m) =
      (List.range (m + 1)).map fun j => cyclicVertex v (t + j) := by
  induction m generalizing t with
  | zero => simp [walkVertices, cycleWalk]
  | succ m ih =>
    have h1 : walkVertices (cyclicVertex v t) (cycleWalk c v t (m + 1)) =
        cyclicVertex v t :: walkVertices (cyclicVertex v (t + 1)) (cycleWalk c v (t + 1) m) :=
      rfl
    rw [h1, ih, (List.range_succ_eq_map : List.range (m + 1 + 1) = _), List.map_cons,
      List.map_map]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_apply, Nat.succ_eq_add_one]
    rw [show t + (j + 1) = t + 1 + j by omega]

theorem length_cycleWalk (t m : ℕ) : (cycleWalk c v t m).length = m := by
  induction m generalizing t with
  | zero => rfl
  | succ m ih => simp [cycleWalk, ih]

theorem nodup_cycleWalk (h : IsCycle ends c v) (t : ℕ) {m : ℕ} (hm : m ≤ n) :
    (walkVertices (cyclicVertex v t) (cycleWalk c v t m)).Nodup := by
  rw [walkVertices_cycleWalk]
  refine List.Nodup.map_on (fun x hx y hy hxy => ?_) List.nodup_range
  simp only [List.mem_range] at hx hy
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact cyclicVertex_ne h (s := t + x) (t := t + y) (by omega) (by omega) hxy
  · exact cyclicVertex_ne h (s := t + y) (t := t + x) (by omega) (by omega) hxy.symm

theorem mem_cycleWalk {t m : ℕ} {q : A × V} (hq : q ∈ cycleWalk c v t m) :
    ∃ j < m, q.1 = cyclicEdge c (t + j) := by
  induction m generalizing t with
  | zero => simp [cycleWalk] at hq
  | succ m ih =>
    simp only [cycleWalk, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact ⟨0, by omega, by simp⟩
    · obtain ⟨j, hj, hq⟩ := ih hq
      exact ⟨j + 1, by omega, by rw [hq, show t + 1 + j = t + (j + 1) by omega]⟩

theorem exists_walk_of_isCycle (h : IsCycle ends c v) (i : Fin (n + 1)) :
    ∃ s : List (A × V), IsWalk ends (v (i + 1)) s (v i) ∧ (walkVertices (v (i + 1)) s).Nodup ∧
      s.length = n ∧ ∀ q ∈ s, ∃ j, j ≠ i ∧ q.1 = c j := by
  have e1 : cyclicVertex v (i.val + 1) = v (i + 1) := by
    unfold cyclicVertex
    congr 1
    apply Fin.ext
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  have e2 : cyclicVertex v (i.val + 1 + n) = v i := by
    rw [show i.val + 1 + n = i.val + (n + 1) by omega, cyclicVertex_add]
    unfold cyclicVertex
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
  refine ⟨cycleWalk c v (i.val + 1) n, ?_, ?_, length_cycleWalk _ _, fun q hq => ?_⟩
  · rw [← e1, ← e2]
    exact isWalk_cycleWalk h _ _
  · rw [← e1]
    exact nodup_cycleWalk h _ le_rfl
  · obtain ⟨j, hj, hq⟩ := mem_cycleWalk hq
    refine ⟨⟨(i.val + 1 + j) % (n + 1), Nat.mod_lt _ n.succ_pos⟩, fun he => ?_, hq⟩
    have hm : (i.val + 1 + j) % (n + 1) = i.val % (n + 1) := by
      rw [Nat.mod_eq_of_lt i.isLt]
      exact congrArg Fin.val he
    have h0 := Nat.sub_mod_eq_zero_of_mod_eq hm
    rw [show i.val + 1 + j - i.val = j + 1 by omega, Nat.mod_eq_of_lt (by omega)] at h0
    omega

end Cycle

end B0152
