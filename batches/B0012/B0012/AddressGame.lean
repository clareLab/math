module

public import B0012.AddressMatrix

@[expose] public section

namespace B0012.Address
open Statements Finset

variable {m : ℕ} {y : Addr m → Bool}

def point (i : Fin m) : SelectorVar m → Bool :=
  Sum.elim (fun j => decide (i = j)) (fun j => decide (j.val ≤ i.val))

theorem chosen (i : Fin m) : select (point i) := by
  refine ⟨by simp [point], by simp [point], fun j => ?_⟩
  simp [point]
  omega

theorem has_point {z : SelectorVar m → Bool} (h : select z) : ∃ i, z (.inl i) = true :=
  reach (c := fun i => z (.inr i)) h.1 h.2.1 h.2.2

def location (g i j : Fin m) : XVar m → Bool := fun (l, t) =>
  if l = 0 then point g t else if l = 1 then point i t else point j t

theorem loc (g i j : Fin m) : selectsAll (location g i j) := by
  intro l
  unfold location
  by_cases a : l = 0
  · simpa only [a, ↓reduceIte] using chosen g
  by_cases b : l = 1
  · simpa only [ite_eq_right a, ite_eq_left b] using chosen i
  simpa only [a, b, ↓reduceIte] using chosen j

def normal (g : Fin m) : VVar m → Bool :=
  Sum.elim (Sum.elim (fun h => decide (h ≠ g)) (fun _ => false)) (fun _ => false)

def selectCell (a b : Fin m) (dim : Bool) : VVar m → Bool :=
  Sum.elim (Sum.elim (fun _ => true) (fun (l, t) => if l then point b t else point a t))
    (fun flag => if flag then dim else true)

theorem check_selectCell (g i j a b : Fin m) (u : Cell m → Bool)
    (hit : u (a, b) = true) (outside : (a, b) ≠ (i, j)) :
    check y (location g i j) u (selectCell a b (decide (i = a))) := by
  refine ⟨loc g i j, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro l
    cases l
    · exact ⟨Or.inr (chosen a).1, (chosen a).2⟩
    exact ⟨Or.inr (chosen b).1, (chosen b).2⟩
  · intro s t
    by_cases first : a = s
    · by_cases second : b = t
      · exact Or.inr (Or.inr (by rwa [← first, ← second]))
      exact Or.inr (Or.inl (by simp [selectCell, selector, point, second]))
    exact Or.inl (by simp [selectCell, selector, point, first])
  · intro s
    simp [selectCell, selector, point, location, axis]
    grind
  · intro t
    simp [selectCell, selector, point, location, axis]
    grind
  · exact fun _ => Or.inr (Or.inl rfl)
  exact fun _ _ _ => Or.inr (Or.inr rfl)

theorem strategy_of_input (win : ∃ z, y z = true) :
    ∃ x, ∀ u, ∃ v, check y x u v := by
  obtain ⟨⟨g, i, j⟩, good⟩ := win
  refine ⟨location g i j, fun u => ?_⟩
  by_cases other : ∃ z, u z = true ∧ z ≠ (i, j)
  · obtain ⟨⟨a, b⟩, hit, outside⟩ := other
    exact ⟨_, check_selectCell _ _ _ _ _ _ hit outside⟩
  refine ⟨normal g, loc g i j, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp [normal, extra, chain, selector]
  · exact fun _ _ => Or.inl rfl
  · exact fun _ => Or.inl rfl
  · exact fun _ => Or.inl rfl
  · intro h
    by_cases eq : h = g <;> simp [location, point, marked, normal, eq, extra, Ne.symm]
  intro h a b
  by_cases eq : h = g
  · subst h
    by_cases hit : u (a, b) = true
    · have pair : (a, b) = (i, j) := by_contra fun ne => other ⟨_, hit, ne⟩
      exact Or.inl (by rw [pair];exact good)
    exact Or.inr (Or.inl (by simp [hit]))
  exact Or.inr (Or.inr (by simp [normal, marked, eq]))

theorem input_of_strategy (win : ∃ x, ∀ u, ∃ v, check y x u v) : ∃ z, y z = true := by
  obtain ⟨x, all⟩ := win
  obtain ⟨_, first, _, _, _⟩ := all (fun _ => false)
  obtain ⟨g, hg⟩ := has_point (first 0)
  obtain ⟨i, hi⟩ := has_point (first 1)
  obtain ⟨j, hj⟩ := has_point (first 2)
  let u (z : Cell m) := decide (z = (i, j))
  obtain ⟨v, _, ⟨req, tab, row, col⟩, hmark, data⟩ := all u
  have off : v extra ≠ true := by
    intro on
    have find (l) : ∃ a : Fin m, v (selector l (.inl a)) = true :=
      has_point (z := fun t => v (selector l t))
        ⟨(req l).1.resolve_left (by simp [on]), (req l).2⟩
    obtain ⟨a, ma⟩ := find false
    obtain ⟨b, mb⟩ := find true
    have hit := ((tab a b).resolve_left (by simp [ma])).resolve_left (by simp [mb])
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (of_decide_eq_true hit)
    have one := ((row a).resolve_left (by simp [ma])).resolve_left (by simp [hi])
    have zero := ((col b).resolve_left (by simp [mb])).resolve_left (by simp [hj])
    exact Bool.false_ne_true (zero.symm.trans one)
  have shut := ((hmark g).resolve_left (by simp [hg])).resolve_left off
  exact ⟨(g, i, j), (data g i j).resolve_right (by simp [u, shut])⟩

end B0012.Address
