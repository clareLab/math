module

public import B0178.Configuration.PrismDistinct

@[expose] public section

namespace B0178

open PrismPoint

variable {N l : ℕ} {K : Type} [Field K] {t : PrismParam N → K}
  {x y : PrismPoint N l}

theorem OnPencil.cases_X (hx : OnPencil .X x) :
    x = A ∨ x = X1 ∨ (∃ i, x = rung i) ∨ (∃ c, x = base c) ∨ ∃ q k, x = power q k := by
  cases x <;> simp_all [OnPencil, PrismLine.Mem]

theorem OnPencil.cases_Y (hx : OnPencil .Y x) :
    x = B ∨ ∃ c i, x = edge c i ∧ i.val % 2 = 0 := by
  cases x <;> simp_all [OnPencil, PrismLine.Mem]

theorem OnPencil.cases_Z (hx : OnPencil .Z x) :
    x = Z0 ∨ ∃ c i, x = edge c i ∧ i.val % 2 = 1 := by
  cases x <;> simp_all [OnPencil, PrismLine.Mem]

namespace IsPrismAssignment

theorem rung_ne_A (ht : IsPrismAssignment l t) (i : PrismRung N) :
    prismValue (l := l) (rung i) t ≠ prismValue (l := l) A t := by
  obtain ⟨k, a, ha, hn⟩ := exists_slope_rung (K := K) (l := l) i
  exact ht.ne_of_slope _ _ ha (hasSlope_A _) hn

theorem rung_ne_X1 (ht : IsPrismAssignment l t) (i : PrismRung N) :
    prismValue (l := l) (rung i) t ≠ prismValue (l := l) X1 t := by
  obtain ⟨k, a, ha, hn⟩ := exists_slope_rung (K := K) (l := l) i
  exact ht.ne_of_slope _ _ ha (hasSlope_X1 _) hn

theorem rung_ne_base (ht : IsPrismAssignment l t) (i : PrismRung N) (c : Fin 2) :
    prismValue (l := l) (rung i) t ≠ prismValue (l := l) (base c) t :=
  ht.ne_of_slope _ _ (hasSlope_rung_base i c) (hasSlope_base c _) (by simp)

theorem power_ne_rung (ht : IsPrismAssignment l t) (q : PrismParam N)
    (k : Fin ((chainKinds l).length - 1)) (i : PrismRung N) :
    prismValue (power q k) t ≠ prismValue (l := l) (rung i) t := by
  obtain ⟨a, h⟩ := hasSlope_rung (K := K) (l := l) i q
  exact ht.power_ne q k _ h

theorem distinct_X (ht : IsPrismAssignment l t) (hx : OnPencil .X x) (hy : OnPencil .X y)
    (hne : x ≠ y) : prismValue x t ≠ prismValue y t := by
  rcases hx.cases_X with rfl | rfl | ⟨i, rfl⟩ | ⟨c, rfl⟩ | ⟨q, k, rfl⟩ <;>
    rcases hy.cases_X with rfl | rfl | ⟨j, rfl⟩ | ⟨d, rfl⟩ | ⟨q', k', rfl⟩
  · exact (hne rfl).elim
  · exact zero_ne_one
  · exact (ht.rung_ne_A j).symm
  · exact (ne_zero_of_pow_eq_one ht.prime.ne_zero (ht.roots (.inr d)).1).symm
  · exact (ht.power_ne q' k' A (hasSlope_A _)).symm
  · exact one_ne_zero
  · exact (hne rfl).elim
  · exact (ht.rung_ne_X1 j).symm
  · exact (ht.roots (.inr d)).2.symm
  · exact (ht.power_ne q' k' X1 (hasSlope_X1 _)).symm
  · exact ht.rung_ne_A i
  · exact ht.rung_ne_X1 i
  · obtain ⟨r, a, b, hi, hj, hab⟩ := exists_slope_rung_ne (K := K) (l := l)
      (show i ≠ j from fun he => hne (he ▸ rfl))
    exact ht.ne_of_slope _ _ hi hj hab
  · exact ht.rung_ne_base i d
  · exact (ht.power_ne_rung q' k' i).symm
  · exact ne_zero_of_pow_eq_one ht.prime.ne_zero (ht.roots (.inr c)).1
  · exact (ht.roots (.inr c)).2
  · exact (ht.rung_ne_base j c).symm
  · have h : d ≠ c := fun he => hne (he ▸ rfl)
    exact ht.ne_of_slope _ _ (hasSlope_base c (.inr c)) (hasSlope_base d _) (by simp [h])
  · exact (ht.power_ne q' k' (base c) (hasSlope_base c _)).symm
  · exact ht.power_ne q k A (hasSlope_A _)
  · exact ht.power_ne q k X1 (hasSlope_X1 _)
  · exact ht.power_ne_rung q k j
  · exact ht.power_ne q k (base d) (hasSlope_base d _)
  · exact ht.power_ne_power q q' k k' hne

theorem distinct_horizontal (ht : IsPrismAssignment l t)
    (h : (OnPencil .Y x ∧ OnPencil .Y y) ∨ (OnPencil .Z x ∧ OnPencil .Z y))
    (hne : x ≠ y) : prismValue x t ≠ prismValue y t := by
  have he {c d : Fin 2} {i j : Fin (prismSize N)} (hi : i.val % 2 = j.val % 2)
      (hn : (edge c i : PrismPoint N l) ≠ edge d j) :
      prismValue (l := l) (edge c i) t ≠ prismValue (l := l) (edge d j) t := by
    apply ht.edge_ne_edge
    by_cases h : c = d
    · exact Or.inr ⟨fun h' => hn (by rw [h, h']), hi⟩
    exact Or.inl h
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rcases hx.cases_Y with rfl | ⟨c, i, rfl, hi⟩ <;>
      rcases hy.cases_Y with rfl | ⟨d, j, rfl, hj⟩
    · exact (hne rfl).elim
    · exact (ht.edge_ne_zero d j).symm
    · exact ht.edge_ne_zero c i
    · exact he (hi.trans hj.symm) hne
  · rcases hx.cases_Z with rfl | ⟨c, i, rfl, hi⟩ <;>
      rcases hy.cases_Z with rfl | ⟨d, j, rfl, hj⟩
    · exact (hne rfl).elim
    · exact (ht.edge_ne_zero d j).symm
    · exact ht.edge_ne_zero c i
    · exact he (hi.trans hj.symm) hne

end IsPrismAssignment

end B0178
