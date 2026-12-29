module

public import B0178.Configuration.PrismSeparation
public import B0178.Valuation.PrismTree

@[expose] public section

namespace B0178

open PrismPoint

variable {N l : ℕ} {K : Type} [Field K] {t : PrismParam N → K}
  {x y z : PrismPoint N l} {i j : Fin (prismSize N)}

namespace IsPrismAssignment

theorem ne_one_edge (ht : IsPrismAssignment l t) (hx : OnPencil .X x)
    (c : Fin 2) (hi : i ≠ prismZero N)
    (h : y = B ∧ z = edge c i ∨ y = edge c i ∧ z = Z0) :
    prismValue x t ≠ prismValue z t - prismValue y t := by
  obtain ⟨q, a, ha, hn⟩ := exists_slope_edge_rung (K := K) (l := l) c hi
  have hb : ∃ b : K, HasSlope (prismValue z - prismValue y) (.inr c) b ∧ b ≠ 0 := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, (hasSlope_edge_base c c i).sub (hasSlope_B _), by simp⟩
    · exact ⟨_, (hasSlope_Z0 _).sub (hasSlope_edge_base c c i), by simp⟩
  have hr : ∃ b : K, HasSlope (prismValue z - prismValue y) (.inl q) b ∧ b ≠ 0 := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, ha.sub (hasSlope_B _), by simpa using hn⟩
    · exact ⟨_, (hasSlope_Z0 _).sub ha, by simpa using hn⟩
  obtain ⟨b, hb, hb'⟩ := hb
  obtain ⟨r, hr, hr'⟩ := hr
  rcases hx.cases_X with rfl | rfl | ⟨k, rfl⟩ | ⟨d, rfl⟩ | ⟨u, k, rfl⟩
  · exact ht.ne_of_slope_sub _ _ _ (hasSlope_A _) hb hb'.symm
  · exact ht.ne_of_slope_sub _ _ _ (hasSlope_X1 _) hb hb'.symm
  · exact ht.ne_of_slope_sub _ _ _ (hasSlope_rung_base k c) hb hb'.symm
  · exact ht.ne_of_slope_sub _ _ _ (hasSlope_base d _) hr (by simpa using hr'.symm)
  · obtain ⟨s, hs⟩ := hasSlope_edge (K := K) (l := l) c i u
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ht.power_ne_sub _ _ _ _ (hasSlope_B _) hs
    · exact ht.power_ne_sub _ _ _ _ hs (hasSlope_Z0 _)

theorem vertex_eq (ht : IsPrismAssignment l t) (c : Fin 2) (i : Fin (prismSize N)) :
    prismValue (l := l) (xVertex c i) t =
      if i.val % 2 = 0 then prismValue (l := l) (edge c (prismPrev i)) t -
        prismValue (l := l) (edge c i) t
      else prismValue (l := l) (edge c i) t - prismValue (l := l) (edge c (prismPrev i)) t :=
  satisfiesPrismEquations_prismAssignment (l := l) t ht.dvd c i

theorem transversal_of_edges (ht : IsPrismAssignment l t) (hx : OnPencil .X x)
    (c d : Fin 2) (hi : i.val % 2 = 0) (hj : j.val % 2 = 1)
    (he : prismValue x t = prismValue (l := l) (edge d j) t - prismValue (l := l) (edge c i) t) :
    ∃ D : PrismLine N l, D.Mem x ∧ D.Mem (edge c i) ∧ D.Mem (edge d j) := by
  by_cases h : d = c
  · subst d
    by_cases h₁ : i = prismPrev j
    · subst i
      have hh := ht.vertex_eq c j
      rw [ite_eq_right (by omega)] at hh
      have heq : x = xVertex c j := by
        by_contra hn
        exact ht.distinct_X hx (onPencil_xVertex c j) hn (he.trans hh.symm)
      exact ⟨.vertex c j, by simp [PrismLine.Mem, heq]⟩
    by_cases h₂ : j = prismPrev i
    · subst j
      have hh := ht.vertex_eq c i
      rw [ite_eq_left hi] at hh
      have heq : x = xVertex c i := by
        by_contra hn
        exact ht.distinct_X hx (onPencil_xVertex c i) hn (he.trans hh.symm)
      exact ⟨.vertex c i, by simp [PrismLine.Mem, heq]⟩
    exact (ht.ne_nonadjacent hx c (by omega) h₂ h₁ he).elim
  exact (ht.ne_other_cycle hx h j i he).elim

theorem transversal (ht : IsPrismAssignment l t) (hx : OnPencil .X x)
    (hy : OnPencil .Y y) (hz : OnPencil .Z z)
    (he : prismValue x t = prismValue z t - prismValue y t) :
    ∃ D : PrismLine N l, D.Mem x ∧ D.Mem y ∧ D.Mem z := by
  rcases hy.cases_Y with rfl | ⟨c, i, rfl, hi⟩ <;>
    rcases hz.cases_Z with rfl | ⟨d, j, rfl, hj⟩
  · have heq : x = A := by
      by_contra hn
      apply ht.distinct_X (y := A) hx ⟨trivial, by simp⟩ hn
      change prismValue x t = (0 : K)
      change prismValue x t = 0 - 0 at he
      simpa using he
    exact ⟨.AB, by simp [PrismLine.Mem, heq]⟩
  · have hn : j ≠ prismZero N := fun h => by simp [h, prismZero] at hj
    exact (ht.ne_one_edge hx d hn (Or.inl ⟨rfl, rfl⟩) he).elim
  · by_cases hi₀ : i = prismZero N
    · subst i
      have heq : x = base c := by
        by_contra hn
        apply ht.distinct_X (y := base c) hx ⟨trivial, by simp⟩ hn
        rw [he, eq_comm, eq_sub_iff_add_eq]
        exact prismFlow_transfer (l := l) t 1 c
      exact ⟨.transfer c, by simp [PrismLine.Mem, heq]⟩
    exact (ht.ne_one_edge hx c hi₀ (Or.inr ⟨rfl, rfl⟩) he).elim
  · exact ht.transversal_of_edges hx c d hi hj he

end IsPrismAssignment

end B0178
