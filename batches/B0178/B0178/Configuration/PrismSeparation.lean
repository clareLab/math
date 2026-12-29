module

public import B0178.Configuration.PrismPencils

@[expose] public section

namespace B0178

open PrismPoint

variable {N l : ℕ} {K : Type} [Field K] {t : PrismParam N → K}
  {x y z : PrismPoint N l} {i j : Fin (prismSize N)}

theorem HasSlope.reverse {ι : Type} [DecidableEq ι] {f g : (ι → K) → K} {q : ι} {a : K}
    (h : HasSlope (f - g) q a) : HasSlope (g - f) q (-a) := by
  intro t u v
  rw [neg_mul, ← h t u v]
  simp only [Pi.sub_apply]
  abel

theorem exists_slope_separating_edges (c : Fin 2) (h : prismPosition i + 3 ≤ prismPosition j)
    (hn : j ≠ prismPrev i) (hx : OnPencil .X x) (hpow : ∀ q k, x ≠ power q k) :
    ∃ (q : RungParam N) (a b : K), HasSlope (prismValue x) (.inl q) a ∧
      HasSlope (prismValue (l := l) (edge c i) - prismValue (l := l) (edge c j)) (.inl q) b ∧
      ((a = 0 ∧ b ≠ 0) ∨ (a ≠ 0 ∧ b = 0)) := by
  obtain ⟨k, hk, hk'⟩ := exists_rungParam_between (show prismPosition i + 2 ≤ prismPosition j
    by omega)
  have he (hx' : HasSlope (prismValue (K := K) x) (.inl k) 0) :
      ∃ (q : RungParam N) (a b : K), HasSlope (prismValue x) (.inl q) a ∧
        HasSlope (prismValue (l := l) (edge c i) - prismValue (l := l) (edge c j)) (.inl q) b ∧
        ((a = 0 ∧ b ≠ 0) ∨ (a ≠ 0 ∧ b = 0)) :=
    ⟨k, 0, _, hx', (hasSlope_edge_rung c i k).sub (hasSlope_edge_rung c j k),
      Or.inl ⟨rfl, by simp [hk, not_lt.mpr hk', prismSign_one_ne_zero]⟩⟩
  rcases hx.cases_X with rfl | rfl | ⟨r, rfl⟩ | ⟨d, rfl⟩ | ⟨q, k', rfl⟩
  · exact he (hasSlope_A _)
  · exact he (hasSlope_X1 _)
  · exact exists_slope_separating_rung c h hn r
  · apply he
    simpa using hasSlope_base (K := K) (l := l) d (.inl k)
  · exact (hpow q k' rfl).elim

namespace IsPrismAssignment

theorem ne_of_slope_sub (ht : IsPrismAssignment l t) (x y z : PrismPoint N l)
    {q : PrismParam N} {a b : K} (hx : HasSlope (prismValue x) q a)
    (hyz : HasSlope (prismValue z - prismValue y) q b) (h : a ≠ b) :
    prismValue x t ≠ prismValue z t - prismValue y t :=
  ht.avoids x y z ((hx.sub hyz).sparse (sub_ne_zero.mpr h))

theorem ne_nonadjacent (ht : IsPrismAssignment l t) (hx : OnPencil .X x)
    (c : Fin 2) (hij : i.val % 2 ≠ j.val % 2) (hi : i ≠ prismPrev j) (hj : j ≠ prismPrev i) :
    prismValue x t ≠ prismValue (l := l) (edge c i) t - prismValue (l := l) (edge c j) t := by
  by_cases hp : ∃ q k, x = power q k
  · obtain ⟨q, k, rfl⟩ := hp
    obtain ⟨a, ha⟩ := hasSlope_edge (K := K) (l := l) c i q
    obtain ⟨b, hb⟩ := hasSlope_edge (K := K) (l := l) c j q
    exact ht.power_ne_sub q k _ _ hb ha
  push Not at hp
  have h₁ : prismPosition j ≠ prismPosition i + 1 := fun he =>
    hi (by rw [prismPosition_next he, prismPrev_prismNext])
  have h₂ : prismPosition i ≠ prismPosition j + 1 := fun he =>
    hj (by rw [prismPosition_next he, prismPrev_prismNext])
  have h₃ := prismPosition_parity i
  have h₄ := prismPosition_parity j
  by_cases h : prismPosition i + 3 ≤ prismPosition j
  · obtain ⟨q, a, b, ha, hb, hne⟩ := exists_slope_separating_edges (K := K) c h hj hx hp
    exact ht.ne_of_slope_sub _ _ _ ha hb (by rcases hne with h | h <;> grind)
  · have h' : prismPosition j + 3 ≤ prismPosition i := by omega
    obtain ⟨q, a, b, ha, hb, hne⟩ := exists_slope_separating_edges (K := K) c h' hi hx hp
    apply ht.ne_of_slope_sub _ _ _ ha hb.reverse
    rcases hne with ⟨rfl, hb⟩ | ⟨ha, rfl⟩ <;> simp_all

theorem ne_other_cycle (ht : IsPrismAssignment l t) (hx : OnPencil .X x)
    {c d : Fin 2} (h : c ≠ d) (i j : Fin (prismSize N)) :
    prismValue x t ≠ prismValue (l := l) (edge c i) t - prismValue (l := l) (edge d j) t := by
  have hc := (hasSlope_edge_base (K := K) (l := l) c c i).sub
    (hasSlope_edge_base (l := l) d c j)
  have hd := (hasSlope_edge_base (K := K) (l := l) c d i).sub
    (hasSlope_edge_base (l := l) d d j)
  rcases hx.cases_X with rfl | rfl | ⟨r, rfl⟩ | ⟨e, rfl⟩ | ⟨q, k, rfl⟩
  · exact ht.ne_of_slope_sub _ _ _ (hasSlope_A _) hc (by simp [h.symm])
  · exact ht.ne_of_slope_sub _ _ _ (hasSlope_X1 _) hc (by simp [h.symm])
  · exact ht.ne_of_slope_sub _ _ _ (hasSlope_rung_base r _) hc (by simp [h.symm])
  · by_cases he : e = c
    · exact ht.ne_of_slope_sub _ _ _ (hasSlope_base e _) hd (by simp [he, h])
    · exact ht.ne_of_slope_sub _ _ _ (hasSlope_base e _) hc (by simp [he, h.symm])
  · obtain ⟨a, ha⟩ := hasSlope_edge (K := K) (l := l) c i q
    obtain ⟨b, hb⟩ := hasSlope_edge (K := K) (l := l) d j q
    exact ht.power_ne_sub q k _ _ hb ha

end IsPrismAssignment

end B0178
