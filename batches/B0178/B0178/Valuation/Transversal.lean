module

public import B0178.Valuation.Prism

@[expose] public section

noncomputable section

namespace B0178

open PrismPoint

variable {N l : ℕ} {R : Type} [AddCommGroup R] [LinearOrder R]
  {ν : Finset (PrismPoint N l) → R}

def OnPencil (L : PrismLine N l) (x : PrismPoint N l) : Prop :=
  L.Mem x ∧ x ≠ P

variable {x y z : PrismPoint N l}

theorem OnPencil.notMem {L D : PrismLine N l} (hx : OnPencil L x) (hL : L.Mem P)
    (hD : D.Mem P) (h : L ≠ D) : ¬ D.Mem x := by
  intro hd
  exact h (Option.some.inj ((lineThrough_eq_some hx.2 hx.1 hL).symm.trans
    (lineThrough_eq_some hx.2 hd hD)))

theorem OnPencil.ne {L D : PrismLine N l} (hx : OnPencil L x) (hy : OnPencil D y)
    (hL : L.Mem P) (hD : D.Mem P) (h : L ≠ D) : x ≠ y :=
  fun he => hx.notMem hL hD h (he.symm ▸ hy.1)

theorem OnPencil.isBase {L D : PrismLine N l} (hx : OnPencil L x) (hy : OnPencil D y)
    (hL : L.Mem P) (hD : D.Mem P) (h : L ≠ D) :
    (prismMatroid N l).IsBase ↑({P, x, y} : Finset (PrismPoint N l)) := by
  rw [triple_swap₁₃]
  exact prismMatroid_isBase_of_mem L hx.1 hL hx.2 (hy.notMem hD hL h.symm)

theorem prism_exchange_pencil (hν : IsMatroidValuation (prismMatroid N l) ν)
    {D L J : PrismLine N l} {a : PrismPoint N l}
    (hd : D.Mem P) (hl : L.Mem P) (hj : J.Mem P)
    (hdl : D ≠ L) (hdj : D ≠ J)
    (hx : OnPencil D x) (ha : OnPencil D a) (hy : OnPencil L y) (hz : OnPencil J z) :
    ν {P, x, z} - ν {P, x, y} = ν {P, a, z} - ν {P, a, y} := by
  by_cases hxa : x = a
  · rw [hxa]
  have hbase {u v : PrismPoint N l}
      (h : (prismMatroid N l).IsBase ↑({P, u, v} : Finset (PrismPoint N l))) :
      (prismMatroid N l).IsBase ↑({v, u, P} : Finset (PrismPoint N l)) := by
    rwa [triple_swap₁₃]
  have h := exterior_exchange_eq hν (hx.ne hz hd hj hdj).symm (ha.ne hz hd hj hdj).symm
    hz.2 (hx.ne hy hd hl hdl).symm (ha.ne hy hd hl hdl).symm hy.2 hx.2 ha.2 hxa
    (hbase (hx.isBase hz hd hj hdj)) (hbase (ha.isBase hz hd hj hdj))
    (hbase (hx.isBase hy hd hl hdl)) (hbase (ha.isBase hy hd hl hdl))
    (prismMatroid_not_isBase D hx.1 ha.1 hd)
  rw [triple_swap₁₃ z x P, triple_swap₁₃ z a P, triple_swap₁₃ y x P, triple_swap₁₃ y a P] at h
  exact sub_eq_sub_iff_add_eq_add.mpr (sub_eq_sub_iff_add_eq_add.mp h |>.trans
    (add_comm _ _))

def IsLowerBound (ν : Finset (PrismPoint N l) → R) (x : PrismPoint N l) (r : R) : Prop :=
  (prismMatroid N l).IsBase ↑({x, B, A} : Finset (PrismPoint N l)) → r ≤ ν {x, B, A}

theorem prism_le_of_circuit [IsOrderedAddMonoid R]
    (hν : IsMatroidValuation (prismMatroid N l) ν)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hxp : x ≠ P) (hyp : y ≠ P) (hzp : z ≠ P)
    (hxyz : ¬ (prismMatroid N l).IsBase ↑({x, y, z} : Finset (PrismPoint N l)))
    (hyz' : (prismMatroid N l).IsBase ↑({P, y, z} : Finset (PrismPoint N l)))
    {a b c : R} (h₁ : a + ν {P, y, z} = b + ν {P, x, z})
    (h₂ : a + ν {P, y, z} = c + ν {P, x, y})
    (hy : IsLowerBound ν y b) (hz : IsLowerBound ν z c) : IsLowerBound ν x a := by
  intro hx
  have hxb : x ≠ B := by
    rintro rfl
    exact prismMatroid_not_isBase (a := B) (b := B) (c := A) .AB trivial trivial trivial hx
  have hxa : x ≠ A := by
    rintro rfl
    exact prismMatroid_not_isBase (a := A) (b := B) (c := A) .AB trivial trivial trivial hx
  obtain ⟨i, hi, h₃, h₄, h₅⟩ := hν _ _ hx hyz' x
    (by simp [Finset.mem_sdiff, hxp, hxy, hxz])
  rw [erase_triple_left hxb hxa] at h₃ h₅
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi.1 with rfl | rfl | rfl
  · rw [erase_triple_left hyp.symm hzp.symm] at h₄
    exact (hxyz h₄).elim
  · rw [erase_triple_mid hyp.symm hyz, triple_swap₁₂ x P z] at h₅
    exact le_of_add_le_add_right
      (h₁.le.trans ((add_le_add_left (hy h₃) _).trans h₅))
  · rw [erase_triple_right hzp.symm hyz, triple_swap₁₂ x P y] at h₅
    exact le_of_add_le_add_right
      (h₂.le.trans ((add_le_add_left (hz h₃) _).trans h₅))

end B0178
