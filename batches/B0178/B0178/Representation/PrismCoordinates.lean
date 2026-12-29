module

public import B0178.Representation.Prism

@[expose] public section

noncomputable section

namespace B0178

open PrismPoint

variable {N l : ℕ} {K : Type} [Field K]
  {S : Set (Finset (PrismPoint N l))} {v : PrismPoint N l → Fin 3 → K}

open scoped Classical in
def prismCoordinate (v : PrismPoint N l → Fin 3 → K) (x : PrismPoint N l) : K :=
  if PrismLine.Mem .Y x then v x 0 / v x 2 * (v Z0 2 / v Z0 1)
  else v x 0 / v x 1

theorem IsPrismRepresentation.unit_ne_zero (hv : IsPrismRepresentation S v)
    (hs : HasPrismBases S) : prismCoordinate v X1 ≠ prismCoordinate v A := by
  have hn := (hv.bases X1 B A (by simp) (by simp) (by simp)).mp hs.unit
  have hx : v X1 0 ≠ 0 := by simpa [detThree_eq, hv.left, hv.right] using hn
  have hx' := hv.left_ne_zero (x := X1) (by simp) (by simp) hs.unit_left
  simpa [prismCoordinate, PrismLine.Mem, hv.left] using div_ne_zero hx hx'

theorem IsPrismRepresentation.transversal (hv : IsPrismRepresentation S v)
    (hs : HasPrismBases S) {x y z : PrismPoint N l}
    (hx : OnPencil .X x) (hy : OnPencil .Y y) (hz : OnPencil .Z z)
    (hyb : y ≠ B) (hz₀ : z ≠ Z0)
    (hx₁ : ({P, B, x} : Finset _) ∈ S) (hy₂ : ({P, A, y} : Finset _) ∈ S)
    (hz₁ : ({P, B, z} : Finset _) ∈ S)
    (D : PrismLine N l) (hdx : D.Mem x) (hdy : D.Mem y) (hdz : D.Mem z) :
    prismCoordinate v x + prismCoordinate v y = prismCoordinate v z := by
  have ha : OnPencil .X (A : PrismPoint N l) := ⟨trivial, by simp⟩
  have hb : OnPencil .Y (B : PrismPoint N l) := ⟨trivial, by simp⟩
  have h₀ : OnPencil .Z (Z0 : PrismPoint N l) := ⟨trivial, by simp⟩
  have hne := hv.left_ne_zero hx.2 (hx.ne hb trivial trivial (by simp)) hx₁
  have hne' := hv.right_ne_zero hy.2 (hy.ne ha trivial trivial (by simp)) hy₂
  have hne'' := hv.left_ne_zero hz.2 (hz.ne hb trivial trivial (by simp)) hz₁
  have hne₀ := hv.left_ne_zero h₀.2 (by simp) hs.origin_left
  rw [prismCoordinate, ite_eq_right (hx.notMem (D := .Y) trivial trivial (by simp)),
    prismCoordinate, ite_eq_left hy.1, prismCoordinate,
    ite_eq_right (hz.notMem (D := .Y) trivial trivial (by simp))]
  refine affine_eq_of_detThree_eq_zero _ _ _ _ hne hne' hne'' hne₀ ?_ ?_ ?_
    (hv.detThree_eq_zero hs (hx.ne hy trivial trivial (by simp))
      (hx.ne hz trivial trivial (by simp)) (hy.ne hz trivial trivial (by simp)) D hdx hdy hdz)
  · by_cases h : x = A
    · simp [h, hv.left]
    have he := hv.detThree_eq_zero hs ha.2.symm hx.2.symm (Ne.symm h) .X trivial ha.1 hx.1
    simpa [detThree_eq, hv.point, hv.left] using he
  · have he := hv.detThree_eq_zero hs hb.2.symm hy.2.symm hyb.symm .Y trivial hb.1 hy.1
    simpa [detThree_eq, hv.point, hv.right] using he
  · have he := hv.detThree_eq_zero hs h₀.2.symm hz.2.symm hz₀.symm .Z trivial h₀.1 hz.1
    simpa [detThree_eq, hv.point, sub_eq_zero] using he

theorem IsPrismRepresentation.satisfiesPrismEquations (hv : IsPrismRepresentation S v)
    (hs : HasPrismBases S) : SatisfiesPrismEquations (prismCoordinate v) := by
  intro c i
  have hp := parity_prismPrev i
  split_ifs with h
  · rw [eq_sub_iff_add_eq]
    exact hv.transversal hs (onPencil_xVertex c i) (onPencil_edge_Y c i h)
      (onPencil_edge_Z c (prismPrev i) (by omega)) (by simp) (by simp) (hs.vertex c i)
      (hs.edge_right c i) (hs.edge_left c _ (by omega)) (.vertex c i)
      (by simp [PrismLine.Mem]) (by simp [PrismLine.Mem]) (by simp [PrismLine.Mem])
  · rw [eq_sub_iff_add_eq]
    exact hv.transversal hs (onPencil_xVertex c i) (onPencil_edge_Y c (prismPrev i) (by omega))
      (onPencil_edge_Z c i (by omega)) (by simp) (by simp) (hs.vertex c i)
      (hs.edge_right c _) (hs.edge_left c i (by omega)) (.vertex c i)
      (by simp [PrismLine.Mem]) (by simp [PrismLine.Mem]) (by simp [PrismLine.Mem])

theorem HasPrismBases.dvd_of_mem (hs : HasPrismBases S) {p : ℕ}
    (hp : p ∈ linearCharacteristicSetOfBases S) : p ∣ N := by
  obtain ⟨L, _, u, rfl, hu⟩ := hs.exists_representation hp
  exact (hu.satisfiesPrismEquations hs).ringChar_dvd (hu.unit_ne_zero hs)

theorem exists_initialBases_dvd {R : Type} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] (hl : 2 ≤ l)
    {ν : Finset (PrismPoint N l) → R} (hν : IsMatroidValuation (prismMatroid N l) ν) :
    ∃ a : PrismPoint N l → R,
      ∀ p ∈ linearCharacteristicSetOfBases (initialBases (prismMatroid N l) ν a), p ∣ N := by
  obtain ⟨a, ha⟩ := exists_hasPrismBases hν hl
  exact ⟨a, fun _ => ha.dvd_of_mem⟩

end B0178
