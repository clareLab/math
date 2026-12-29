module

public import B0181.Configuration.GateBases
public import B0181.Configuration.ReciprocalEquations
public import B0178.Valuation.Rank3

@[expose] public section

noncomputable section

open B0178

namespace B0181

open GatePoint

variable {Λ A M R : Type} [Finite Λ] [Finite A] [Finite M] [DecidableEq (GatePoint Λ A M)]
  [AddCommGroup R] [LinearOrder R] {S : GateSystem Λ A M} {hS : S.IsAdmissible}
  {ν : Finset (GatePoint Λ A M) → R}

def lineDifference (ν : Finset (GatePoint Λ A M) → R) (o : GatePoint Λ A M) (x : Λ) : R :=
  ν {name x, o, zero} - ν {name x, o, infinity}

namespace GateSystem

theorem lineDifference_eq (hν : IsMatroidValuation (S.matroid hS) ν)
    {o d : GatePoint Λ A M} (ho : ¬ IsLinePoint o) (hd : ¬ IsLinePoint d) (x : Λ) :
    lineDifference ν o x = lineDifference ν d x := by
  have hn {a b : GatePoint Λ A M} (ha : ¬ IsLinePoint a) (hb : IsLinePoint b) : a ≠ b :=
    fun h => ha (h.symm ▸ hb)
  unfold lineDifference
  rw [triple_swap₁₃ (name x) o zero, triple_swap₁₂ zero o, triple_swap₁₃ (name x) o infinity,
    triple_swap₁₂ infinity o, triple_swap₁₃ (name x) d zero, triple_swap₁₂ zero d,
    triple_swap₁₃ (name x) d infinity, triple_swap₁₂ infinity d]
  refine exterior_exchange_eq hν (hn ho trivial) (hn ho trivial) (hn ho trivial)
    (hn hd trivial) (hn hd trivial) (hn hd trivial) (by simp) (by simp) (by simp)
    ?_ ?_ ?_ ?_ ?_ <;> simp only [Finset.coe_insert, Finset.coe_singleton]
  · exact isBase_of_not_isLinePoint hS ho trivial trivial (by simp)
  · exact isBase_of_not_isLinePoint hS ho trivial trivial (by simp)
  · exact isBase_of_not_isLinePoint hS hd trivial trivial (by simp)
  · exact isBase_of_not_isLinePoint hS hd trivial trivial (by simp)
  · exact not_isBase_of_mem hS ho (ℓ := commonLine) (.inl rfl) trivial trivial trivial

theorem lineDifference_multiplication (hν : IsMatroidValuation (S.matroid hS) ν)
    (g : M) (i j : Fin 5) (t : Fin 6) (x : Λ)
    (hi : i = 1 ∨ i = 2) (hj : j = 3 ∨ j = 4)
    (hi' : i ∈ multiplicationIndices t) (hj' : j ∈ multiplicationIndices t)
    (ht : 0 ∉ multiplicationIndices t)
    (he : name x = multiplicationEnd (A := A) (M := M) S.one (S.factor₁ g) (S.factor₂ g)
      (S.product g) t) :
    lineDifference ν (.multiplication g 0) x =
      (ν {multiplication g j, multiplication g 0, zero} - ν {multiplication g j, zero, infinity}) -
      (ν {multiplication g i, multiplication g 0, infinity} -
        ν {multiplication g i, zero, infinity}) := by
  let m : Fin 5 → GatePoint Λ A M := multiplication g
  have hm (r : Fin 5) : ¬ IsLinePoint (m r) := fun h => h
  have hl (s : Fin 6) : S.multiplicationLines g s ∈ S.lines := .inr (.inr ⟨g, s, rfl⟩)
  have ho : m 0 ∉ S.multiplicationLines g t := by
    rw [multiplicationLines, mem_multiplicationLine, ← he]
    simp [m, ht]
  have ha : m i ∈ S.multiplicationLines g t := mem_multiplicationLine.mpr (.inr ⟨i, hi', rfl⟩)
  have hb : m j ∈ S.multiplicationLines g t := mem_multiplicationLine.mpr (.inr ⟨j, hj', rfl⟩)
  have hp : name x ∈ S.multiplicationLines g t := mem_multiplicationLine.mpr (.inl he)
  have hi0 : i ≠ 0 := by omega
  have hj0 : j ≠ 0 := by omega
  have hij : i ≠ j := by omega
  have hau : m i ∈ S.multiplicationLines g 0 := by
    rcases hi with rfl | rfl <;> simp [m, multiplicationLines, mem_multiplicationLine,
      multiplicationIndices, multiplicationEnd]
  have hbv : m j ∈ S.multiplicationLines g 1 := by
    rcases hj with rfl | rfl <;> simp [m, multiplicationLines, mem_multiplicationLine,
      multiplicationIndices, multiplicationEnd]
  have hou : m 0 ∈ S.multiplicationLines g 0 :=
    mem_multiplicationLine.mpr (.inr ⟨0, by decide, rfl⟩)
  have hov : m 0 ∈ S.multiplicationLines g 1 :=
    mem_multiplicationLine.mpr (.inr ⟨0, by decide, rfl⟩)
  have hu : zero ∈ S.multiplicationLines g 0 := mem_multiplicationLine.mpr (.inl rfl)
  have hv : infinity ∈ S.multiplicationLines g 1 := mem_multiplicationLine.mpr (.inl rfl)
  have hu' : zero ∉ S.multiplicationLines g 1 := by
    simp [multiplicationLines, mem_multiplicationLine, multiplicationEnd]
  have hv' : infinity ∉ S.multiplicationLines g 0 := by
    simp [multiplicationLines, mem_multiplicationLine, multiplicationEnd]
  unfold lineDifference
  refine gate_eq (e := m 0) hν (by simp [hi0]) (by simp) (by simp) (by simp [hj0])
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp [hij]) (by simp) (by simp)
    (by simp [m, Ne.symm hi0]) (by simp [m, Ne.symm hj0]) (by simp [m])
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [Finset.coe_insert, Finset.coe_singleton]
  · exact isBase_of_not_isLinePoint hS (hm i) trivial trivial (by simp)
  · exact isBase_of_not_isLinePoint hS (hm j) trivial trivial (by simp)
  · exact not_isBase_of_mem hS (hm 0) (ℓ := commonLine) (.inl rfl) trivial trivial trivial
  · rw [Set.insert_comm, Set.pair_comm, Set.insert_comm]
    exact isBase_of_notMem hS (hm 0) (hl 0) hv' hou hau (by simp [Ne.symm hi0])
  · rw [Set.insert_comm]
    exact isBase_of_not_isLinePoint hS (hm 0) trivial trivial (by simp)
  · exact not_isBase_of_mem hS (hm 0) (hl 1) hbv hov hv
  · rw [Set.insert_comm, Set.pair_comm, Set.insert_comm]
    exact isBase_of_notMem hS (hm 0) (hl 1) hu' hov hbv (by simp [Ne.symm hj0])
  · rw [Set.insert_comm]
    exact isBase_of_not_isLinePoint hS (hm 0) trivial trivial (by simp)
  · exact not_isBase_of_mem hS (hm 0) (hl 0) hau hou hu
  · exact not_isBase_of_mem hS (hm 0) (hl t) ha hb hp
  · exact isBase_of_notMem hS (hm 0) (hl t) ho hb hp (by simp)
  · exact isBase_of_notMem hS (hm 0) (hl t) ho ha hp (by simp)
  · exact isBase_of_notMem hS (hm 0) (hl t) ho ha hb (by simp [hij])

theorem lineDifference_product (hν : IsMatroidValuation (S.matroid hS) ν)
    {o : GatePoint Λ A M} (ho : ¬ IsLinePoint o) (g : M) :
    lineDifference ν o (S.product g) - lineDifference ν o S.one =
      (lineDifference ν o (S.factor₁ g) - lineDifference ν o S.one) +
      (lineDifference ν o (S.factor₂ g) - lineDifference ν o S.one) := by
  have hm : ¬ IsLinePoint (multiplication g 0 : GatePoint Λ A M) := fun h => h
  simp only [lineDifference_eq hν ho hm]
  rw [lineDifference_multiplication hν g 2 4 5 (S.product g) (by decide) (by decide)
      (by decide) (by decide) (by decide) rfl,
    lineDifference_multiplication hν g 1 3 2 S.one (by decide) (by decide)
      (by decide) (by decide) (by decide) rfl,
    lineDifference_multiplication hν g 2 3 3 (S.factor₁ g) (by decide) (by decide)
      (by decide) (by decide) (by decide) rfl,
    lineDifference_multiplication hν g 1 4 4 (S.factor₂ g) (by decide) (by decide)
      (by decide) (by decide) (by decide) rfl]
  abel

end GateSystem

theorem lineDifference_reciprocal {n : ℕ} [DecidableEq (ReciprocalPoint n)]
    {ν : Finset (ReciprocalPoint n) → R}
    (hν : IsMatroidValuation ((reciprocalSystem n).matroid (reciprocalSystem_isAdmissible n)) ν)
    {o : ReciprocalPoint n} (ho : ¬ IsLinePoint o) (r : ReciprocalName n) :
    lineDifference ν o (.inl r) = lineDifference ν o (.inl .one) := by
  apply sub_eq_zero.mp
  exact reciprocalWeight_eq_zero (fun x => lineDifference ν o x - lineDifference ν o (.inl .one))
    (sub_self _) (GateSystem.lineDifference_product hν ho) r

end B0181
