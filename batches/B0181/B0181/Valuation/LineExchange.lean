module

public import B0181.Valuation.GateWeights

@[expose] public section

open B0178

namespace B0181.GateSystem

open GatePoint

variable {Λ A M R : Type} [Finite Λ] [Finite A] [Finite M] [DecidableEq (GatePoint Λ A M)]
  [AddCommGroup R] [LinearOrder R] {S : GateSystem Λ A M} {hS : S.IsAdmissible}
  {ν : Finset (GatePoint Λ A M) → R}

theorem line_exchange (hν : IsMatroidValuation (S.matroid hS) ν)
    {o : GatePoint Λ A M} (ho : ¬ IsLinePoint o)
    {ℓ : Set (GatePoint Λ A M)} (hl : ℓ ∈ S.lines)
    {x y z a b : GatePoint Λ A M} (hx : x ∈ ℓ) (hy : y ∈ ℓ) (hz : z ∈ ℓ)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (ha : a ∉ ℓ) (hb : b ∉ ℓ) :
    ν {x, z, a} - ν {y, z, a} = ν {x, z, b} - ν {y, z, b} := by
  have hn {p q : GatePoint Λ A M} (hp : p ∉ ℓ) (hq : q ∈ ℓ) : p ≠ q :=
    fun h => hp (h.symm ▸ hq)
  rw [triple_swap₁₃ x z a, triple_swap₂₃ a z x, triple_swap₁₃ y z a, triple_swap₂₃ a z y,
    triple_swap₁₃ x z b, triple_swap₂₃ b z x, triple_swap₁₃ y z b, triple_swap₂₃ b z y]
  refine exterior_exchange_eq hν (hn ha hx) (hn ha hy) (hn ha hz) (hn hb hx) (hn hb hy)
    (hn hb hz) hxz hyz hxy ?_ ?_ ?_ ?_ ?_ <;> simp only [Finset.coe_insert, Finset.coe_singleton]
  · exact isBase_of_notMem hS ho hl ha hx hz hxz
  · exact isBase_of_notMem hS ho hl ha hy hz hyz
  · exact isBase_of_notMem hS ho hl hb hx hz hxz
  · exact isBase_of_notMem hS ho hl hb hy hz hyz
  · exact not_isBase_of_mem hS ho hl hx hy hz

theorem nameCost_eq (hν : IsMatroidValuation (S.matroid hS) ν)
    {o d : GatePoint Λ A M} (ho : ¬ IsLinePoint o) (hd : ¬ IsLinePoint d) (r : Λ) :
    ν {name r, o, infinity} - ν {o, zero, infinity} =
      ν {name r, d, infinity} - ν {d, zero, infinity} := by
  have he := line_exchange hν ho (ℓ := commonLine) (.inl rfl)
    (x := name r) (y := zero) (z := infinity) trivial trivial trivial
    (by simp) (by simp) (by simp) (a := o) (b := d) ho hd
  rwa [triple_swap₂₃ (name r) infinity o, triple_swap₂₃ (name r) infinity d,
    triple_swap₁₃ zero infinity o, triple_swap₂₃ o infinity zero,
    triple_swap₁₃ zero infinity d, triple_swap₂₃ d infinity zero] at he

theorem additionCosts (hν : IsMatroidValuation (S.matroid hS) ν) (g : A)
    (m : Fin 4 → GatePoint Λ A M) (hm : m = addition g) :
    ν {m 1, m 0, zero} - ν {m 1, m 0, infinity} = lineDifference ν (m 0) (S.summand₁ g) ∧
    ν {m 2, m 0, zero} - ν {m 2, m 0, infinity} = lineDifference ν (m 0) (S.sum g) ∧
    ν {m 1, m 0, infinity} - ν {m 2, m 0, infinity} =
      ν {m 1, zero, infinity} - ν {m 2, zero, infinity} ∧
    ν {m 1, m 0, zero} - ν {m 3, m 0, zero} =
      ν {m 1, zero, infinity} - ν {m 3, zero, infinity} := by
  have hl (k : Fin 6) : S.additionLines g k ∈ S.lines := .inr (.inl ⟨g, k, rfl⟩)
  have ho : ¬ IsLinePoint (m 0) := by rw [hm]; exact fun h => h
  have swap {a b c d : R} (h : a - c = b - d) : a - b = c - d := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm c]
    exact sub_eq_sub_iff_add_eq_add.mp h
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold lineDifference
    apply swap
    apply line_exchange hν ho (hl 0) <;>
      simp [hm, additionLines, mem_additionLine, additionEnd, additionIndices]
  · unfold lineDifference
    apply swap
    apply line_exchange hν ho (hl 1) <;>
      simp [hm, additionLines, mem_additionLine, additionEnd, additionIndices]
  · rw [triple_swap₂₃ (m 1) (m 0), triple_swap₂₃ (m 2) (m 0),
      triple_swap₂₃ (m 1) zero, triple_swap₂₃ (m 2) zero]
    apply line_exchange hν ho (hl 2) <;>
      simp [hm, additionLines, mem_additionLine, additionEnd, additionIndices]
  · rw [triple_swap₂₃ (m 1) (m 0), triple_swap₂₃ (m 3) (m 0)]
    apply line_exchange hν ho (hl 4) <;>
      simp [hm, additionLines, mem_additionLine, additionEnd, additionIndices]

end B0181.GateSystem
