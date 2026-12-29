module

public import B0181.Valuation.LineExchange
public import B0181.Valuation.ExchangeCosts

@[expose] public section

open B0178

namespace B0181.GateSystem

open GatePoint

variable {Λ A M : Type} [Finite Λ] [Finite A] [Finite M] [Fintype (GatePoint Λ A M)]
  [DecidableEq (GatePoint Λ A M)] {S : GateSystem Λ A M} {hS : S.IsAdmissible}
  {ν : Finset (GatePoint Λ A M) → ℤ}

theorem exists_addition_initial (hν : IsMatroidValuation (S.matroid hS) ν)
    {d : GatePoint Λ A M} (hd : ¬ IsLinePoint d) (e : ℤ)
    (g : A) (hx : lineDifference ν d (S.summand₁ g) = e)
    (hz : lineDifference ν d (S.sum g) = e)
    (m : Fin 4 → GatePoint Λ A M) (hm : m = addition g) :
    ∃ a : GatePoint Λ A M → ℤ,
      {m 0, zero, infinity} ∈ initialBases (S.matroid hS) ν a ∧ a zero = e ∧ a infinity = 0 ∧
      (∀ r : Λ, lineDifference ν d r = e →
        {name r, m 0, infinity} ∈ initialBases (S.matroid hS) ν a ∧
        {name r, m 0, zero} ∈ initialBases (S.matroid hS) ν a ∧
        a (name r) = ν {name r, d, infinity} - ν {d, zero, infinity} + e) ∧
      (∀ i : Fin 4, {m i, zero, infinity} ∈ initialBases (S.matroid hS) ν a) ∧
      {m 1, m 0, infinity} ∈ initialBases (S.matroid hS) ν a := by
  have hn (i : Fin 4) : ¬ IsLinePoint (m i) := by rw [hm]; exact fun h => h
  have hb (i : Fin 4) :
      (S.matroid hS).IsBase ↑({m i, zero, infinity} : Finset (GatePoint Λ A M)) := by
    simp only [Finset.coe_insert, Finset.coe_singleton]
    exact isBase_of_not_isLinePoint hS (hn i) trivial trivial (by simp)
  let t := ν {m 1, m 0, infinity} + e - ν {m 1, zero, infinity}
  obtain ⟨a, ha, hu, hv, h⟩ := exists_initialBases_triple hν (by simp [hm]) (by simp [hm])
    (by simp) (hb 0) t e
  refine ⟨a, ha, hu, hv, ?_, ?_⟩
  · intro r hr
    have hc := (lineDifference_eq hν (hn 0) hd r).trans hr
    unfold lineDifference at hc
    have H := h (name r) (by simp [hm]) (by simp) (by simp)
      (ν {name r, m 0, infinity} + e) (fun h' => ?_) (fun _ => rfl) (fun _ => by omega)
    · have h₁ := H.2.1 (by
        simp only [Finset.coe_insert, Finset.coe_singleton]
        rw [Set.insert_comm]
        exact isBase_of_not_isLinePoint hS (hn 0) trivial trivial (by simp))
      have h₂ := H.2.2 (by
        simp only [Finset.coe_insert, Finset.coe_singleton]
        rw [Set.insert_comm]
        exact isBase_of_not_isLinePoint hS (hn 0) trivial trivial (by simp))
      refine ⟨h₁.1, h₂, ?_⟩
      rw [h₁.2, ← nameCost_eq hν (hn 0) hd r]
      omega
    · simp only [Finset.coe_insert, Finset.coe_singleton] at h'
      apply False.elim
      apply (not_isBase_of_mem hS hd (a := name r) (b := zero) (c := infinity)
        (ℓ := commonLine) (.inl rfl) trivial trivial trivial)
      exact h'
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := additionCosts hν g m hm
    rw [lineDifference_eq hν (hn 0) hd, hx] at h₁
    rw [lineDifference_eq hν (hn 0) hd, hz] at h₂
    have hl (k : Fin 6) : S.additionLines g k ∈ S.lines := .inr (.inl ⟨g, k, rfl⟩)
    have h₅ : ¬ (S.matroid hS).IsBase ↑({m 3, m 0, infinity} : Finset (GatePoint Λ A M)) := by
      simp only [Finset.coe_insert, Finset.coe_singleton]
      apply not_isBase_of_mem hS hd (hl 3) <;>
        simp [hm, additionLines, mem_additionLine, additionEnd, additionIndices]
    have h₆ : (S.matroid hS).IsBase ↑({m 1, m 0, infinity} : Finset (GatePoint Λ A M)) := by
      simp only [Finset.coe_insert, Finset.coe_singleton]
      rw [Set.insert_comm, Set.pair_comm, Set.insert_comm]
      apply isBase_of_notMem hS hd (hl 0) <;>
        simp [hm, additionLines, mem_additionLine, additionEnd, additionIndices]
    have H (i : Fin 4) (hi : i ≠ 0) := h (m i) (by simp [hm, hi]) (by simp [hm])
      (by simp [hm]) (ν {m i, zero, infinity} + t) (fun _ => rfl)
      (by
        intro he
        unfold t
        have hi' : i = 1 ∨ i = 2 ∨ i = 3 := by omega
        rcases hi' with rfl | rfl | rfl
        · omega
        · omega
        · exact (h₅ he).elim)
      (by
        intro _
        unfold t
        have hi' : i = 1 ∨ i = 2 ∨ i = 3 := by omega
        rcases hi' with rfl | rfl | rfl <;> omega)
    refine ⟨fun i => ?_, ((H 1 (by decide)).2.1 h₆).1⟩
    by_cases hi : i = 0
    · exact hi.symm ▸ ha
    exact (H i hi).1 (hb i)

end B0181.GateSystem
