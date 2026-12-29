module

public import B0181.Flock.LineProjection
public import B0178.Flock.ValuatedMatroid
public import B0181.Representation.AdditionCoordinates
public import B0181.Valuation.AdditionBases

@[expose] public section

open B0178

namespace B0181.GateSystem

open GatePoint

variable {Λ A M K : Type} [Finite Λ] [Finite A] [Finite M] [Field K]
  [Fintype (GatePoint Λ A M)] [DecidableEq (GatePoint Λ A M)]
  {S : GateSystem Λ A M} {hS : S.IsAdmissible}
  {V : (GatePoint Λ A M → ℤ) → Submodule K (GatePoint Λ A M → K)} {r : ℕ}

local notation "P" => GatePoint Λ A M

theorem exists_additionFrame (hV : IsFlock K r V)
    (hM : ∀ B : Set P, (S.matroid hS).IsBase B ↔
      ∃ a, Function.Bijective (restrictTo (V a) B))
    {d : P} (hd : ¬ IsLinePoint d) (e : ℤ)
    (g : A) (hx : lineDifference (flockValuation V r) d (S.summand₁ g) = e)
    (hy : lineDifference (flockValuation V r) d (S.summand₂ g) = e)
    (hz : lineDifference (flockValuation V r) d (S.sum g) = e) :
    ∃ (a : P → ℤ) (f : P → Fin 3 → K),
      Function.Bijective (restrictTo (V a) {addition g 0, zero, infinity}) ∧
      a zero = e ∧ a infinity = 0 ∧
      (∀ s : Λ, lineDifference (flockValuation V r) d s = e →
        a (name s) = flockValuation V r {name s, d, infinity} -
          flockValuation V r {d, zero, infinity} + e ∧
        f (name s) 1 ≠ 0 ∧ f (name s) 2 ≠ 0 ∧
        ∀ w ∈ V a, w (name s) = w zero * f (name s) 1 + w infinity * f (name s) 2) ∧
      f (name (S.sum g)) 2 / f (name (S.sum g)) 1 =
        f (name (S.summand₁ g)) 2 / f (name (S.summand₁ g)) 1 +
          f (name (S.summand₂ g)) 2 / f (name (S.summand₂ g)) 1 := by
  let m : Fin 4 → P := addition g
  let ν := flockValuation V r
  let N := S.matroid hS
  have hν := isMatroidValuation_flockValuation hV hM
  obtain ⟨a, ha, hu, hv, hl, hm, h₁⟩ :=
    exists_addition_initial hν hd e g hx hz m rfl
  have hb := (bijective_iff_mem_initialBases hV hM a _).mpr ha
  rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton] at hb
  obtain ⟨f, hf, ho, hU, hV'⟩ :=
    exists_rowSpace_of_frame _ (by simp [m]) (by simp [m]) (by simp) hb
  have det {i j k : P} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      {i, j, k} ∈ initialBases N ν a ↔ detThree (f i) (f j) (f k) ≠ 0 := by
    unfold N ν
    rw [← bijective_iff_mem_initialBases hV hM, ← hf, Finset.coe_insert, Finset.coe_insert,
      Finset.coe_singleton]
    exact bijective_restrictTo_triple_iff f hij hik hjk
  have dep {i j k : P} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
      {ℓ : Set P} (hℓ : ℓ ∈ S.lines) (hi : i ∈ ℓ) (hj : j ∈ ℓ) (hk : k ∈ ℓ) :
      detThree (f i) (f j) (f k) = 0 := by
    by_contra hn
    have H := ((det hij hik hjk).mpr hn).1
    rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton] at H
    exact not_isBase_of_mem hS hd hℓ hi hj hk H
  have hzero (s : Λ) : f (name s) 0 = 0 := by
    have H := dep (i := name s) (j := zero) (k := infinity) (by simp) (by simp)
      (by simp) (ℓ := commonLine) (.inl rfl) trivial trivial trivial
    simpa [detThree_eq, hU, hV'] using H
  have hleft (s : Λ) (hs : lineDifference ν d s = e) : f (name s) 1 ≠ 0 := by
    have H := (det (i := name s) (j := m 0) (k := infinity) (by simp [m]) (by simp)
      (by simp [m])).mp (hl s hs).1
    simpa [detThree_eq, ho, hV'] using H
  refine ⟨a, f, hb, hu, hv, fun s hs => ⟨(hl s hs).2.2, hleft s hs, ?_, ?_⟩, ?_⟩
  · have H := (det (i := name s) (j := m 0) (k := zero) (by simp [m]) (by simp)
      (by simp [m])).mp (hl s hs).2.1
    simpa [detThree_eq, ho, hU] using H
  · intro w hw
    rw [← hf] at hw
    exact rowSpace_line_apply hU hV' (hzero s) hw
  · have h₀ (i : Fin 4) : f (m i) 0 ≠ 0 := by
      have H := (det (i := m i) (j := zero) (k := infinity) (by simp [m]) (by simp [m])
        (by simp)).mp (hm i)
      simpa [detThree_eq, hU, hV'] using H
    have hr : f (m 1) 1 ≠ 0 := by
      have H := (det (i := m 1) (j := m 0) (k := infinity) (by simp [m]) (by simp [m])
        (by simp [m])).mp h₁
      simpa [detThree_eq, ho, hV'] using H
    have line (t : Fin 6) : S.additionLines g t ∈ S.lines := .inr (.inl ⟨g, t, rfl⟩)
    refine slope_addition (f (m 1)) (f (m 2)) (f (m 3)) _ _ _ (h₀ 1) (h₀ 2) (h₀ 3)
      hr (hleft _ hx) (hleft _ hy) (hleft _ hz) (hzero _) ?_ ?_ ?_ ?_ ?_ ?_
    · rw [← ho]
      apply dep (by simp [m]) (by simp [m]) (by simp [m]) (line 0) <;>
        simp [m, additionLines, mem_additionLine, additionEnd, additionIndices]
    · rw [← ho]
      apply dep (by simp [m]) (by simp [m]) (by simp [m]) (line 1) <;>
        simp [m, additionLines, mem_additionLine, additionEnd, additionIndices]
    · rw [← hV']
      apply dep (by simp [m]) (by simp [m]) (by simp [m]) (line 2) <;>
        simp [m, additionLines, mem_additionLine, additionEnd, additionIndices]
    · rw [← ho, ← hV']
      apply dep (by simp [m]) (by simp [m]) (by simp [m]) (line 3) <;>
        simp [m, additionLines, mem_additionLine, additionEnd, additionIndices]
    · rw [← hU]
      apply dep (by simp [m]) (by simp [m]) (by simp [m]) (line 4) <;>
        simp [m, additionLines, mem_additionLine, additionEnd, additionIndices]
    · apply dep (by simp [m]) (by simp [m]) (by simp [m]) (line 5) <;>
        simp [m, additionLines, mem_additionLine, additionEnd, additionIndices]

end B0181.GateSystem
