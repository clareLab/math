module

public import PrimeNumberTheoremAnd.IEANTN.Mertens

@[expose] public section

noncomputable section

open Filter Finset

namespace Selberg.ShortPrimes

theorem mertens_second :
    ∃ B₁ : ℝ, Tendsto (fun x : ℝ =>
      ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / p - Real.log (Real.log x)) atTop
        (nhds B₁) := by
  refine ⟨Mertens.M, ?_⟩
  have h := Mertens.E₂p.bound'.tendsto_div_nhds_zero
  simp only [div_one] at h
  have h2 := h.const_add Mertens.M
  rw [add_zero] at h2
  refine h2.congr fun x => ?_
  have e : Ioc 0 ⌊x⌋₊ = Icc 1 ⌊x⌋₊ := by
    ext n
    simp only [mem_Ioc, mem_Icc]
    omega
  rw [Mertens.E₂p, e]
  ring

end Selberg.ShortPrimes
