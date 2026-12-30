module

public import B0193.Statements.Main
import Mathlib.GroupTheory.OrderOfElement

public section

namespace B0193

theorem finite_padic_image : Statements.FinitePadicImage := by
  intro p hp M N _ _ _ _ f sf
  have hn : (Nat.card N : PadicInt p) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := N)).ne'
  let u := PadicInt.unitCoeff hn
  let k := (Nat.card N : PadicInt p).valuation
  have he (x : M) : p ^ k • x = Nat.card N • ((↑u⁻¹ : PadicInt p) • x) := by
    rw [← Nat.cast_smul_eq_nsmul (PadicInt p), Nat.cast_pow,
      ← Nat.cast_smul_eq_nsmul (PadicInt p) (Nat.card N), ← mul_smul]
    have hu : (Nat.card N : PadicInt p) * ↑u⁻¹ = (p : PadicInt p) ^ k := by
      calc
        _ = (↑u * (p : PadicInt p) ^ k) * ↑u⁻¹ :=
          congrArg (· * (↑u⁻¹ : PadicInt p)) (PadicInt.unitCoeff_spec hn)
        _ = _ := by rw [mul_comm (↑u : PadicInt p), mul_assoc, Units.mul_inv, mul_one]
    rw [hu]
  have hg : IsPGroup p (Multiplicative N) := by
    intro y
    obtain ⟨x, hx⟩ := sf y.toAdd
    refine ⟨k, Multiplicative.toAdd.injective ?_⟩
    rw [toAdd_pow, ← hx, ← map_nsmul, he, map_nsmul, card_nsmul_eq_zero']
    rfl
  obtain ⟨l, hl⟩ := IsPGroup.iff_card.mp hg
  exact ⟨l, hl⟩

end B0193
