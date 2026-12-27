module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

noncomputable section

namespace Selberg.Artin

lemma prim_witness {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hdvd : ℓ ∣ q) :
    ∃ y : ℤ, ((q / ℓ : ℕ) : ℤ) ∣ y - 1 ∧ IsCoprime y q ∧ χ (y : ZMod q) ≠ 1 := by
  have hd : q / ℓ ∣ q := Nat.div_dvd_of_dvd hdvd
  have hnot : ¬ χ.FactorsThrough (q / ℓ) := by
    intro h
    have h1 : χ.conductor ≤ q / ℓ := Nat.sInf_le h
    rw [hχ] at h1
    have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
    have : q / ℓ < q := Nat.div_lt_self hq hℓ.one_lt
    omega
  rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hd, IsConcreteLE.not_le_iff_exists] at hnot
  obtain ⟨u, hu, hu'⟩ := hnot
  rw [MonoidHom.mem_ker] at hu hu'
  refine ⟨((u : ZMod q).val : ℤ), ?_, ?_, ?_⟩
  · have h1 := congrArg Units.val hu
    rw [ZMod.unitsMap_val, Units.val_one] at h1
    have h2 : (((u : ZMod q).val : ℤ) : ZMod (q / ℓ)) = ((1 : ℤ) : ZMod (q / ℓ)) := by
      rw [Int.cast_natCast, ZMod.natCast_val, h1, Int.cast_one]
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h2.symm
  · have := (ZMod.isUnit_iff_coprime ((u : ZMod q).val) q).mp (by rw [ZMod.natCast_zmod_val]; exact u.isUnit)
    exact Nat.isCoprime_iff_coprime.mpr this
  · rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    intro h
    apply hu'
    ext
    rw [MulChar.coe_toUnitHom, h, Units.val_one]

end Selberg.Artin
