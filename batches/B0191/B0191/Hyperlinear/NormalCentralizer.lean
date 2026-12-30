module

public import B0191.Hyperlinear.CommutantNormalization

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

open Statements

theorem normalCentralizer : NormalCentralizer := by
  intro G _ H _ hT hK hH hG
  by_contra hn
  obtain ⟨t, z, a, ht, hz, ha, he⟩ := exists_noncommuting_conjugate hH hn
  let y := t * z * t⁻¹
  have hb : a * y * (y * a)⁻¹ ≠ 1 := fun h => he (mul_inv_eq_one.mp h)
  obtain ⟨U, hu, hb'⟩ := exists_matrix_gap hT hG hb
  obtain ⟨M⟩ := exists_maximizingFamily U hK
  have hx : U.toMonoidHom z ∈ U.commutant H := by
    apply U.mem_commutant.mpr
    intro b h
    exact (show Commute b z from Subgroup.mem_centralizer_iff.mp hz b h).map U.toMonoidHom
  have h := M.conj_mem_commutant hH hu ht hx
  apply hb'
  rw [map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul]
  simp only [y, map_mul, map_inv]
  exact ((U.mem_commutant.mp h) a ha).eq

end

end B0191
