module

public import B0193.Arithmetic.AxisFixedField
public import B0193.Arithmetic.DecompositionPrimes

public section

open NumberField
open scoped Pointwise

namespace B0193

theorem axis_primes : Statements.AxisPrimes := by
  intro p hp K Ω _ _ _ _ _ D _ _ _ _ q cq sq n P _ J hj L E v
  let G := Ω ≃ₐ[K] Ω
  let C := Multiplicative (PadicInt p)
  let : T2Space C := inferInstanceAs (T2Space (PadicInt p))
  let H := axisSubgroup q n
  have ho : IsOpen (H : Set G) := (axis_open p D n).preimage cq
  have hk : q.ker ≤ H := by
    intro x hx
    exact ⟨1, (map_one _).trans (MonoidHom.mem_ker.mp hx).symm⟩
  have hJ : H ≤ J.comap q := fun _ hx => hj hx
  have hf : J.FiniteIndex := by
    have hu : Finite (G ⧸ J.comap q) :=
      (J.comap q).quotient_finite_of_isOpen (Subgroup.isOpen_mono hJ ho)
    rw [Subgroup.finiteIndex_iff, ← J.index_comap_of_surjective sq]
    exact Subgroup.index_ne_zero_of_finite
  have hc : IsClosed (q.ker : Set G) := isClosed_eq cq continuous_const
  have hm : H.map q ≤ J := Subgroup.map_le_iff_le_comap.mpr hJ
  obtain ⟨e, he⟩ := decomposition_primes K Ω _ q sq q.ker hc le_rfl P
    (le_trans (Subgroup.map_mono hk) hm)
  obtain ⟨f, hf'⟩ := decomposition_primes K Ω _ q sq H (H.isClosed_of_isOpen ho) hk P hm
  refine ⟨hf, Nat.card_congr e.symm, Nat.card_congr f.symm, e.symm.trans f, ?_⟩
  intro w
  obtain ⟨z, rfl⟩ := e.surjective w
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective z
  obtain ⟨g, rfl⟩ := sq y
  refine ⟨g, he g, ?_⟩
  rw [Equiv.trans_apply, e.symm_apply_apply]
  exact hf' g

end B0193
