module

public import B0193.Algebra.AbelianProPQuotient
public import B0193.Algebra.UniformDifference
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

public section

namespace B0193

theorem abelian_exponent : Statements.AbelianExponent := by
  intro p d hp G _ _ _ _ π cπ sπ S V ho hc hk
  let M := Fin d → PadicInt p
  let D := Multiplicative M
  let : T2Space D := inferInstanceAs (T2Space M)
  have hh : IsClosed (π.ker : Set G) := (isClosed_singleton (x := (1 : D))).preimage cπ
  let : CompactSpace π.ker := isCompact_iff_compactSpace.mp hh.isCompact
  obtain ⟨k, hk'⟩ := (abelian_pro_p_quotient p π.ker S).2.2.2.2 _
    (ho.preimage (continuous_subtype_val (p := fun g => g ∈ π.ker))) hk
  have hu : IsOpen (V.map π : Set D) := by
    rw [← (cπ.isClosedMap.isQuotientMap cπ sπ).isCoinducing.isOpen_preimage]
    exact Subgroup.isOpen_mono (Subgroup.le_comap_map π V) ho
  obtain ⟨l, hl⟩ := uniform_padic_exponent (p := p) (M := M) (V.map π).toAddSubgroup hu
  let : V.Normal := Subgroup.Normal.of_commutator_le G hc
  let f := QuotientGroup.mk' V
  refine ⟨l + k, fun x => ?_⟩
  have hx : π (x ^ p ^ l) ∈ V.map π := by
    rw [map_pow]
    exact hl (π x).toAdd
  obtain ⟨y, hy, he⟩ := hx
  let z : π.ker := ⟨x ^ p ^ l * y⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, he, mul_inv_cancel]⟩
  have hf : f (z.val ^ p ^ k) = 1 := (QuotientGroup.eq_one_iff _).mpr (hk' z)
  have hy' : f y = 1 := (QuotientGroup.eq_one_iff _).mpr hy
  rw [map_pow, show z.val = x ^ p ^ l * y⁻¹ from rfl, map_mul, map_inv, hy',
    inv_one, mul_one, ← map_pow, ← pow_mul, ← pow_add] at hf
  exact (QuotientGroup.eq_one_iff _).mp hf

end B0193
