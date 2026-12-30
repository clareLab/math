module

public import B0193.Statements.Main
import Mathlib.NumberTheory.Padics.RingHoms

public section

namespace B0193

theorem cokernel_representatives : Statements.CokernelRepresentatives := by
  intro p a hp M Y _ _ f q hq
  let π := QuotientAddGroup.mk' f.range
  have hs : Function.Surjective π := QuotientAddGroup.mk'_surjective _
  choose s h using hs
  let e : (Fin a → ZMod p) ≃ Fin (p ^ a) := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card])
  let c : (Fin a → ZMod p) → Fin a → PadicInt p := fun w i => ZMod.cast (w i)
  refine ⟨fun i => s (q (c (e.symm i))), fun y => ?_⟩
  obtain ⟨v, hv⟩ := hq (π y)
  let w : Fin a → ZMod p := fun i => PadicInt.toZMod (v i)
  have he (i : Fin a) : ∃ t : PadicInt p, v i - c w i = p * t := by
    have hm := PadicInt.toZMod_spec (v i)
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hm
    exact hm
  choose t ht using he
  have ht' : v - c w = p • t := by
    ext i
    rw [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul, ht]
  have hk : y - s (q (c w)) - p • s (q t) ∈ f.range := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change π _ = 0
    rw [map_sub, map_sub, h, map_nsmul, h, ← hv, ← map_sub, ht', map_nsmul, sub_self]
  obtain ⟨x, hx⟩ := hk
  refine ⟨e w, x, s (q t), ?_⟩
  simp only [e.symm_apply_apply, hx]
  abel

end B0193
