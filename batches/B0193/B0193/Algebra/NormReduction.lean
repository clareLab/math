module

public import B0193.Statements.Main
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.MvPowerSeries.Ideal
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

public section

namespace B0193

theorem norm_sum_char (p n : ℕ) [hp : Fact p.Prime] {S : Type} [CommRing S]
    [IsDomain S] [CharP S p] (x : S) (hx : x ≠ 0) :
    (∑ j ∈ Finset.range p, (1 + x) ^ (p ^ n * j)) = x ^ ((p - 1) * p ^ n) := by
  simp only [pow_mul, add_pow_char_pow (1 : S) x p n, one_pow]
  apply mul_right_cancel₀ (pow_ne_zero (p ^ n) hx)
  have he := geom_sum_mul (1 + x ^ p ^ n) p
  rw [add_sub_cancel_left, add_pow_char, one_pow, add_sub_cancel_left] at he
  rw [he, ← pow_mul, ← pow_mul, ← pow_add]
  rw [Nat.sub_one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hp.out.pos), mul_comm]

open MvPowerSeries in
theorem norm_sub_power_mem (p n : ℕ) [Fact p.Prime] :
    normElement p n - (X 0 : Series p 1) ^ ((p - 1) * p ^ n) ∈
      Ideal.span {(p : Series p 1)} := by
  let S := MvPowerSeries (Fin 1) (ZMod p)
  have : IsDomain S := NoZeroDivisors.to_isDomain _
  have : CharP S p :=
    charP_of_injective_ringHom (f := (C : ZMod p →+* S)) C_injective p
  have hx : (X 0 : S) ≠ 0 := by
    intro he
    have := congrArg (coeff (Finsupp.single (0 : Fin 1) 1)) he
    simp at this
  let f := (PadicInt.toZMod : PadicInt p →+* ZMod p)
  have hker : RingHom.ker (map (σ := Fin 1) f) = Ideal.span {(p : Series p 1)} := by
    rw [ker_map_of_fg f (IsNoetherian.noetherian _)]
    unfold f
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.map_span,
      Set.image_singleton, map_natCast]
  rw [← hker, RingHom.mem_ker, map_sub, sub_eq_zero]
  simp only [normElement, map_sum, map_pow, map_add, map_one, map_X]
  exact norm_sum_char p n _ hx

end B0193
