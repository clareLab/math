module

public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.Topology.Algebra.Valued.NormedValued

public section

namespace B0200

open NumberField IsDedekindDomain HeightOneSpectrum
open scoped WithZero

variable {F : Type*} [Field F] [NumberField F] (p : HeightOneSpectrum (𝓞 F))

theorem exists_approximation {x : F} (t u : p.adicCompletionIntegers F) (g : p.adicCompletion F)
    (hz : algebraMap F (p.adicCompletion F) x * g ^ 2 = t.val ^ 2 - 4 * u.val)
    (hz0 : t.val ^ 2 - 4 * u.val ≠ 0) :
    ∃ t₀ c : F, c ≠ 0 ∧ p.valuation F t₀ ≤ 1 ∧ p.valuation F ((t₀ ^ 2 - x * c ^ 2) / 4) ≤ 1 ∧
      p.valuation F (x * c ^ 2) = Valued.v (t.val ^ 2 - 4 * u.val) := by
  set i := algebraMap F (p.adicCompletion F)
  set v : Valuation (p.adicCompletion F) ℤᵐ⁰ := Valued.v
  set z := t.val ^ 2 - 4 * u.val with hzdef
  have he (y : F) : v (i y) = p.valuation F y := valuedAdicCompletion_eq_valuation' p y
  have : CharZero (p.adicCompletion F) := charZero_of_injective_algebraMap i.injective
  have h4 : (4 : p.adicCompletion F) ≠ 0 := by norm_num
  have h4' : 0 < ‖(4 : p.adicCompletion F)‖ := norm_pos_iff.mpr h4
  let U₁ := {w : p.adicCompletion F |
    ‖w - t.val‖ < 1 ∧ ‖w ^ 2 - t.val ^ 2‖ < ‖(4 : p.adicCompletion F)‖}
  have hU₁ : IsOpen U₁ := by
    have c1 : Continuous fun w : p.adicCompletion F => ‖w - t.val‖ := by fun_prop
    have c2 : Continuous fun w : p.adicCompletion F => ‖w ^ 2 - t.val ^ 2‖ := by fun_prop
    exact (isOpen_lt c1 continuous_const).inter (isOpen_lt c2 continuous_const)
  have htU : t.val ∈ U₁ := ⟨by simp, by simp⟩
  obtain ⟨t₀, ht₀⟩ := (p.denseRange_algebraMap F).exists_mem_open hU₁ ⟨_, htU⟩
  let U₂ := {w : p.adicCompletion F |
    ‖i x * w ^ 2 - z‖ < ‖(4 : p.adicCompletion F)‖ ∧ ‖i x * w ^ 2 - z‖ < ‖z‖}
  have hU₂ : IsOpen U₂ := by
    have c3 : Continuous fun w : p.adicCompletion F => ‖i x * w ^ 2 - z‖ := by fun_prop
    exact (isOpen_lt c3 continuous_const).inter (isOpen_lt c3 continuous_const)
  have hgU : g ∈ U₂ := by
    refine ⟨?_, ?_⟩
    · rw [hz, sub_self, norm_zero]
      exact h4'
    · rw [hz, sub_self, norm_zero]
      exact norm_pos_iff.mpr hz0
  obtain ⟨c, hc⟩ := (p.denseRange_algebraMap F).exists_mem_open hU₂ ⟨_, hgU⟩
  have a1 : v (i t₀ - t.val) < 1 := Valued.toNormedField.norm_lt_one_iff.mp ht₀.1
  have a2 : v (i t₀ ^ 2 - t.val ^ 2) < v 4 := Valued.toNormedField.norm_lt_iff.mp ht₀.2
  have a3 : v (i x * i c ^ 2 - z) < v 4 := Valued.toNormedField.norm_lt_iff.mp hc.1
  have a4 : v (i x * i c ^ 2 - z) < v z := Valued.toNormedField.norm_lt_iff.mp hc.2
  have hxc : v (i x * i c ^ 2) = v z := Valuation.map_eq_of_sub_lt v a4
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_pow two_ne_zero, mul_zero, map_zero, eq_comm, map_eq_zero] at hxc
    exact hz0 hxc
  refine ⟨t₀, c, hc0, ?_, ?_, ?_⟩
  · rw [← he]
    have ht : i t₀ = (i t₀ - t.val) + t.val := by ring
    rw [ht]
    exact v.map_add_le a1.le t.property
  · rw [← he, map_div₀, map_sub, map_mul, map_pow, map_pow, map_ofNat]
    have key : (i t₀ ^ 2 - i x * i c ^ 2) / 4 =
        ((i t₀ ^ 2 - t.val ^ 2) - (i x * i c ^ 2 - z)) / 4 + u.val := by
      rw [hzdef]
      field_simp
      ring
    rw [key]
    refine v.map_add_le ?_ u.property
    rw [map_div₀, div_le_one₀ ((Valuation.pos_iff _).mpr h4)]
    exact v.map_sub_le a2.le a3.le
  · rw [← he, map_mul, map_pow]
    exact hxc

end B0200
