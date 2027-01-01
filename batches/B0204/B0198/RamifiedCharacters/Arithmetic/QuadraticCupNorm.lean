module

public import B0198.RamifiedCharacters.Arithmetic.KernelNormalization
public import B0198.RamifiedCharacters.Arithmetic.CyclicKummerComparison
import Mathlib.Topology.LocallyConstant.Basic

public section

namespace B0198.RamifiedCharacters

theorem quadratic_cup_norm : Statements.QuadraticCupNorm := by
  rintro K L _ _ _ _ _ H u v cu _ hu _ ⟨s, hs⟩ z hz
  have prim : IsPrimitiveRoot (-1 : Lˣ).val 2 := IsPrimitiveRoot.neg_one 0 (by decide)
  have fix (g : H) : g.val • (-1 : Lˣ) = -1 := by
    apply Units.ext
    change g.val (-1) = -1
    rw [map_neg, map_one]
  rw [← cyclic_kummer_comparison H 2 (-1) prim fix (fun g h => v g * u h)]
  let ε (g : H) := (-1 : Lˣ) ^ (v g).val
  have eps_sq (g : H) : ε g * ε g = 1 := by
    unfold ε
    rw [← sq, ← pow_mul, Nat.mul_comm, pow_mul, neg_sq, one_pow, one_pow]
  have two : (1 : Binary) + 1 = 0 := by decide
  constructor
  · rintro ⟨b, cb, hb⟩
    obtain ⟨c, eq, triv, same⟩ := kernel_normalization H u hu b cb (by
      intro g h e
      unfold unitCoboundary
      rw [← hb, e, mul_zero, ZMod.val_zero, pow_zero])
    have law (g : H) : c g * (g.val • c s) = ε g * c (g * s) := by
      have e := eq g s
      unfold unitCoboundary at e
      rw [← hb, hs, mul_one] at e
      exact div_eq_iff_eq_mul.mp e
    refine ⟨c s * z, fun g => ?_⟩
    have act : g.val • (c s * z) = (g.val • c s) * (ε g * z) := by
      rw [← show g.val • z = ε g * z from hz g]
      simp only [AlgEquiv.smul_units_def, map_mul]
    have e := law g
    constructor
    · intro hg
      rw [triv g hg, one_mul, same (g * s) s (by rw [hu, hg, zero_add])] at e
      rw [act, e, mul_mul_mul_comm, eps_sq, one_mul]
    intro hg
    rw [same g s (hg.trans hs.symm), triv (g * s) (by rw [hu, hg, hs, two]), mul_one] at e
    rw [act, mul_mul_mul_comm, e, mul_left_comm z, ← mul_assoc, eps_sq, one_mul, pow_two]
  rintro ⟨t, ht⟩
  let r := t / z
  let b (g : H) := if u g = 1 then r else 1
  refine ⟨b, cu.comp (fun i => if i = 1 then r else 1), fun g h => ?_⟩
  have act : g.val • r = (g.val • t) / (ε g * z) := by
    rw [← show g.val • z = ε g * z from hz g]
    simp only [r, AlgEquiv.smul_units_def, map_div]
  have cases₂ : ∀ i : Binary, i = 0 ∨ i = 1 := by decide
  rcases cases₂ (u h) with eh | eh
  · simp [b, hu, eh]
  rw [eh, mul_one]
  change ε g = _
  rcases cases₂ (u g) with eg | eg
  · have e : g.val • r = ε g * r := by
      rw [act, (ht g).1 eg, div_eq_iff_eq_mul]
      unfold r
      rw [mul_mul_mul_comm, eps_sq, one_mul, div_mul_cancel]
    simp [b, eh, eg, hu, e]
  have e : r * (g.val • r) = ε g := by
    rw [act]
    unfold r
    rw [div_mul_div_comm, (ht g).2 eg, div_eq_iff_eq_mul, mul_left_comm z,
      ← mul_assoc, eps_sq, one_mul, pow_two]
  simp [b, eh, eg, hu, two]
  exact e.symm

end B0198.RamifiedCharacters
