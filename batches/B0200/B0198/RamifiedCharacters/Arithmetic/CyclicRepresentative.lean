module

public import B0198.RamifiedCharacters.Arithmetic.CyclicKummerComparison
public import B0198.RamifiedCharacters.Arithmetic.UnitCoboundary
import Mathlib.Topology.LocallyConstant.Basic

public section

namespace B0198.RamifiedCharacters

theorem cyclic_representative : Statements.CyclicRepresentative := by
  classical
  rintro K L _ _ _ _ H n _ ζ hz fix w cw hw ⟨b, cb, hb⟩
  have hn := NeZero.pos n
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed K
  have roots (u : Lˣ) : ∃ t : Lˣ, t ^ n = u := by
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq u.val hn
    have ne : x ≠ 0 := fun e => u.ne_zero (hx.symm.trans (by rw [e, zero_pow hn.ne']))
    exact ⟨Units.mk0 x ne, Units.ext ((Units.val_pow_eq_pow_val _ _).trans hx)⟩
  choose t ht using roots
  let c := t ∘ b
  have cc : IsLocallyConstant c := cb.comp t
  let a (g h : H) := w g h / unitCoboundary c g h
  have ca : IsLocallyConstant (Function.uncurry a) := cw.div (unit_coboundary_continuous c cc)
  have ann (g h : H) : a g h ^ n = 1 := by
    unfold a unitCoboundary c
    simp only [Function.comp_apply, div_pow, mul_pow, ← smul_pow', ht, hb, div_self']
  let e (i : ZMod n) := ζ ^ i.val
  let z (g h : H) := Function.invFun e (a g h)
  have cz : IsLocallyConstant (Function.uncurry z) := ca.comp (Function.invFun e)
  have eq (g h : H) : ζ ^ (z g h).val = a g h := by
    apply Function.invFun_eq (f := e)
    have hpow : (a g h).val ^ n = 1 := by
      rw [← Units.val_pow_eq_pow_val, ann, Units.val_one]
    obtain ⟨i, _, hi⟩ := hz.eq_pow_of_pow_eq_one hpow
    refine ⟨i, Eq.trans ?_ (show ζ ^ i = a g h from
      Units.ext ((Units.val_pow_eq_pow_val _ _).trans hi))⟩
    exact (root_exponents hz _ _).mpr (ZMod.natCast_zmod_val _)
  have act (g h k : H) : g.val • a h k = a h k := by
    rw [← eq, smul_pow', fix]
  have coc (g h k : H) : a g h * a (g * h) k = a h k * a g (h * k) := by
    rw [← act g h k]
    unfold a
    have div (u v : Lˣ) : g.val • (u / v) = (g.val • u) / (g.val • v) := by
      simp only [AlgEquiv.smul_units_def, map_div]
    rw [div_mul_div_comm, hw, unit_coboundary_cocycle, div, div_mul_div_comm]
  refine ⟨z, c, cz, cc, ?_, ?_⟩
  · intro g h k
    have r := coc g h k
    simp only [← eq, ← pow_add, root_exponents hz, Nat.cast_add, ZMod.natCast_zmod_val] at r
    exact r
  intro g h
  rw [eq]
  exact div_div_cancel _ _

end B0198.RamifiedCharacters
