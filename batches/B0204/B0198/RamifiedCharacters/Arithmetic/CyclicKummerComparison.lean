module

public import B0198.RamifiedCharacters.Arithmetic.KummerInjectivity
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

public section

namespace B0198.RamifiedCharacters

variable {L : Type} [Field L] {n : ℕ} [NeZero n] {ζ : Lˣ}

theorem root_exponents (hz : IsPrimitiveRoot ζ.val n) (i j : ℕ) :
    ζ ^ i = ζ ^ j ↔ (i : ZMod n) = (j : ZMod n) := by
  have hn := NeZero.pos n
  rw [← Units.val_inj, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
    (hz.isOfFinOrder hn.ne').pow_eq_pow_iff_modEq, ← hz.eq_orderOf,
    ZMod.natCast_eq_natCast_iff]

theorem root_smul (hz : IsPrimitiveRoot ζ.val n) (a : ZMod n) (r : ℕ) :
    ζ ^ (r • a).val = (ζ ^ a.val) ^ r := by
  rw [← pow_mul, root_exponents hz, ZMod.natCast_zmod_val, Nat.cast_mul,
    ZMod.natCast_zmod_val, nsmul_eq_mul, mul_comm]

theorem cyclic_kummer_comparison : Statements.CyclicKummerComparison := by
  classical
  intro K L _ _ _ _ H n _ ζ hz fix w
  let e (a : ZMod n) := ζ ^ a.val
  have inj : Function.Injective e := by
    intro a b h
    simpa only [ZMod.natCast_zmod_val] using (root_exponents hz a.val b.val).mp h
  have sub (a b c : ZMod n) (g : H) : e (a + b - c) = e a * (g.val • e b) / e c := by
    unfold e
    rw [smul_pow', fix, eq_div_iff_mul_eq', ← pow_add, ← pow_add,
      root_exponents hz, Nat.cast_add, Nat.cast_add]
    simp only [ZMod.natCast_zmod_val, sub_add_cancel]
  constructor
  · rintro ⟨b, cb, hb⟩
    have ann (g h : H) : (b g * (g.val • b h) / b (g * h)) ^ n = 1 := by
      rw [← hb, ← pow_mul, Nat.mul_comm, pow_mul,
        show ζ ^ n = 1 from Units.ext ((Units.val_pow_eq_pow_val _ _).trans hz.pow_eq_one),
        one_pow]
    obtain ⟨c, cc, hc, eq⟩ := kummer_injectivity H n (NeZero.pos n) b cb ann
    have mem (g : H) : c g ∈ Set.range e := by
      have h : (c g).val ^ n = 1 := by
        rw [← Units.val_pow_eq_pow_val, hc, Units.val_one]
      obtain ⟨i, _, hi⟩ := hz.eq_pow_of_pow_eq_one h
      refine ⟨i, Eq.trans ?_ (show ζ ^ i = c g from
        Units.ext ((Units.val_pow_eq_pow_val _ _).trans hi))⟩
      exact (root_exponents hz _ _).mpr (ZMod.natCast_zmod_val _)
    let d := Function.invFun e
    have hd (g : H) : e (d (c g)) = c g := Function.invFun_eq (mem g)
    refine ⟨d ∘ c, cc.comp d, fun g h => inj ?_⟩
    simp only [Function.comp_apply, sub _ _ _ g, hd, eq, ← hb]
    rfl
  rintro ⟨c, cc, hc⟩
  refine ⟨e ∘ c, cc.comp e, fun g h => ?_⟩
  rw [hc]
  exact sub _ _ _ g

end B0198.RamifiedCharacters
