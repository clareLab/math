module

public import B0198.Arithmetic.ResidueUnitClasses

public section

namespace B0198.Arithmetic

open NumberField IsDedekindDomain HeightOneSpectrum WithZero
open scoped WithZero Classical

variable {K : Type*} [Field K] [NumberField K] (p : PrimeIdeal K)

theorem localOrd_zpow (x : (p.adicCompletion K)ˣ) (z : ℤ) :
    localOrd p (x ^ z) = z * localOrd p x := by
  let f : (p.adicCompletion K)ˣ →* Multiplicative ℤ :=
    { toFun := fun y => Multiplicative.ofAdd (localOrd p y)
      map_one' := by simp [localOrd]
      map_mul' := fun a b => by rw [localOrd_mul, ofAdd_add] }
  have e := congrArg Multiplicative.toAdd (map_zpow f x z)
  rwa [toAdd_zpow, smul_eq_mul] at e

theorem finiteSquareClasses :
    Nat.card (SquareClass (p.adicCompletion K)) ≤
      4 * Ideal.absNorm p.asIdeal ^ dyadicOrder p := by
  let R := 𝓞 K ⧸ squareModulus p
  let F := p.adicCompletion K
  let q := squareProjection F
  have : Finite R := primePower_finite p (2 * dyadicOrder p + 1)
  obtain ⟨f, hf⟩ := residueUnitClasses p
  have he : (powMonoidHom 2 : Rˣ →* Rˣ).range ≤ f.ker := by
    rintro _ ⟨z, rfl⟩
    rw [MonoidHom.mem_ker, powMonoidHom_apply, map_pow, squareClass_sq]
  have hc : Nat.card f.range ≤ 2 * Ideal.absNorm p.asIdeal ^ dyadicOrder p := by
    rw [← Subgroup.index_ker (G' := SquareClass F) f]
    exact (Nat.le_of_dvd Subgroup.index_pos (Subgroup.index_dvd_of_le he)).trans
      (residue_square_index p (dyadicOrder p))
  obtain ⟨t, ht⟩ := exists_localOrd p 1
  let g (i : Bool × f.range) : SquareClass F :=
    i.2.val * (if i.1 then q t else 1)
  have hg : Function.Surjective g := by
    intro w
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective w
    let n := localOrd p x
    let y := x * t ^ (-n)
    have hy : Valued.v y.val = 1 := by
      change adicCompletion.valuation K p y.val = 1
      rw [localOrd_exp, show localOrd p y = 0 by
        unfold y n; rw [localOrd_mul, localOrd_zpow, ht]; ring, neg_zero, exp_zero]
    have hx : q y * q t ^ n = q x := by
      unfold y
      rw [map_mul, map_zpow, zpow_neg, inv_mul_cancel_right]
    have hd (m : ℤ) : q t ^ (2 * m) = 1 := by
      rw [two_mul, zpow_add, ← sq, squareClass_sq]
    rcases Int.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · refine ⟨(false, ⟨_, hf _ hy⟩), ?_⟩
      rw [show n = 2 * m by omega, hd] at hx
      exact hx
    · refine ⟨(true, ⟨_, hf _ hy⟩), ?_⟩
      rw [hm, zpow_add, hd, zpow_one (q t), one_mul (q t)] at hx
      exact hx
  have := finite_squareClass_adic p
  have hh := Nat.card_le_card_of_surjective g hg
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at hh
  exact hh.trans (by linarith)

end B0198.Arithmetic
