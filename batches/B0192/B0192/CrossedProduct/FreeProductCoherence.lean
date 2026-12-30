module

public import B0192.CrossedProduct.AmalgamPower
public import B0192.CrossedProduct.FreeProductBasis

@[expose] public section

namespace B0192

open Monoid.Coprod

universe u

variable {A B P : Type u} [Group A] [Group B] [Group P]
  {i : A →* P} {j : B →* P} [IsFreeGroup A] [IsFreeGroup B]

theorem IsAmalgam.isCoherent_power (h : IsAmalgam i j 1 1)
    (k : Type u) [Field k] {a : A} {b : B} (ha : a ≠ 1) (hb : b ≠ 1)
    (w : P) (hw : IsConj w (i a * j b)) (n : ℕ) :
    IsCoherent (MonoidAlgebra k (P ⧸ Subgroup.normalClosure {w ^ n})) := by
  obtain ⟨ι, s, e, hl, hr⟩ := h.exists_partition
  by_cases hn : n = 0
  · have : IsFreeGroup P := IsFreeGroup.ofMulEquiv e.symm
    let q := QuotientGroup.mk' (Subgroup.normalClosure {w ^ n})
    have hi : Function.Injective q := by
      rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_mk', hn, pow_zero,
        Subgroup.normalClosure_eq_bot_iff]
    have : IsFreeGroup (P ⧸ Subgroup.normalClosure {w ^ n}) :=
      IsFreeGroup.ofMulEquiv (MulEquiv.ofBijective q ⟨hi, QuotientGroup.mk_surjective⟩)
    exact isCoherent_groupAlgebra_of_free _
  let x : letterSubgroup s := ⟨e (i a), hl a⟩
  let y : letterSubgroup sᶜ := ⟨(e (j b))⁻¹, inv_mem (hr b)⟩
  have hx : x ≠ 1 := by
    obtain ⟨p, hp, _⟩ := h.lift _ (MonoidHom.id A) 1 (by simp)
    intro he
    have hh : i a = 1 := e.injective ((congrArg Subtype.val he).trans (map_one e).symm)
    exact ha ((hp a).symm.trans ((congrArg p hh).trans (map_one p)))
  have hy : y ≠ 1 := by
    obtain ⟨p, _, hp⟩ := h.lift _ 1 (MonoidHom.id B) (by simp)
    intro he
    have hy' : (e (j b))⁻¹ = 1 := congrArg Subtype.val he
    have hh : j b = 1 := e.injective ((inv_eq_one.mp hy').trans (map_one e).symm)
    exact hb ((hp b).symm.trans ((congrArg p hh).trans (map_one p)))
  have hc := isCoherent_amalgam_power k s x y hx hy n (Nat.pos_of_ne_zero hn)
  have he : (Subgroup.normalClosure {w ^ n}).map e.toMonoidHom =
      Subgroup.normalClosure {(x.val * y.val⁻¹) ^ n} := by
    rw [Subgroup.map_normalClosure _ _ e.surjective, Set.image_singleton]
    apply normalClosure_eq_of_isConj
    obtain ⟨g, hg⟩ := isConj_iff.mp hw
    refine isConj_iff.mpr ⟨e g, ?_⟩
    change e g * e (w ^ n) * (e g)⁻¹ = (e (i a) * ((e (j b))⁻¹)⁻¹) ^ n
    rw [← map_inv, ← map_mul, ← map_mul, ← conj_pow, hg, map_pow, map_mul, inv_inv]
  let t := QuotientGroup.congr _ _ e he
  exact isCoherent_groupAlgebra_of_left k
    (isLeftCoherent_of_ringEquiv (MonoidAlgebra.mapDomainRingEquiv k t.symm) hc.1)

theorem isCoherent_power_two_syllables (k : Type u) [Field k]
    {a : A} {b : B} (ha : a ≠ 1) (hb : b ≠ 1)
    (w : Monoid.Coprod A B) (hw : IsConj w (inl a * inr b)) (n : ℕ) :
    IsCoherent (MonoidAlgebra k (Monoid.Coprod A B ⧸ Subgroup.normalClosure {w ^ n})) :=
  isAmalgam_coprod.isCoherent_power k ha hb w hw n

end B0192
