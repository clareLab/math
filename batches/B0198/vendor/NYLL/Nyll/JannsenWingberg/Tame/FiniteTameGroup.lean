/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Ring.AddAut
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.SetTheory.Cardinal.Finite

/-! # The semidirect product of tame inertia by Frobenius -/

public section

noncomputable section

namespace JannsenWingberg.TamePresentation

private def periodUnit (q e f : ℕ) (hf : 0 < f) (h : (q : ZMod e) ^ f = 1) :
    (ZMod e)ˣ :=
  Units.mkOfMulEqOne (q : ZMod e) ((q : ZMod e) ^ (f - 1)) (by
    rw [← pow_succ', Nat.sub_add_cancel hf, h])

private theorem periodUnit_pow (q e f : ℕ) (hf : 0 < f) (h : (q : ZMod e) ^ f = 1) :
    periodUnit q e f hf h ^ f = 1 := by
  apply Units.ext
  exact h

private def unitPower {e f : ℕ} (u : (ZMod e)ˣ) (hu : u ^ f = 1) :
    Multiplicative (ZMod f) →* (ZMod e)ˣ := by
  let powers : ℤ →+ Additive (ZMod e)ˣ :=
    { toFun := fun n => Additive.ofMul (u ^ n)
      map_zero' := zpow_zero u
      map_add' := zpow_add u }
  let g := ZMod.lift f ⟨powers, by
    change Additive.ofMul (u ^ (f : ℤ)) = Additive.ofMul 1
    rw [zpow_natCast, hu]⟩
  exact
    { toFun := fun n => (g n.toAdd).toMul
      map_one' := g.map_zero
      map_mul' := fun a b => g.map_add a.toAdd b.toAdd }

private theorem unitPower_generator {e f : ℕ} (u : (ZMod e)ˣ) (hu : u ^ f = 1) :
    unitPower u hu (Multiplicative.ofAdd (1 : ZMod f)) = u := by
  have hone : (1 : ZMod f) = ((1 : ℤ) : ZMod f) := Int.cast_one.symm
  rw [hone]
  unfold unitPower
  change ((ZMod.lift f _ ((1 : ℤ) : ZMod f)) : Additive (ZMod e)ˣ).toMul = u
  rw [ZMod.lift_coe]
  exact zpow_one u

/-- The action of a cyclic Frobenius group on the cyclic tame inertia group. -/
def finiteFrobeniusAction {q e f : ℕ} (hf : 0 < f) (h : (q : ZMod e) ^ f = 1) :
    Multiplicative (ZMod f) →* MulAut (Multiplicative (ZMod e)) :=
  (MulAutMultiplicative (ZMod e)).symm.toMonoidHom.comp
    (AddAut.mulLeft.comp (unitPower (periodUnit q e f hf h) (periodUnit_pow q e f hf h)))

/-- A generator of the Frobenius factor raises inertia to its qth power. -/
theorem finiteFrobeniusAction_generator {q e f : ℕ} (hf : 0 < f)
    (h : (q : ZMod e) ^ f = 1) :
    finiteFrobeniusAction hf h (Multiplicative.ofAdd (1 : ZMod f))
      (Multiplicative.ofAdd (1 : ZMod e)) = (Multiplicative.ofAdd (1 : ZMod e)) ^ q := by
  unfold finiteFrobeniusAction
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, unitPower_generator]
  apply Multiplicative.ext
  change (q : ZMod e) * 1 = q • (1 : ZMod e)
  rw [mul_one, nsmul_one]

/-- The split tame group with inertia period `e` and Frobenius period `f`.
Frobenius acts by raising inertia elements to the `q`th power. -/
abbrev FiniteTameGroup {q e f : ℕ} (hf : 0 < f) (h : (q : ZMod e) ^ f = 1) :=
  Multiplicative (ZMod e) ⋊[finiteFrobeniusAction hf h] Multiplicative (ZMod f)

variable {q e f : ℕ} (hf : 0 < f) (h : (q : ZMod e) ^ f = 1)

/-- The distinguished Frobenius generator of the split tame group. -/
@[expose] def finiteTameSigma : FiniteTameGroup hf h :=
  SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod f))

/-- The distinguished inertia generator of the split tame group. -/
@[expose] def finiteTameTau : FiniteTameGroup hf h :=
  SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod e))

/-- Conjugation by Frobenius acts on the inertia generator by its `q`th power. -/
theorem finiteTameSigma_conj_tau :
    finiteTameSigma hf h * finiteTameTau hf h * (finiteTameSigma hf h)⁻¹ =
      finiteTameTau hf h ^ q := by
  change SemidirectProduct.inr _ * SemidirectProduct.inl _ *
    (SemidirectProduct.inr _)⁻¹ = (SemidirectProduct.inl _) ^ q
  rw [← map_inv, ← SemidirectProduct.inl_aut, finiteFrobeniusAction_generator, map_pow]

/-- The order of the marked tame inertia generator is its specified period. -/
theorem orderOf_finiteTameTau : orderOf (finiteTameTau hf h) = e :=
  (orderOf_injective (SemidirectProduct.inl (φ := finiteFrobeniusAction hf h))
    SemidirectProduct.inl_injective (Multiplicative.ofAdd (1 : ZMod e))).trans
      (ZMod.addOrderOf_one e)

/-- The order of the marked Frobenius generator is its specified period. -/
theorem orderOf_finiteTameSigma : orderOf (finiteTameSigma hf h) = f :=
  (orderOf_injective (SemidirectProduct.inr (φ := finiteFrobeniusAction hf h))
    SemidirectProduct.inr_injective (Multiplicative.ofAdd (1 : ZMod f))).trans
      (ZMod.addOrderOf_one f)

/-- The cardinality is the product of the inertia and Frobenius periods. -/
theorem natCard_finiteTameGroup : Nat.card (FiniteTameGroup hf h) = e * f := by
  rw [FiniteTameGroup, SemidirectProduct.card]
  change Nat.card (ZMod e) * Nat.card (ZMod f) = _
  rw [Nat.card_zmod, Nat.card_zmod]

/-- The two coordinates of the word τⁱσʲ are the exponents reduced modulo the periods. -/
theorem finiteTameTau_pow_mul_sigma_pow (i j : ℕ) :
    finiteTameTau hf h ^ i * finiteTameSigma hf h ^ j =
      ⟨Multiplicative.ofAdd (i : ZMod e), Multiplicative.ofAdd (j : ZMod f)⟩ := by
  rw [finiteTameTau, finiteTameSigma, ← map_pow SemidirectProduct.inl,
    ← map_pow SemidirectProduct.inr]
  simpa only [← ofAdd_nsmul, nsmul_one] using
    (SemidirectProduct.mk_eq_inl_mul_inr (φ := finiteFrobeniusAction hf h)
      (Multiplicative.ofAdd (j : ZMod f)) (Multiplicative.ofAdd (i : ZMod e))).symm

/-- With a positive inertia period, the least nonnegative representatives of the two
coordinates give an inertia power followed by a Frobenius power for every element. -/
theorem finiteTameGroup_normalForm [NeZero e] (x : FiniteTameGroup hf h) :
    finiteTameTau hf h ^ x.left.toAdd.val * finiteTameSigma hf h ^ x.right.toAdd.val = x := by
  let : NeZero f := ⟨hf.ne'⟩
  simp only [finiteTameTau_pow_mul_sigma_pow, ZMod.natCast_zmod_val]
  rfl

/-- Each element has a unique expression τⁱσʲ with the exponents in their respective periods. -/
theorem finiteTameGroup_existsUnique_normalForm [NeZero e] (x : FiniteTameGroup hf h) :
    ∃! ij : Fin e × Fin f, finiteTameTau hf h ^ ij.1.val * finiteTameSigma hf h ^ ij.2.val = x := by
  let : NeZero f := ⟨hf.ne'⟩
  refine ⟨(⟨_, x.left.toAdd.val_lt⟩, ⟨_, x.right.toAdd.val_lt⟩),
    finiteTameGroup_normalForm hf h x, ?_⟩
  rintro ⟨i, j⟩ hword
  rw [finiteTameTau_pow_mul_sigma_pow] at hword
  apply Prod.ext
  · apply Fin.ext
    exact (ZMod.val_natCast_of_lt i.isLt).symm.trans
      (congrArg (fun y : FiniteTameGroup hf h => y.left.toAdd.val) hword)
  · apply Fin.ext
    exact (ZMod.val_natCast_of_lt j.isLt).symm.trans
      (congrArg (fun y : FiniteTameGroup hf h => y.right.toAdd.val) hword)

end JannsenWingberg.TamePresentation

end
