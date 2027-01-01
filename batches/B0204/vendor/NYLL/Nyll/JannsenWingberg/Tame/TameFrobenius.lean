/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Profinite.ProfinitePower
public import Nyll.JannsenWingberg.Tame.Tame
public import Nyll.JannsenWingberg.Tame.TamePresentation

/-!
# Frobenius and inertia in the tame presentation

The marked Frobenius splits the degree map to the profinite integers. When the residue
cardinality is a positive power of `p`, the marked inertia generator has prime-to-`p` order
in each finite quotient.
-/

@[expose] public section

noncomputable section

namespace JannsenWingberg.TamePresentation

open ClassFormation ProCGroups

/-- The tame degree map sends Frobenius to `1` and kills the tame inertia generator. -/
def degree (q : ℕ) : Carrier q →ₜ* ZHatMul :=
  lift q (Multiplicative.ofAdd (1 : ZHat)) 1 (by
    rw [mul_one, mul_inv_cancel, one_pow])

/-- The tame degree of the marked Frobenius is `1`. -/
@[simp] theorem degree_sigma (q : ℕ) :
    degree q (sigma q) = Multiplicative.ofAdd (1 : ZHat) := by
  unfold degree
  exact lift_sigma q _ _ _

/-- The marked inertia generator has degree zero. -/
@[simp] theorem degree_tau (q : ℕ) : degree q (tau q) = 1 := by
  unfold degree
  exact lift_tau q _ _ _

/-- Profinite powers of the marked Frobenius define the section of the tame degree map. -/
def frobeniusSection (q : ℕ) : ZHatMul →ₜ* Carrier q :=
  profinitePowerHom (sigma q)

/-- The chosen section is a right inverse to the tame degree map. -/
theorem degree_comp_frobeniusSection (q : ℕ) :
    (degree q).comp (frobeniusSection q) = ContinuousMonoidHom.id ZHatMul := by
  apply zHatMul_continuousHom_ext
  change degree q (profinitePower (sigma q) 1) = Multiplicative.ofAdd (1 : ZHat)
  rw [profinitePower_one, degree_sigma]

/-- Every profinite integer is the degree of its marked Frobenius power. -/
@[simp] theorem degree_frobeniusSection (q : ℕ) (a : ZHatMul) :
    degree q (frobeniusSection q a) = a :=
  DFunLike.congr_fun (degree_comp_frobeniusSection q) a

/-- The tame degree is onto. -/
theorem degree_surjective (q : ℕ) : Function.Surjective (degree q) :=
  fun a => ⟨frobeniusSection q a, degree_frobeniusSection q a⟩

/-- The inertia generator has prime-to-`p` order in every finite tame quotient. -/
theorem not_dvd_orderOf_tau_quotient (p f : ℕ) [Fact p.Prime] (hf : 0 < f)
    (U : OpenNormalSubgroup (Carrier (p ^ f))) :
    ¬p ∣ orderOf (ProC.OpenNormalSubgroup.quotientProj U (tau (p ^ f))) := by
  have hp : p.Prime := Fact.out
  have h := orderOf_map_coprime_of_tame_relation
    (ProC.OpenNormalSubgroup.quotientProj U).toMonoidHom (relation (p ^ f))
  exact hp.coprime_iff_not_dvd.mp (h.of_dvd_right (dvd_pow_self p hf.ne')).symm

/-- Profinite powers supported at `p` kill the marked tame inertia generator. -/
theorem profinitePower_tau_primeExponent_eq_one (p f : ℕ) [Fact p.Prime] (hf : 0 < f)
    (a : ℤ_[p]) : profinitePower (tau (p ^ f)) (primeExponent ⟨p, Fact.out⟩ a) = 1 :=
  profinitePower_primeExponent_eq_one ⟨p, Fact.out⟩ (tau (p ^ f)) a
    (not_dvd_orderOf_tau_quotient p f hf)

end JannsenWingberg.TamePresentation

end
