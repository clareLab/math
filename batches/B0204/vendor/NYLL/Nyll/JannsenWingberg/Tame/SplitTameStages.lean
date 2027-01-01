/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Tame.FiniteTameGroup
public import Nyll.JannsenWingberg.Tame.TameFiniteStages

/-! # The split cyclic factors of a finite tame stage -/

public section

noncomputable section

namespace JannsenWingberg.TamePresentation

open ClassFormation

/-- The marked tame group maps onto the split group whenever the inertia action has the
prescribed Frobenius period. The marked generators are the distinguished cyclic generators. -/
theorem exists_split_tame_quotient {q e f : ℕ} [NeZero e] [NeZero f]
    (hf : 0 < f) (h : (q : ZMod e) ^ f = 1) :
    let D := FiniteTameGroup hf h
    let : TopologicalSpace D := ⊥
    ∃ a : Carrier q →ₜ* D, Function.Surjective a ∧
      a (sigma q) = SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod f)) ∧
      a (tau q) = SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod e)) := by
  let D := FiniteTameGroup hf h
  let : TopologicalSpace D := ⊥
  let : DiscreteTopology D := ⟨rfl⟩
  let : Finite D := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let s := finiteTameSigma hf h
  let t := finiteTameTau hf h
  have hr : s * t * s⁻¹ = t ^ q := finiteTameSigma_conj_tau hf h
  let a := lift q s t hr
  refine ⟨a, ?_, lift_sigma q s t hr, lift_tau q s t hr⟩
  intro d
  refine ⟨tau q ^ d.left.toAdd.val * sigma q ^ d.right.toAdd.val, ?_⟩
  change lift q s t hr _ = d
  rw [map_mul, map_pow, map_pow, lift_sigma, lift_tau]
  exact finiteTameGroup_normalForm hf h d

/-- A factorial stage is the split product of the two cyclic groups of its specified
orders. The equivalence sends each marked generator to the corresponding cyclic generator. -/
theorem exists_stage_marked_mulEquiv_split {q M : ℕ} (hq : 1 < q) (hM : 0 < M) (m : ℕ) :
    let e := inertiaPeriod q M m
    let f := frobeniusPeriod M m
    ∃ (hf : 0 < f) (h : (q : ZMod e) ^ f = 1),
      let D := FiniteTameGroup hf h
      ∃ a : Stage q M m ≃* D,
        a (stageProjection q M m (sigma q)) = SemidirectProduct.inr (Multiplicative.ofAdd 1) ∧
        a (stageProjection q M m (tau q)) = SemidirectProduct.inl (Multiplicative.ofAdd 1) := by
  let e := inertiaPeriod q M m
  let f := frobeniusPeriod M m
  have hf : 0 < f := frobeniusPeriod_pos hM m
  have he : 0 < e := inertiaPeriod_pos hq hM m
  let : NeZero e := ⟨he.ne'⟩
  let : NeZero f := ⟨hf.ne'⟩
  have h : (q : ZMod e) ^ f = 1 := by
    have hqf : q ^ f = e + 1 :=
      (Nat.sub_add_cancel (pow_pos (Nat.zero_lt_of_lt hq) f)).symm
    rw [← Nat.cast_pow, hqf, Nat.cast_add, ZMod.natCast_self, Nat.cast_one, zero_add]
  let D := FiniteTameGroup hf h
  let : TopologicalSpace D := ⊥
  let : DiscreteTopology D := ⟨rfl⟩
  obtain ⟨a, ha, hσ, hτ⟩ := exists_split_tame_quotient hf h
  have hσpow : a (sigma q) ^ f = 1 := by
    rw [hσ, ← map_pow SemidirectProduct.inr]
    have hone : (Multiplicative.ofAdd (1 : ZMod f)) ^ f = 1 := by
      apply Multiplicative.ext
      change f • (1 : ZMod f) = 0
      rw [nsmul_one, ZMod.natCast_self]
    rw [hone, map_one]
  have hτpow : a (tau q) ^ e = 1 := by
    rw [hτ, ← map_pow SemidirectProduct.inl]
    have hone : (Multiplicative.ofAdd (1 : ZMod e)) ^ e = 1 := by
      apply Multiplicative.ext
      change e • (1 : ZMod e) = 0
      rw [nsmul_one, ZMod.natCast_self]
    rw [hone, map_one]
  let aQ : Stage q M m →ₜ* D :=
    ProCGroups.QuotientGroup.liftₜ (stageKernel q M m) a (stageKernel_le_ker a hσpow hτpow)
  have haQ : Function.Surjective aQ := by
    intro d
    obtain ⟨x, hx⟩ := ha d
    exact ⟨stageProjection q M m x, hx⟩
  have hcard : Nat.card (Stage q M m) ≤ Nat.card D := by
    refine (Nat.card_le_card_of_surjective _ (stage_powers_surjective hq hM m)).trans_eq ?_
    rw [Nat.card_prod, Nat.card_fin, Nat.card_fin]
    exact (natCard_finiteTameGroup hf h).symm
  let : Finite (Stage q M m) := stage_finite hq hM m
  let aE := MulEquiv.ofBijective aQ.toMonoidHom (haQ.bijective_of_nat_card_le hcard)
  exact ⟨hf, h, aE, hσ, hτ⟩

end JannsenWingberg.TamePresentation

end
