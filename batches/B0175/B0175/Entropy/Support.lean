module

public import B0175.Entropy.InformationSet
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace B0175

open Module

variable {p d : ℕ} [Fact p.Prime] {V : Type*}

def uncurriedSubmodule (K : AddSubgroup (V → Fin d → ZMod p)) :
    Submodule (ZMod p) (V × Fin d → ZMod p) where
  carrier := {f | (fun v t => f (v, t)) ∈ K}
  add_mem' hf hg := add_mem hf hg
  zero_mem' := zero_mem K
  smul_mem' c f hf := by
    have e : (fun v t => (c • f) (v, t)) = c.val • fun v t => f (v, t) := by
      funext v t
      simp only [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, ZMod.natCast_zmod_val]
    show (fun v t => (c • f) (v, t)) ∈ K
    rw [e]
    exact nsmul_mem hf _

theorem natCard_uncurriedSubmodule (K : AddSubgroup (V → Fin d → ZMod p)) :
    Nat.card (uncurriedSubmodule K) = Nat.card K :=
  Nat.card_congr
    { toFun := fun f => ⟨fun v t => f.1 (v, t), f.2⟩
      invFun := fun f => ⟨fun q => f.1 q.1 q.2, f.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

def supportedSubgroup (K : AddSubgroup (V → Fin d → ZMod p)) (S : Finset V) :
    AddSubgroup (V → Fin d → ZMod p) where
  carrier := {f | f ∈ K ∧ ∀ v ∉ S, f v = 0}
  add_mem' hf hg := ⟨add_mem hf.1 hg.1, fun v hv => by simp [hf.2 v hv, hg.2 v hv]⟩
  zero_mem' := ⟨zero_mem K, fun _ _ => rfl⟩
  neg_mem' hf := ⟨neg_mem hf.1, fun v hv => by simp [hf.2 v hv]⟩

theorem natCard_supportedSubgroup [Fintype V] [DecidableEq V] (K : AddSubgroup (V → Fin d → ZMod p))
    (S : Finset V) :
    Nat.card (supportedSubgroup K S) = Nat.card (uncurriedSubmodule K ⊓
      vanishingOutside (S ×ˢ (Finset.univ : Finset (Fin d))) :
        Submodule (ZMod p) (V × Fin d → ZMod p)) :=
  Nat.card_congr
    { toFun := fun f => ⟨fun x => f.1 x.1 x.2, Submodule.mem_inf.2 ⟨f.2.1, fun x hx => by
          have h : x.1 ∉ S := fun h => hx (Finset.mem_product.2 ⟨h, Finset.mem_univ _⟩)
          show f.1 x.1 x.2 = 0
          rw [f.2.2 x.1 h]
          rfl⟩⟩
      invFun := fun g => ⟨fun v t => g.1 (v, t), (Submodule.mem_inf.1 g.2).1, fun v hv =>
          funext fun t => (Submodule.mem_inf.1 g.2).2 (v, t)
            fun h => hv (Finset.mem_product.1 h).1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem card_supportedSubgroup_pow_le [Group V] [Fintype V] [DecidableEq V]
    (K : AddSubgroup (V → Fin d → ZMod p)) (hK : ∀ c : V, ∀ f ∈ K, (fun v => f (v * c)) ∈ K)
    (S : Finset V) :
    Nat.card (supportedSubgroup K S) ^ Fintype.card V ≤ Nat.card K ^ S.card := by
  classical
  set K' := uncurriedSubmodule K with hK'def
  let e : V → (V × Fin d) ≃ (V × Fin d) := fun c => (Equiv.mulRight c).prodCongr (Equiv.refl _)
  have hK' : ∀ c, ∀ f ∈ K', (fun x => f (e c x)) ∈ K' := fun c f hf => hK c _ hf
  have hk : ∀ x : V × Fin d,
      (Finset.univ.filter fun c => e c x ∈ S ×ˢ (Finset.univ : Finset (Fin d))).card =
        S.card := by
    intro x
    have h : (Finset.univ.filter fun c => e c x ∈ S ×ˢ (Finset.univ : Finset (Fin d))) =
        S.image fun s => x.1⁻¹ * s := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_image, e, Equiv.prodCongr_apply, Equiv.coe_mulRight, Equiv.coe_refl,
        Prod.map_fst, and_true]
      constructor
      · intro h
        exact ⟨_, h, inv_mul_cancel_left _ _⟩
      · rintro ⟨s, hs, rfl⟩
        simpa using hs
    rw [h, Finset.card_image_of_injective _ (mul_right_injective _)]
  have h := card_mul_finrank_vanishingOutside_le e K' hK' (S ×ˢ Finset.univ) S.card hk
  have hcK : Nat.card K = p ^ finrank (ZMod p) K' := by
    rw [← natCard_uncurriedSubmodule, Module.natCard_eq_pow_finrank (K := ZMod p),
      Nat.card_zmod]
  have hcS : Nat.card (supportedSubgroup K S) = p ^ finrank (ZMod p)
      (K' ⊓ vanishingOutside (S ×ˢ (Finset.univ : Finset (Fin d))) :
        Submodule (ZMod p) (V × Fin d → ZMod p)) := by
    rw [natCard_supportedSubgroup, Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  rw [hcK, hcS, ← pow_mul, ← pow_mul]
  refine Nat.pow_le_pow_right (Fact.out : p.Prime).pos ?_
  rw [mul_comm, mul_comm (finrank _ _)]
  exact h

end B0175
