module

public import B0055.Difference
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.ZMod

@[expose] public section

namespace B0066

open Function B0055 B0055.Statements

theorem toCircle_eq_toAddCircle {p : ℕ} [NeZero p] (a : ZMod p) :
    toCircle p a = ZMod.toAddCircle a :=
  (ZMod.toAddCircle_apply a).symm

theorem exists_multilinearMap_of_cubeDiff {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V]
    [Module (ZMod p) V] {k : ℕ} {P : V → UnitAddCircle} {T : (Fin k → V) → ZMod p}
    (hT : ∀ h x, cubeDiff P h x = ZMod.toAddCircle (T h)) :
    ∃ M : (Fin k → V) →ₘₗ[ZMod p] ZMod p, ⇑M = T ∧
      ∀ (σ : Equiv.Perm (Fin k)) (h : Fin k → V), M (h ∘ σ) = M h := by
  have hadd : ∀ (h : Fin k → V) (i : Fin k) (a b : V),
      T (update h i (a + b)) = T (update h i a) + T (update h i b) := by
    intro h i a b
    have e := hT (update h i (a + b)) 0
    rw [cubeDiff_update_add, zero_add, hT _ b, hT _ 0, ← map_add (ZMod.toAddCircle (N := p))] at e
    exact (ZMod.toAddCircle_injective p e).symm
  have hsmul : ∀ (h : Fin k → V) (i : Fin k) (c : ZMod p) (a : V),
      T (update h i (c • a)) = c * T (update h i a) := by
    intro h i c a
    let F : V →+ ZMod p := AddMonoidHom.mk' (fun v => T (update h i v)) (hadd h i)
    have hF : ∀ v, F v = T (update h i v) := fun v => rfl
    rw [← hF, ← hF, ← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul, map_nsmul, nsmul_eq_mul]
  refine ⟨{ toFun := T
            map_update_add' := fun h i a b => by convert hadd h i a b
            map_update_smul' := fun h i c a => by
              rw [RingHom.id_apply, smul_eq_mul]
              convert hsmul h i c a }, rfl, fun σ h => ?_⟩
  show T (h ∘ σ) = T h
  exact ZMod.toAddCircle_injective p (by rw [← hT _ 0, ← hT _ 0, cubeDiff_comp_equiv])

end B0066
