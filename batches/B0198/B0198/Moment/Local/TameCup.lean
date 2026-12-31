module

public import B0198.Moment.Local.Conditions
public import B0198.RamifiedCharacters.Arithmetic.DecompositionCup
public import B0198.RamifiedCharacters.Arithmetic.UnramifiedLocalCondition
public import B0198.RamifiedCharacters.Arithmetic.UnramifiedCoboundary

public section

namespace B0198.Moment.Local

open B0198.Arithmetic B0198.Twists NumberField B0198.RamifiedCharacters
open scoped Pointwise

abbrev dualAction (G M : Type) [Group G] [AddCommGroup M] [DistribMulAction G M] :
    DistribMulAction G (M →+ ZMod 2) where
  smul g f :=
    { toFun := fun x => f (g⁻¹ • x)
      map_zero' := by simp
      map_add' := fun a b => by simp [smul_add] }
  one_smul f := AddMonoidHom.ext fun x => by
    show f ((1 : G)⁻¹ • x) = f x
    rw [inv_one, one_smul]
  mul_smul g h f := AddMonoidHom.ext fun x => by
    show f ((g * h)⁻¹ • x) = f (h⁻¹ • g⁻¹ • x)
    rw [mul_inv_rev, mul_smul]
  smul_zero _ := AddMonoidHom.ext fun _ => rfl
  smul_add _ _ _ := AddMonoidHom.ext fun _ => rfl

theorem tame_cup_error : TameCupError := by
  intro F L _ _ _ _ _ M _ _ _ _ stab u w uc wc ucr wcr p odd triv uin τ hτ moves φ hφ
  obtain ⟨prime, lies⟩ := primeAbove_spec (L := L) p
  let P := primeAbove L p
  let D := MulAction.stabilizer Gal(L/F) P
  let x : D := ⟨τ, Ideal.inertia_le_stabilizer _ hτ⟩
  let y : D := ⟨φ, frobenius_mem_stabilizer p P prime lies φ hφ⟩
  let _ : DistribMulAction D (M →+ ZMod 2) := dualAction D M
  let B : (M →+ ZMod 2) →+ M →+ Binary := AddMonoidHom.id _
  let c : D → (M →+ ZMod 2) := fun g => w g.val
  let d : D → M := fun g => u g.val
  have key := decomposition_cup F L p P odd prime lies x y hτ moves hφ
    (M := M →+ ZMod 2) (N := M)
    (fun g hg m => AddMonoidHom.ext fun t =>
      congrArg m (triv _ (Subgroup.inv_mem _ hg) t))
    (fun g hg t => triv g.val hg t) B
    (fun g m t => by
      show m ((g⁻¹ : D) • (g : D) • t) = m t
      rw [inv_smul_smul])
    c d (wc.comp_continuous continuous_subtype_val) (uc.comp_continuous continuous_subtype_val)
    (fun g h => AddMonoidHom.ext fun t => wcr g.val h.val t) (fun g h => ucr g.val h.val)
  have hd0 : u τ = 0 := uin τ hτ
  have key' : (∃ b : D → Binary, IsLocallyConstant b ∧
      ∀ g h, B (c g) (g • d h) = b g + b h - b (g * h)) ↔ w τ (u φ) = 0 :=
    key.trans (by simp [B, c, d, x, y, hd0])
  have z2 : ∀ v : ZMod 2, v = 1 ↔ ¬ v = 0 := by decide
  rw [z2]
  exact not_congr key'

end B0198.Moment.Local
