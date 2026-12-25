module

public import B0058.Homogeneity.PeriodicLift

@[expose] public section

namespace B0058

open Finset Function

universe u

namespace Nilspace

theorem isHomogeneous_of_hasPeriodicLifts {X : Type*} {N : Nilspace X} {m : ℕ}
    (hk : N.IsStep (m + 1)) {p : ℕ} (hp : p.Prime) (hτ : ∀ τ : N.StructureGroup m hk, p • τ = 0)
    (hL : N.HasPeriodicLifts p m) (hB : (N.factor m).IsHomogeneous p) : N.IsHomogeneous p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [isHomogeneous_iff]
  intro n g hg
  obtain ⟨β, hβ, hβp, hβb⟩ := hL n (periodize p (fun x => N.factorMap m (g x)))
    (isHomogeneous_iff.1 hB n _ (hg.factorMap m)) (periodize_isPeriodic p _)
  have hred : ∀ x : Fin n → ℤ, (∀ i, 0 ≤ x i ∧ x i < p) →
      (fun i => (((x i : ℤ) : ZMod p).val : ℤ)) = x := by
    intro x hx
    funext i
    rw [ZMod.val_intCast, Int.emod_eq_of_lt (hx i).1 (hx i).2]
  have hbox : ∀ x : Fin n → ℤ, ∀ i, 0 ≤ (((x i : ℤ) : ZMod p).val : ℤ) ∧
      (((x i : ℤ) : ZMod p).val : ℤ) < p :=
    fun x i => ⟨Nat.cast_nonneg _, by exact_mod_cast ZMod.val_lt _⟩
  have hrel : ∀ x ∈ {x : Fin n → ℤ | ∀ i, 0 ≤ x i ∧ x i < p}, N.Rel m (β x) (g x) := by
    intro x hx
    apply rel_of_factorMap_eq
    rw [hβb x]
    show N.factorMap m (g (fun i => (((x i : ℤ) : ZMod p).val : ℤ))) = N.factorMap m (g x)
    rw [hred x hx]
  obtain ⟨Δ, hΔ, hΔp, hΔe⟩ :=
    exists_periodic_eq_on_box hp hτ (isPolynomialLTOn_difference (hk := hk) hβ hg hrel)
  have hGg : ∀ x : Fin n → ℤ, (∀ i, 0 ≤ x i ∧ x i < p) → Δ x +ᵥ β x = g x := by
    intro x hx
    rw [hΔe x hx]
    exact difference_vadd (hrel x hx)
  have heq : (fun x : Fin n → ℤ => g (fun i => (((x i : ℤ) : ZMod p).val : ℤ))) =
      fun x => Δ x +ᵥ β x := by
    rw [← (hΔp.vadd hβp).periodize_eq]
    funext x
    show g (fun i => (((x i : ℤ) : ZMod p).val : ℤ)) =
      Δ (fun i => (((x i : ℤ) : ZMod p).val : ℤ)) +ᵥ β (fun i => (((x i : ℤ) : ZMod p).val : ℤ))
    rw [hGg _ (hbox x)]
  rw [heq]
  exact isPolynomialMap_vadd hΔ hβ

theorem isHomogeneous_extendsFromPlanes_extendsFromSlabs {p : ℕ} (hp : p.Prime) :
    ∀ (k : ℕ) {X : Type u} (N : Nilspace X), N.IsStep k →
      N.IsWeaklyHomogeneousInDimension p k →
        N.IsHomogeneous p ∧ N.ExtendsFromPlanes p ∧ N.ExtendsFromSlabs p
  | 0, X, N, hk, _ => by
    have hc : ∀ y z : X, y = z := eq_of_isStep_zero hk
    refine ⟨?_, ?_, ?_⟩
    · have : NeZero p := ⟨hp.ne_zero⟩
      rw [isHomogeneous_iff]
      intro n f _ m' x h
      convert mem_cubeOn_fin.1 (const_mem_cubeOn (N := N) (ι := Fin m') (f 0)) using 1
      funext v
      exact hc _ _
    · intro n i b b' _ _ _ _ _
      exact ⟨fun _ => b 0, fun _ _ _ => mem_cubeOn_fin.1 (const_mem_cubeOn _), fun _ _ => rfl,
        fun _ => hc _ _, fun _ => hc _ _, fun _ => hc _ _⟩
    · intro n i l b b' _ _ _ _ _
      exact ⟨fun _ => b 0, fun _ _ _ => mem_cubeOn_fin.1 (const_mem_cubeOn _), fun _ _ => rfl,
        fun _ _ => hc _ _, fun _ _ => hc _ _⟩
  | m + 1, X, N, hk, hw => by
    have : NeZero p := ⟨hp.ne_zero⟩
    have hB := isHomogeneous_extendsFromPlanes_extendsFromSlabs hp m (N.factor m)
      (factor_isStep m) ((hw.factor m).mono (by omega))
    have hτ : ∀ τ : N.StructureGroup m hk, p • τ = 0 := fun τ =>
      nsmul_eq_zero_of_isWeaklyHomogeneousInDimension hk hw τ
    have hL := hasPeriodicLifts hk hp hτ hw hB.2.1 hB.2.2
    exact ⟨isHomogeneous_of_hasPeriodicLifts hk hp hτ hL hB.1,
      extendsFromPlanes_of_factor hk hp hτ hL hB.2.1, extendsFromSlabs_of_factor hk hτ hL hB.2.2⟩

theorem isHomogeneous_of_isStep {p : ℕ} (hp : p.Prime) (k : ℕ) {X : Type u} (N : Nilspace X)
    (hk : N.IsStep k) (hw : N.IsWeaklyHomogeneousInDimension p k) : N.IsHomogeneous p :=
  (isHomogeneous_extendsFromPlanes_extendsFromSlabs hp k N hk hw).1

end Nilspace

theorem homogeneousStepNilspaces : Statements.HomogeneousStepNilspaces.{u} := by
  intro p hp k X N hk
  exact ⟨fun h => Nilspace.isWeaklyHomogeneousInDimension_of_isHomogeneous hp.two_le hk h k,
    fun hw => Nilspace.isHomogeneous_of_isStep hp k N hk hw⟩

theorem weaklyHomogeneousNilspaces : Statements.WeaklyHomogeneousNilspaces.{u} := by
  intro p hp X N hw
  have : NeZero p := ⟨hp.ne_zero⟩
  exact Nilspace.isHomogeneous_of_isHomogeneous_factor fun s =>
    Nilspace.isHomogeneous_of_isStep hp s (N.factor s) (Nilspace.factor_isStep s) ((hw s).factor s)

end B0058
