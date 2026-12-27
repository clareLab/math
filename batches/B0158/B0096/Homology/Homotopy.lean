module

public import B0096.Homology.Basic

@[expose] public section

namespace B0096

noncomputable section

open Module

variable {k : Type*} [Field k] {C C' : ℕ → Type*} [∀ n, AddCommGroup (C n)]
  [∀ n, Module k (C n)] [∀ n, AddCommGroup (C' n)] [∀ n, Module k (C' n)]
  {d : ∀ n, C (n + 1) →ₗ[k] C n} {d' : ∀ n, C' (n + 1) →ₗ[k] C' n}

def IsChainHomotopy (d : ∀ n, C (n + 1) →ₗ[k] C n) (d' : ∀ n, C' (n + 1) →ₗ[k] C' n)
    (F G : ∀ n, C n →ₗ[k] C' n) (D : ∀ n, C n →ₗ[k] C' (n + 1)) : Prop :=
  (∀ x : C 0, F 0 x - G 0 x = d' 0 (D 0 x)) ∧
    ∀ n (x : C (n + 1)), F (n + 1) x - G (n + 1) x = d' (n + 1) (D (n + 1) x) + D n (d n x)

theorem IsChainMap.range_le_comap {κ : ∀ n, C n →ₗ[k] C' n} (hκ : IsChainMap d d' κ) (n : ℕ) :
    LinearMap.range (d n) ≤ (LinearMap.range (d' n)).comap (κ n) := by
  rintro _ ⟨y, rfl⟩
  exact ⟨κ (n + 1) y, (hκ.apply n y).symm⟩

def IsChainMap.homologyMap {κ : ∀ n, C n →ₗ[k] C' n} (hκ : IsChainMap d d' κ) (n : ℕ) :
    (cycles d n).map (LinearMap.range (d n)).mkQ →ₗ[k]
      (cycles d' n).map (LinearMap.range (d' n)).mkQ :=
  ((LinearMap.range (d n)).mapQ (LinearMap.range (d' n)) (κ n) (hκ.range_le_comap n)).restrict
    (by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨κ n z, hκ.mem_cycles hz, rfl⟩)

theorem IsChainMap.homologyMap_mk {κ : ∀ n, C n →ₗ[k] C' n} (hκ : IsChainMap d d' κ) (n : ℕ)
    {z : C n} (hz : z ∈ cycles d n) :
    (hκ.homologyMap n ⟨(LinearMap.range (d n)).mkQ z, z, hz, rfl⟩ : C' n ⧸ _) =
      (LinearMap.range (d' n)).mkQ (κ n z) :=
  rfl

theorem homologyMap_comp_eq_id {κ : ∀ n, C n →ₗ[k] C' n} {μ : ∀ n, C' n →ₗ[k] C n}
    (hκ : IsChainMap d d' κ) (hμ : IsChainMap d' d μ) {D : ∀ n, C n →ₗ[k] C (n + 1)}
    (hD : IsChainHomotopy d d (fun n => (μ n).comp (κ n)) (fun _ => LinearMap.id) D) (n : ℕ) :
    (hμ.homologyMap n).comp (hκ.homologyMap n) = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨_, z, hz, rfl⟩ := x
  apply Subtype.ext
  change (LinearMap.range (d n)).mkQ (μ n (κ n z)) = (LinearMap.range (d n)).mkQ z
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  cases n with
  | zero => exact ⟨D 0 z, (hD.1 z).symm⟩
  | succ m =>
    have h := hD.2 m z
    have hz' : d m z = 0 := hz
    rw [hz', map_zero, add_zero] at h
    exact ⟨D (m + 1) z, h.symm⟩

theorem betti_eq_of_homotopyEquiv {κ : ∀ n, C n →ₗ[k] C' n} {μ : ∀ n, C' n →ₗ[k] C n}
    (hκ : IsChainMap d d' κ) (hμ : IsChainMap d' d μ) {D : ∀ n, C n →ₗ[k] C (n + 1)}
    {D' : ∀ n, C' n →ₗ[k] C' (n + 1)}
    (hD : IsChainHomotopy d d (fun n => (μ n).comp (κ n)) (fun _ => LinearMap.id) D)
    (hD' : IsChainHomotopy d' d' (fun n => (κ n).comp (μ n)) (fun _ => LinearMap.id) D')
    (n : ℕ) : betti d n = betti d' n :=
  (LinearEquiv.ofLinearMap (hκ.homologyMap n) (hμ.homologyMap n)
    (homologyMap_comp_eq_id hμ hκ hD' n) (homologyMap_comp_eq_id hκ hμ hD n)).finrank_eq

theorem betti_eq_of_linearEquiv (e : ∀ n, C n ≃ₗ[k] C' n)
    (he : ∀ n (x : C (n + 1)), e n (d n x) = d' n (e (n + 1) x)) (n : ℕ) :
    betti d n = betti d' n := by
  have hκ : IsChainMap d d' fun n => (e n).toLinearMap := fun n =>
    LinearMap.ext fun x => he n x
  have hμ : IsChainMap d' d fun n => (e n).symm.toLinearMap := fun n =>
    LinearMap.ext fun y => by
      have h := he n ((e (n + 1)).symm y)
      rw [LinearEquiv.apply_symm_apply] at h
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, ← h,
        LinearEquiv.symm_apply_apply]
  refine betti_eq_of_homotopyEquiv hκ hμ (D := 0) (D' := 0) ⟨fun x => ?_, fun m x => ?_⟩
    ⟨fun x => ?_, fun m x => ?_⟩ n <;> simp

end

end B0096
