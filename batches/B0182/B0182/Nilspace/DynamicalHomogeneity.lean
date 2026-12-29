module

public import B0182.Nilspace.DynamicalCubes
public import B0182.Correspondence.Evaluation
public import B0058.Homogeneity.Main

@[expose] public section

namespace B0182

open B0058 B0058.Nilspace

variable {Γ Z : Type*} [AddCommGroup Γ] [AddAction Γ Z] [TopologicalSpace Z]
  {N : Nilspace Z} {p n : ℕ}

def linearCombinationMod (hp : ∀ γ : Γ, p • γ = 0) (h : Fin n → Γ) :
    (Fin n → ZMod p) →+ Γ where
  toFun v := ∑ i, zmodSMulHom hp (h i) (v i)
  map_zero' := by simp
  map_add' x y := by simp [Finset.sum_add_distrib]

theorem linearCombinationMod_vertex [NeZero p] (hp : ∀ γ : Γ, p • γ = 0) (h : Fin n → Γ)
    (v : Fin n → Fin 2) :
    linearCombinationMod hp h (fun i => ((v i : ℕ) : ZMod p)) =
      ∑ i, ((v i : ℕ) : ℤ) • h i := by
  change ∑ i, zmodSMulHom hp (h i) ((v i : ℕ) : ZMod p) = _
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Int.cast_natCast, zmodSMulHom, ZMod.lift_coe]
  simp

theorem isClosed_setOf_isPolynomialMap {G : Type*} [AddCommGroup G] (hc : HasClosedCubes N) :
    IsClosed {f : G → Z | N.IsPolynomialMap f} := by
  simp only [IsPolynomialMap, Set.ofPred_forall]
  refine isClosed_iInter fun m => isClosed_iInter fun x => isClosed_iInter fun h => ?_
  exact (hc m).preimage (show Continuous fun f : G → Z => fun v => f (parallelepiped x h v)
    from continuous_pi fun v => continuous_apply _)

theorem isWeaklyHomogeneous_of_dynamicalCubes [CompactSpace Z] [T2Space Z] [NeZero p]
    (hp : ∀ γ : Γ, p • γ = 0) (he : ∀ m, N.cube m = dynamicalCubes Γ m) :
    N.IsWeaklyHomogeneous p := by
  intro n c hc
  let V : ((Fin n → ZMod p) → Z) → (Fin n → Fin 2) → Z :=
    fun f v => f fun i => ((v i : ℕ) : ZMod p)
  have hV : Continuous V := continuous_pi fun v => continuous_apply _
  have hclosed := ((isClosed_setOf_isPolynomialMap
    (hasClosedCubes_of_dynamicalCubes he)).isCompact.image hV).isClosed
  have hsub : orbitParallelepipeds Γ n ⊆ V '' {f | N.IsPolynomialMap f} := by
    rintro _ ⟨z, a, h, rfl⟩
    let L := linearCombinationMod hp h
    refine ⟨fun v => (a + L v) +ᵥ z, ?_, ?_⟩
    · intro m x g
      rw [he]
      refine subset_closure ⟨z, a + L x, fun i => L (g i), funext fun v => ?_⟩
      change (a + L (B0058.parallelepiped x g v)) +ᵥ z = _
      rw [parallelepiped_map]
      simp only [B0058.parallelepiped, add_assoc]
    · funext v
      simp only [V, L, linearCombinationMod_vertex, B0058.parallelepiped]
  rw [he] at hc
  obtain ⟨f, hf, ef⟩ := closure_minimal hsub hclosed hc
  exact ⟨f, isMorphism_degree_one_iff.2 hf, congrFun ef⟩

theorem isHomogeneous_of_dynamicalCubes [CompactSpace Z] [T2Space Z] (hp : p.Prime)
    (ht : ∀ γ : Γ, p • γ = 0) (he : ∀ m, N.cube m = dynamicalCubes Γ m) :
    N.IsHomogeneous p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  exact weaklyHomogeneousNilspaces p hp Z N (isWeaklyHomogeneous_of_dynamicalCubes ht he)

end B0182
