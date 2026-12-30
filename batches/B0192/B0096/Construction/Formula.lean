module

public import B0096.Construction.Induction
public import B0096.Construction.Comparison

@[expose] public section

namespace B0096

noncomputable section

open Finsupp PrecubicalSet Pointwise

theorem compLeft_piSingle {k : Type*} [Field k] {I M N : Type*} [DecidableEq I] [AddCommGroup M]
    [Module k M] [AddCommGroup N] [Module k N] (f : M →ₗ[k] N) (i : I) (x : M) :
    f.compLeft I (Pi.single i x : I → M) = (Pi.single i (f x) : I → N) := by
  funext j
  change f ((Pi.single i x : I → M) j) = (Pi.single i (f x) : I → N) j
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

theorem betti_shift {k : Type*} [Field k] {C : ℕ → Type*} [∀ n, AddCommGroup (C n)]
    [∀ n, Module k (C n)] (d : ∀ n, C (n + 1) →ₗ[k] C n) (m : ℕ) :
    betti (C := fun n => C (n + 1)) (fun n => d (n + 1)) (m + 1) = betti d (m + 2) := by
  unfold betti
  rw [cycles_succ, cycles_succ]

variable {r : ℕ} {V : Type} [DecidableEq V] [MulAction (FreeGroup (Fin r)) V]
  {L : AbstractSimplicialComplex V}

local notation "𝒴" => salvettiComplex (subdivisionGraph L) (subdivisionGraph_adj_iff L)

variable (hL : IsInvariant (FreeGroup (Fin r)) L) {Γ' : Subgroup (FreeGroup (Fin r))}
  (Λ : Subgroup (SemidirectGroup hL Γ')) [hLf : Fact (IsInvariant (FreeGroup (Fin r)) L)]
  [Λ.Normal] (k : Type) [Field k]

omit hLf in
theorem isEquivariant_chainBoundary [Fact (IsInvariant (FreeGroup (Fin r)) L)] (n : ℕ) :
    IsEquivariant (H := FreeGroup (Fin r))
      (orderedBoundary (k := k) (isFaceClosed_chainSet L) n) :=
  isEquivariant_orderedBoundary (isFaceClosed_chainSet L) (fun _ _ _ _ => rfl) n

theorem inducedLinearEquiv_boundary [Finite (MulAction.orbitRel.Quotient Λ ((𝒴).cube 0))]
    [∀ n, Finite (MulAction.orbitRel.Quotient (chainSubgroup hL Λ) (chainSet L n))] (n : ℕ)
    (v : MulAction.orbitRel.Quotient Λ ((𝒴).cube (n + 2)) →₀ k) :
    inducedLinearEquiv hL Λ n k (descend Λ (faceBoundary k 𝒴 false (n + 1)) v) =
      (descend (chainSubgroup hL Λ) (orderedBoundary (k := k) (isFaceClosed_chainSet L) n)).compLeft
        _ (inducedLinearEquiv hL Λ (n + 1) k v) := by
  classical
  have key : ∀ y, inducedLinearEquiv hL Λ n k
      (descend Λ (faceBoundary k 𝒴 false (n + 1)) (single y 1)) =
      (descend (chainSubgroup hL Λ) (orderedBoundary (k := k) (isFaceClosed_chainSet L) n)).compLeft
        _ (inducedLinearEquiv hL Λ (n + 1) k (single y 1)) := by
    intro y
    obtain ⟨⟨o, c⟩, rfl⟩ := (inducedEquiv hL Λ (n + 1)).surjective y
    rw [inducedLinearEquiv_single, compLeft_piSingle, descend_single (chainSubgroup hL Λ),
      orderedBoundary_single, one_smul, map_sum]
    change inducedLinearEquiv hL Λ n k (descend Λ (faceBoundary k 𝒴 false (n + 1))
      (single (Quotient.mk _ (pairCube o.out.1.1 c.out)) 1)) = _
    rw [← orbitProjection_single, descend_orbitProjection Λ (isEquivariant_faceBoundary k hL Γ' _),
      faceBoundary_single, map_sum, map_sum]
    funext o'
    simp only [map_smul, orbitProjection_single, inducedEquiv_face, inducedLinearEquiv_single,
      Finset.sum_apply, Pi.smul_apply]
    by_cases h : o' = o
    · subst h
      simp
    · simp [h]
  have e : (inducedLinearEquiv hL Λ n k).toLinearMap.comp
      (descend Λ (faceBoundary k 𝒴 false (n + 1))) =
      ((descend (chainSubgroup hL Λ)
        (orderedBoundary (k := k) (isFaceClosed_chainSet L) n)).compLeft _).comp
        (inducedLinearEquiv hL Λ (n + 1) k).toLinearMap :=
    Finsupp.lhom_ext fun y c => by
      rw [show single y c = c • single y 1 from (smul_single_one _ _).symm]
      simp only [LinearMap.comp_apply, map_smul, LinearEquiv.coe_coe, key]
  exact DFunLike.congr_fun e v

theorem betti_faceBoundary_descend [Finite (MulAction.orbitRel.Quotient Λ ((𝒴).cube 0))]
    [∀ n, Finite (MulAction.orbitRel.Quotient (chainSubgroup hL Λ) (chainSet L n))] (m : ℕ) :
    betti (C := fun n => MulAction.orbitRel.Quotient Λ ((𝒴).cube n) →₀ k)
        (fun n => descend Λ (faceBoundary k 𝒴 false n)) (m + 2) =
      Nat.card (MulAction.orbitRel.Quotient Λ ((𝒴).cube 0)) *
        betti (C := fun n => MulAction.orbitRel.Quotient (chainSubgroup hL Λ) (chainSet L n) →₀ k)
          (fun n => descend (chainSubgroup hL Λ)
            (orderedBoundary (k := k) (isFaceClosed_chainSet L) n)) (m + 1) := by
  have := Fintype.ofFinite (MulAction.orbitRel.Quotient Λ ((𝒴).cube 0))
  rw [Nat.card_eq_fintype_card, ← betti_shift]
  refine (betti_eq_of_linearEquiv
    (C := fun n => MulAction.orbitRel.Quotient Λ ((𝒴).cube (n + 1)) →₀ k)
    (fun n => inducedLinearEquiv hL Λ n k)
    (fun n x => inducedLinearEquiv_boundary hL Λ k n x) (m + 1)).trans ?_
  exact betti_compLeft (MulAction.orbitRel.Quotient Λ ((𝒴).cube 0))
    (C := fun n => MulAction.orbitRel.Quotient (chainSubgroup hL Λ) (chainSet L n) →₀ k)
    (isComplex_descend (chainSubgroup hL Λ) (fun n => isEquivariant_chainBoundary k n)
      (isComplex_orderedBoundary (isFaceClosed_chainSet L))) (m + 1)

end

end B0096
