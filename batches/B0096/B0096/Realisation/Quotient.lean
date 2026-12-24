module

public import B0096.Realisation.Cover
public import B0096.Realisation.Equations
public import Lueck.Definitions.Approximation

@[expose] public section

namespace B0096

noncomputable section

open Finsupp Module Lueck

attribute [local instance] coverAction

namespace System

open Vertex

variable {S : Type} [Finite S] [DecidableEq S] {A : System S} {Γ : Type} [Group Γ]
  [DecidableEq Γ] {ψ : FreeGroup S →* Γ} (N : Subgroup Γ) [N.Normal]

omit [Finite S] [DecidableEq S] [DecidableEq Γ] in
theorem periodicHeight_smul : ∀ (g : Γ) (x : Γ × A.Vertex),
    A.periodicHeight (g • x) = A.periodicHeight x := fun _ _ => rfl

instance periodicAction (n : ℕ) :
    MulAction Γ (heightSet (A.periodicComplex ψ) (periodicHeight (A := A) (Γ := Γ)) n) :=
  heightAction _ (isInvariant_periodicComplex A ψ) periodicHeight_smul n

omit [DecidableEq S] in
theorem quotientMap_smul {n : ℕ} {g : Γ} (hg : g ∈ N)
    (σ : heightSet (A.periodicComplex ψ) (periodicHeight (A := A) (Γ := Γ)) n) :
    quotientMap A ψ N (g • σ) =
      quotientMap A ψ N σ := by
  refine Subtype.ext (funext fun j => Prod.ext ?_ rfl)
  change ((g * (σ.1 j).1 : Γ) : Γ ⧸ N) = ((σ.1 j).1 : Γ ⧸ N)
  rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff g).2 hg, one_mul]

omit [DecidableEq S] in
theorem quotientMap_injective {n : ℕ}
    {σ τ : heightSet (A.periodicComplex ψ) (periodicHeight (A := A) (Γ := Γ)) n}
    (h : quotientMap A ψ N σ = quotientMap A ψ N τ) :
    ∃ g ∈ N, g • σ = τ := by
  have hj (j : Fin (n + 1)) : ((σ.1 j).1 : Γ ⧸ N) = (τ.1 j).1 ∧ (σ.1 j).2 = (τ.1 j).2 :=
    Prod.ext_iff.1 (congrFun (congrArg Subtype.val h) j)
  obtain ⟨s, hs, les⟩ := σ.2.2
  obtain ⟨t, ht, let'⟩ := τ.2.2
  have h0 := QuotientGroup.eq.1 (hj 0).1
  refine ⟨(τ.1 0).1 * (σ.1 0).1⁻¹, ?_, Subtype.ext (funext fun j => Prod.ext ?_ (hj j).2)⟩
  · have := (inferInstance : N.Normal).conj_mem _ h0 (σ.1 0).1
    simpa [mul_assoc] using this
  · change (τ.1 0).1 * (σ.1 0).1⁻¹ * (σ.1 j).1 = (τ.1 j).1
    rw [← sheet_eq hs (les ⟨0, rfl⟩) (les ⟨j, rfl⟩), ← sheet_eq ht (let' ⟨0, rfl⟩) (let' ⟨j, rfl⟩),
      (hj 0).2, (hj j).2]
    group

omit [DecidableEq S] [DecidableEq Γ] in
theorem quotientMap_surjective {n : ℕ} (τ : A.coverSet ((QuotientGroup.mk' N).comp ψ) n) :
    ∃ σ, quotientMap A ψ N σ = τ := by
  obtain ⟨q, σ, rfl⟩ := Cocycle.exists_lift _ τ
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨(A.labels.map ψ).lift a σ, Subtype.ext (funext fun j => ?_)⟩
  simp [quotientMap, Cocycle.lift_apply]

def orbitEquiv (n : ℕ) :
    MulAction.orbitRel.Quotient N
      (heightSet (A.periodicComplex ψ) (periodicHeight (A := A) (Γ := Γ)) n) ≃
      A.coverSet ((QuotientGroup.mk' N).comp ψ) n := by
  refine Equiv.ofBijective (Quotient.lift (quotientMap A ψ N) fun σ τ h => ?_) ⟨fun x y h => ?_, ?_⟩
  · obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.1 h
    exact quotientMap_smul N g.2 τ
  · induction x using Quotient.inductionOn with
    | h σ =>
    induction y using Quotient.inductionOn with
    | h τ =>
    obtain ⟨g, hg, e⟩ := quotientMap_injective N h
    refine Eq.symm (Quotient.sound (MulAction.orbitRel_apply.2 (MulAction.mem_orbit_iff.2
      ⟨⟨g, hg⟩, ?_⟩)))
    exact e
  · intro τ
    obtain ⟨σ, hσ⟩ := quotientMap_surjective N τ
    exact ⟨Quotient.mk _ σ, hσ⟩

omit [DecidableEq S] in
theorem quotientBetti_periodicComplex (k : Type) [Field k] (n : ℕ) :
    quotientBetti k (A.periodicComplex ψ) N n =
      betti (C := fun n => A.coverSet ((QuotientGroup.mk' N).comp ψ) n →₀ k)
        (orderedBoundary (A.isFaceClosed_coverSet _)) n := by
  let := fun n => orderedAction (Γ := Γ) (isInvariant_periodicComplex A ψ) n
  let := faceAction (Γ := Γ) (isInvariant_periodicComplex A ψ)
  rw [quotientBetti_eq_betti_height k (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => rfl)
    (free_periodicComplex A) (fun s hs => injOn_periodicHeight A ψ hs) N n]
  refine betti_eq_of_linearEquiv (fun n => Finsupp.domLCongr (R := k) (orbitEquiv N n))
    (fun m x => ?_) n
  have hequiv : ∀ m, IsEquivariant (H := Γ) (orderedBoundary (k := k)
      (isFaceClosed_heightSet (A.periodicComplex ψ) (periodicHeight (A := A) (Γ := Γ))) m) :=
    fun m => isEquivariant_orderedBoundary _ (fun _ _ _ _ => rfl) m
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add v w hv hw => simp only [map_add, hv, hw]
  | single σ c =>
    induction σ using Quotient.inductionOn with
    | h a =>
    have e1 : (single (Quotient.mk _ a) c :
        MulAction.orbitRel.Quotient N (heightSet (A.periodicComplex ψ) A.periodicHeight (m + 1))
          →₀ k) = orbitProjection N (single a c) := (orbitProjection_single N a c).symm
    rw [e1, descend_orbitProjection N (hequiv m), orderedBoundary_single, map_smul, map_smul,
      map_sum, map_sum, orbitProjection_single, Finsupp.domLCongr_single, orderedBoundary_single]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, orbitProjection_single, Finsupp.domLCongr_single]
    rfl

end System

section Realisation

variable {p : ℕ} [Fact p.Prime] {r a b : ℕ}

theorem exists_realisation [Nonempty (Fin b)]
    (M : Matrix (Fin a) (Fin b) (MonoidAlgebra (ZMod p) (FreeGroup (Fin r)))) :
    ∃ (V : Type) (_ : DecidableEq V) (_ : MulAction (FreeGroup (Fin r)) V)
      (L : AbstractSimplicialComplex V) (_ : IsInvariant (FreeGroup (Fin r)) L),
      (∀ (g : FreeGroup (Fin r)) (v : V), g • v = v → g = 1) ∧
      Finite (MulAction.orbitRel.Quotient (FreeGroup (Fin r)) V) ∧
      (∀ v : V, {s | s ∈ L.faces ∧ v ∈ s}.Finite) ∧
      IsGreatest (Finset.card '' L.faces) (3 + 1) ∧
      ∃ χ : ℤ, ∀ (N : Subgroup (FreeGroup (Fin r))) [N.Normal] [N.FiniteIndex],
        quotientBetti (ZMod p) L N 3 = nullity M N ∧
        (quotientBetti (ZMod p) L N 2 : ℤ) = nullity M N + χ * N.index := by
  classical
  let A := MatrixSystem.system M
  have : Nonempty A.Equation := ⟨⟨Classical.arbitrary (Fin b), 0⟩⟩
  obtain ⟨χ, hχ⟩ := System.exists_betti_two A (ZMod p)
  refine ⟨FreeGroup (Fin r) × A.Vertex, inferInstance, coverAction _ _,
    A.periodicComplex (MatrixSystem.letterHom M), System.isInvariant_periodicComplex _ _,
    System.free_periodicComplex A, System.finite_orbits_periodicComplex A,
    System.locallyFinite_periodicComplex A _, System.isGreatest_card_periodicComplex A _, χ,
    fun N _ _ => ?_⟩
  have := Fintype.ofFinite (FreeGroup (Fin r) ⧸ N)
  have h3 := System.quotientBetti_periodicComplex (A := A) (ψ := MatrixSystem.letterHom M) N
    (ZMod p) 3
  have h2 := System.quotientBetti_periodicComplex (A := A) (ψ := MatrixSystem.letterHom M) N
    (ZMod p) 2
  have hnull := MatrixSystem.finrank_cyclesOf (M := M) N
  refine ⟨?_, ?_⟩
  · rw [h3, System.betti_three]
    exact hnull
  · rw [h2, hχ, ← Subgroup.index]
    exact congrArg (· + χ * (N.index : ℤ)) (congrArg Nat.cast hnull)

end Realisation

end

end B0096
