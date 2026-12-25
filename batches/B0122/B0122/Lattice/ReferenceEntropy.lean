module

public import B0122.Lattice.BranchOverlap
public import B0122.States.MarginalSquare
public import B0122.Entropy.A1Defect

@[expose] public section

namespace B0122

open B0077 hiding ampliation Configuration
open Matrix

variable {L N : ℕ}

def cutBonds (L N : ℕ) (X : Finset Site) : Finset (Qubit (2 * N) (box L)) :=
  Finset.univ.filter fun x =>
    IsBondQubit L N x ∧ lowerBond L x.1.1 ∧ (x.1.1 ∈ X ↔ pairedSite L x.1.1 ∉ X)

section Bell

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {q₁ q₂ : ι}

omit [Fintype ι] [DecidableEq ι] in
theorem bellVector_comm (q₁ q₂ : ι) : bellVector q₁ q₂ = bellVector q₂ q₁ := by
  funext c
  simp only [bellVector, eq_comm]

theorem eigen_bellVector_of_mem (hq : q₁ ≠ q₂) (hι : ∀ i, i = q₁ ∨ i = q₂) {S : Finset ι}
    (h₁ : q₁ ∈ S) (h₂ : q₂ ∈ S) :
    operatorExtension S (qubitState (bellVector q₁ q₂) S) *ᵥ bellVector q₁ q₂ =
      ((1 : ℝ) : ℂ) • bellVector q₁ q₂ := by
  have e := operatorExtension_qubitState_of_forall_mem (bellVector q₁ q₂) (S := S)
    (fun i => by rcases hι i with rfl | rfl <;> assumption)
  rwa [sum_norm_sq_bellVector hq hι] at e

theorem eigen_bellVector_of_notMem (hq : q₁ ≠ q₂) (hι : ∀ i, i = q₁ ∨ i = q₂) {S : Finset ι}
    (h₁ : q₁ ∉ S) (h₂ : q₂ ∉ S) :
    operatorExtension S (qubitState (bellVector q₁ q₂) S) *ᵥ bellVector q₁ q₂ =
      ((1 : ℝ) : ℂ) • bellVector q₁ q₂ := by
  have e := operatorExtension_qubitState_of_forall_notMem (bellVector q₁ q₂) (S := S)
    (fun i => by rcases hι i with rfl | rfl <;> assumption)
  rwa [sum_norm_sq_bellVector hq hι] at e

theorem eigen_bellVector_of_notMem_mem (hq : q₁ ≠ q₂) (hι : ∀ i, i = q₁ ∨ i = q₂)
    {S : Finset ι} (h₁ : q₁ ∉ S) (h₂ : q₂ ∈ S) :
    operatorExtension S (qubitState (bellVector q₁ q₂) S) *ᵥ bellVector q₁ q₂ =
      ((1 / 2 : ℝ) : ℂ) • bellVector q₁ q₂ := by
  have e := operatorExtension_qubitState_bellVector hq.symm (fun i => (hι i).symm) h₂ h₁
  rwa [← bellVector_comm] at e

end Bell

theorem eigen_of_basisVector {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → Fin 2)
    (S : Finset ι) :
    operatorExtension S (qubitState (basisVector p) S) *ᵥ basisVector p =
      ((1 : ℝ) : ℂ) • basisVector p := by
  rw [operatorExtension_qubitState_basisVector, Complex.ofReal_one, one_smul]

theorem blockFactor_reference_of_site {x : Qubit (2 * N) (box L)} (hd : IsSiteQubit L N x) :
    blockFactor (blockMap L N) (latticeFactor L N (lowerBond L) (fun _ => 0) (basisVector 0)) x =
      basisVector 0 := by
  funext d
  simp only [blockFactor]
  rw [latticeFactor_of_site _ _ _ hd]
  have key : (fun m => blockFill (blockMap L N) x d (copyEquiv hd m).1) =
      fun m => d (copyEquiv hd m) := by
    funext m
    simp [blockFill, (copyEquiv hd m).2]
  rw [key]
  unfold basisVector
  refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
  · funext i
    obtain ⟨m, rfl⟩ := (copyEquiv hd).surjective i
    exact congrFun h m
  · subst h
    rfl

theorem qubitState_blockFactor_reference_mul_self (X : Finset Site)
    (x : Qubit (2 * N) (box L)) :
    qubitState (blockFactor (blockMap L N)
        (latticeFactor L N (lowerBond L) (fun _ => 0) (basisVector 0)) x)
        (blockSet (blockMap L N) (qubitsOn (2 * N) (box L) X) x) *
      qubitState (blockFactor (blockMap L N)
        (latticeFactor L N (lowerBond L) (fun _ => 0) (basisVector 0)) x)
        (blockSet (blockMap L N) (qubitsOn (2 * N) (box L) X) x) =
      (((if x ∈ cutBonds L N X then 1 / 2 else 1 : ℝ)) : ℂ) •
        qubitState (blockFactor (blockMap L N)
          (latticeFactor L N (lowerBond L) (fun _ => 0) (basisVector 0)) x)
          (blockSet (blockMap L N) (qubitsOn (2 * N) (box L) X) x) := by
  apply qubitState_mul_self_of_eigen
  by_cases hb : IsBondQubit L N x ∧ lowerBond L x.1.1
  · rw [blockFactor_latticeFactor_of_bond _ _ _ hb]
    have h1 : (⟨x, blockMap_self_of_isBondQubit hb.1⟩ : {q // blockMap L N q = x}) ∈
        blockSet (blockMap L N) (qubitsOn (2 * N) (box L) X) x ↔ x.1.1 ∈ X := by
      simp [blockSet, qubitsOn]
    have h2 : (⟨pairedQubit x hb.1, blockMap_pairedQubit hb.1⟩ : {q // blockMap L N q = x}) ∈
        blockSet (blockMap L N) (qubitsOn (2 * N) (box L) X) x ↔ pairedSite L x.1.1 ∈ X := by
      simp [blockSet, qubitsOn, pairedQubit]
    have hcut : x ∈ cutBonds L N X ↔ (x.1.1 ∈ X ↔ pairedSite L x.1.1 ∉ X) := by
      simp [cutBonds, hb.1, hb.2]
    by_cases hx : x.1.1 ∈ X <;> by_cases hp : pairedSite L x.1.1 ∈ X
    · rw [ite_eq_right (fun h : x ∈ cutBonds L N X => (hcut.1 h).1 hx hp)]
      exact eigen_bellVector_of_mem (bond_ne hb.1) (bond_cover hb.1) (h1.2 hx) (h2.2 hp)
    · rw [ite_eq_left (hcut.2 ⟨fun _ => hp, fun _ => hx⟩)]
      exact operatorExtension_qubitState_bellVector (bond_ne hb.1) (bond_cover hb.1)
        (h1.2 hx) (fun h => hp (h2.1 h))
    · rw [ite_eq_left (hcut.2 ⟨fun h => absurd h hx, fun h => absurd hp h⟩)]
      exact eigen_bellVector_of_notMem_mem (bond_ne hb.1) (bond_cover hb.1)
        (fun h => hx (h1.1 h)) (h2.2 hp)
    · rw [ite_eq_right (fun h : x ∈ cutBonds L N X => hx ((hcut.1 h).2 hp))]
      exact eigen_bellVector_of_notMem (bond_ne hb.1) (bond_cover hb.1)
        (fun h => hx (h1.1 h)) (fun h => hp (h2.1 h))
  · have hcut : x ∉ cutBonds L N X := by
      simp only [cutBonds, Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun h => hb ⟨h.1, h.2.1⟩
    rw [ite_eq_right hcut]
    by_cases hd : IsSiteQubit L N x
    · rw [blockFactor_reference_of_site hd]
      exact eigen_of_basisVector _ _
    · rw [blockFactor_latticeFactor_of_basis _ _ _ hb hd]
      exact eigen_of_basisVector _ _

theorem referenceVector_eq_blockProduct :
    referenceVector L N = blockProduct (blockMap L N)
      (blockFactor (blockMap L N) (latticeFactor L N (lowerBond L) (fun _ => 0) (basisVector 0))) :=
  (blockProduct_blockFactor (dependsOnBlocks_latticeFactor _ _ _)).symm

theorem prod_ite_cutBonds (X : Finset Site) :
    ∏ x : Qubit (2 * N) (box L), (if x ∈ cutBonds L N X then (1 / 2 : ℝ) else 1) =
      (1 / 2 : ℝ) ^ (cutBonds L N X).card := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
    Finset.filter_mem_eq_inter, Finset.univ_inter]

theorem siteReducedState_referenceVector_mul_self (X : Finset Site) :
    siteReducedState (referenceVector L N) X * siteReducedState (referenceVector L N) X =
      (((1 / 2 : ℝ) ^ (cutBonds L N X).card : ℝ) : ℂ) •
        siteReducedState (referenceVector L N) X := by
  have h := qubitState_blockProduct_mul_self (blockMap L N) (qubitsOn (2 * N) (box L) X)
    (blockFactor (blockMap L N) (latticeFactor L N (lowerBond L) (fun _ => 0) (basisVector 0)))
    _ (qubitState_blockFactor_reference_mul_self X)
  rw [← referenceVector_eq_blockProduct, prod_ite_cutBonds] at h
  exact h

theorem siteEntropy_referenceVector (X : Finset Site) :
    siteEntropy (referenceVector L N) X = (cutBonds L N X).card := by
  unfold siteEntropy
  rw [vonNeumannEntropy_of_mul_self_eq (isHermitian_qubitState _ _)
    (pow_pos (by norm_num) _) (siteReducedState_referenceVector_mul_self X)
    ((trace_reducedState _ _).trans star_dotProduct_referenceVector)]
  rw [Real.log_pow, one_div, Real.log_inv]
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp

end B0122
