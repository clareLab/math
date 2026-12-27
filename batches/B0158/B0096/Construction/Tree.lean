module

public import B0096.FreeGroup.Length
public import B0096.GroupAction.Coordinate
public import B0096.SimplicialComplex.Basic
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

namespace B0096

noncomputable section

open Finsupp Pointwise

variable {r : ℕ} {V : Type} [MulAction (FreeGroup (Fin r)) V]

theorem exists_edgeLength_bound [DecidableEq V] (L : AbstractSimplicialComplex V)
    (hL : IsInvariant (FreeGroup (Fin r)) L)
    (hfree : ∀ (g : FreeGroup (Fin r)) (v : V), g • v = v → g = 1)
    (horb : Finite (MulAction.orbitRel.Quotient (FreeGroup (Fin r)) V))
    (hloc : ∀ v : V, {s | s ∈ L.faces ∧ v ∈ s}.Finite) :
    ∃ R : ℕ, ∀ s ∈ L.faces, ∀ u ∈ s, ∀ w ∈ s,
      ((orbitCoordinate (Γ := FreeGroup (Fin r)) u)⁻¹ * orbitCoordinate w).norm ≤ R := by
  let F : Set V := ⋃ o : MulAction.orbitRel.Quotient (FreeGroup (Fin r)) V,
    ⋃ s ∈ {s | s ∈ L.faces ∧ o.out ∈ s}, (↑s : Set V)
  have hF : F.Finite := Set.finite_iUnion fun o => (hloc o.out).biUnion fun s _ => s.finite_toSet
  refine ⟨hF.toFinset.sup fun w => (orbitCoordinate (Γ := FreeGroup (Fin r)) w).norm, ?_⟩
  intro s hs u hu w hw
  set γ := (orbitCoordinate (Γ := FreeGroup (Fin r)) u)⁻¹
  have hγu : γ • u = (Quotient.mk (MulAction.orbitRel (FreeGroup (Fin r)) V) u).out :=
    inv_orbitCoordinate_smul u
  have hmem : γ • w ∈ F := by
    refine Set.mem_iUnion.2 ⟨Quotient.mk _ u, Set.mem_iUnion₂.2 ⟨γ • s, ⟨hL γ s hs, ?_⟩, ?_⟩⟩
    · rw [← hγu]
      exact Finset.smul_mem_smul_finset hu
    · exact Finset.smul_mem_smul_finset hw
  have e : γ * orbitCoordinate (Γ := FreeGroup (Fin r)) w = orbitCoordinate (γ • w) :=
    (orbitCoordinate_smul hfree γ w).symm
  rw [e]
  exact Finset.le_sup (f := fun w => (orbitCoordinate (Γ := FreeGroup (Fin r)) w).norm)
    (hF.mem_toFinset.2 hmem)

def treeSet (R : ℕ) (s : Finset V) : Set (FreeGroup (Fin r)) :=
  {t | ∃ v ∈ s, t ∈ wordBall (orbitCoordinate v) R}

variable {R : ℕ}

theorem treeSet_mono {s s' : Finset V} (h : s ⊆ s') :
    (treeSet R s : Set (FreeGroup (Fin r))) ⊆ treeSet R s' :=
  fun _ ⟨v, hv, ht⟩ => ⟨v, h hv, ht⟩

theorem wordBall_subset_treeSet {s : Finset V} {v : V} (hv : v ∈ s) :
    wordBall (orbitCoordinate (Γ := FreeGroup (Fin r)) v) R ⊆ treeSet R s :=
  fun _ ht => ⟨v, hv, ht⟩

theorem orbitCoordinate_mem_treeSet {s : Finset V} {v : V} (hv : v ∈ s) :
    orbitCoordinate (Γ := FreeGroup (Fin r)) v ∈ treeSet R s :=
  wordBall_subset_treeSet hv (mem_wordBall_self _ R)

theorem treeSet_finite (s : Finset V) : (treeSet R s : Set (FreeGroup (Fin r))).Finite := by
  have e : treeSet R s = ⋃ v ∈ s, wordBall (orbitCoordinate (Γ := FreeGroup (Fin r)) v) R := by
    ext t
    simp [treeSet]
  rw [e]
  exact s.finite_toSet.biUnion fun v _ => wordBall_finite _ R

theorem mul_mem_treeSet_iff [DecidableEq V]
    (hfree : ∀ (g : FreeGroup (Fin r)) (v : V), g • v = v → g = 1)
    (γ t : FreeGroup (Fin r)) (s : Finset V) :
    γ * t ∈ treeSet R (γ • s) ↔ t ∈ treeSet R s := by
  constructor
  · rintro ⟨v, hv, ht⟩
    obtain ⟨w, hw, rfl⟩ := Finset.mem_smul_finset.1 hv
    rw [orbitCoordinate_smul hfree, mul_mem_wordBall_iff] at ht
    exact ⟨w, hw, ht⟩
  · rintro ⟨v, hv, ht⟩
    refine ⟨γ • v, Finset.smul_mem_smul_finset hv, ?_⟩
    rwa [orbitCoordinate_smul hfree, mul_mem_wordBall_iff]

theorem norm_le_of_mem_treeSet {L : AbstractSimplicialComplex V} {R₀ : ℕ}
    (hR₀ : ∀ s ∈ L.faces, ∀ u ∈ s, ∀ w ∈ s,
      ((orbitCoordinate (Γ := FreeGroup (Fin r)) u)⁻¹ * orbitCoordinate w).norm ≤ R₀)
    {s : Finset V} (hs : s ∈ L.faces) {t t' : FreeGroup (Fin r)} (ht : t ∈ treeSet R s)
    (ht' : t' ∈ treeSet R s) : (t⁻¹ * t').norm ≤ 2 * R + R₀ := by
  obtain ⟨v, hv, hvt⟩ := ht
  obtain ⟨v', hv', hvt'⟩ := ht'
  rw [mem_wordBall] at hvt hvt'
  have h1 := norm_inv_mul_le t (orbitCoordinate v) t'
  have h2 := norm_inv_mul_le (orbitCoordinate v) (orbitCoordinate v') t'
  have h3 := hR₀ s hs v hv v' hv'
  have h4 := norm_inv_mul_comm t (orbitCoordinate (Γ := FreeGroup (Fin r)) v)
  omega

theorem single_sub_mem_edgeSpan_treeSet (k : Type*) [CommRing k] {L : AbstractSimplicialComplex V}
    {R₀ : ℕ} (hR₀ : ∀ s ∈ L.faces, ∀ u ∈ s, ∀ w ∈ s,
      ((orbitCoordinate (Γ := FreeGroup (Fin r)) u)⁻¹ * orbitCoordinate w).norm ≤ R₀)
    (hR : R₀ ≤ R) {s : Finset V} (hs : s ∈ L.faces) {v₀ : V} (hv₀ : v₀ ∈ s) :
    ∀ t ∈ treeSet R s,
      single t 1 - single (orbitCoordinate (Γ := FreeGroup (Fin r)) v₀) 1 ∈
        edgeSpan k (treeSet R s) := by
  rintro t ⟨v, hv, ht⟩
  have h1 := single_sub_single_mem_edgeSpan k (wordBall_subset_treeSet (R := R) hv) ht
  have h2 := single_sub_single_mem_edgeSpan k (wordBall_subset_treeSet (R := R) hv₀)
    (show orbitCoordinate v ∈ wordBall (orbitCoordinate v₀) R from
      (hR₀ s hs v₀ hv₀ v hv).trans hR)
  have h := Submodule.add_mem _ h1 h2
  rwa [sub_add_sub_cancel] at h

theorem single_sub_mem_edgeSpan_univ (k : Type*) [CommRing k] (t : FreeGroup (Fin r)) :
    single t 1 - single 1 1 ∈ edgeSpan k (Set.univ : Set (FreeGroup (Fin r))) :=
  single_sub_single_mem_edgeSpan k (R := t.norm) (Set.subset_univ _)
    (by rw [mem_wordBall, inv_one, one_mul])

theorem finite_setOf_mem_treeSet {L : AbstractSimplicialComplex V}
    (horb : Finite (MulAction.orbitRel.Quotient (FreeGroup (Fin r)) V))
    (hloc : ∀ v : V, {s | s ∈ L.faces ∧ v ∈ s}.Finite) (t : FreeGroup (Fin r)) :
    {s | s ∈ L.faces ∧ t ∈ treeSet R s}.Finite := by
  let B : Set V := (fun p : FreeGroup (Fin r) ×
      MulAction.orbitRel.Quotient (FreeGroup (Fin r)) V => p.1 • p.2.out) ''
    (wordBall t R ×ˢ Set.univ)
  have hB : B.Finite := ((wordBall_finite t R).prod Set.finite_univ).image _
  refine (hB.biUnion fun v _ => hloc v).subset ?_
  rintro s ⟨hs, v, hv, hvt⟩
  refine Set.mem_iUnion₂.2 ⟨v, ⟨(orbitCoordinate v, Quotient.mk _ v), ⟨?_, Set.mem_univ _⟩,
    orbitCoordinate_smul_out v⟩, hs, hv⟩
  rw [mem_wordBall, norm_inv_mul_comm]
  exact hvt

end

end B0096
