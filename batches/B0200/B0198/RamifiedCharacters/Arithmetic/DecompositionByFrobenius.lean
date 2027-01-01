module

public import B0198.RamifiedCharacters.Arithmetic.ResidueFrobenius
import B0198.RamifiedCharacters.Algebra.ProcyclicLifting
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Topology.LocallyConstant.Basic

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField
open scoped Pointwise

variable {F L : Type} [Field F] [Field L] [Algebra F L] [IsAlgClosure F L]

theorem integral_orbit_closed (x : 𝓞 L) (S : Set (𝓞 L)) :
    IsClosed {g : Gal(L/F) | g • x ∈ S} := by
  have h : IsLocallyConstant (fun g : Gal(L/F) => g • x) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    have cont : Continuous (fun t : Gal(L/F) => g⁻¹ * t) := continuous_const.mul continuous_id
    have mem : g⁻¹ * g ∈ MulAction.stabilizer Gal(L/F) x.val := by
      rw [inv_mul_cancel]
      exact Subgroup.one_mem _
    filter_upwards [cont.continuousAt.preimage_mem_nhds
      ((stabilizer_isOpen_of_isIntegral x.val).mem_nhds mem)] with t ht
    have e : (g⁻¹ * t) • x = x := RingOfIntegers.ext (MulAction.mem_stabilizer_iff.mp ht)
    rw [mul_smul] at e
    exact inv_smul_eq_iff.mp e
  exact isOpen_compl_iff.mp (h Sᶜ)

theorem decomposition_closed (P : Ideal (𝓞 L)) :
    IsClosed (MulAction.stabilizer Gal(L/F) P : Set Gal(L/F)) := by
  have eq : (MulAction.stabilizer Gal(L/F) P : Set Gal(L/F)) =
      ⋂ x : 𝓞 L, {g : Gal(L/F) | g⁻¹ • x ∈ P ↔ x ∈ P} := by
    ext g
    rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, Set.mem_iInter, SetLike.ext_iff]
    exact forall_congr' fun x => by rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]; rfl
  rw [eq]
  exact isClosed_iInter fun x =>
    (integral_orbit_closed (F := F) x {y | y ∈ P ↔ x ∈ P}).preimage continuous_inv

theorem decomposition_by_frobenius : Statements.DecompositionByFrobenius := by
  classical
  intro F L _ _ _ _ _ p P prime lies φ act g
  constructor
  · intro hg
    let C (s : Finset (𝓞 L)) := (procyclicSubgroup φ : Set Gal(L/F)) ∩
      ⋂ x ∈ s, {t : Gal(L/F) | g • x - t • x ∈ P}
    have cl (s) : IsClosed (C s) := by
      refine IsClosed.inter (by rw [procyclic_closure]; exact isClosed_closure)
        (isClosed_iInter fun x => isClosed_iInter fun _ => ?_)
      exact integral_orbit_closed x {y | g • x - y ∈ P}
    have dec : Antitone C := fun _ _ h _ a =>
      ⟨a.1, Set.mem_iInter₂.mpr fun x hx => Set.mem_iInter₂.mp a.2 x (h hx)⟩
    have ne (s) : (C s).Nonempty := by
      obtain ⟨k, hk⟩ := finite_frobenius_approximation prime lies hg act s
      refine ⟨φ ^ k, ?_, Set.mem_iInter₂.mpr hk⟩
      rw [procyclic_closure]
      exact subset_closure ⟨k, rfl⟩
    obtain ⟨t, h⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      C (fun s t => ⟨s ∪ t, dec Finset.subset_union_left, dec Finset.subset_union_right⟩)
      ne (fun i => (cl i).isCompact) cl
    refine ⟨g * t⁻¹, ?_, t, (Set.mem_iInter.mp h ∅).1, (inv_mul_cancel_right g t).symm⟩
    intro x
    let y := t⁻¹ • x
    have e : g • y - t • y ∈ P :=
      Set.mem_iInter₂.mp (Set.mem_iInter.mp h {y}).2 y (by simp)
    simpa [y, mul_smul] using e
  rintro ⟨s, hs, t, ht, rfl⟩
  have hf : φ ∈ MulAction.stabilizer Gal(L/F) P := by
    have : Finite (𝓞 F ⧸ p.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient p.ne_bot
    rw [MulAction.mem_stabilizer_iff]
    ext x
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    have e := act (φ⁻¹ • x)
    rw [smul_inv_smul] at e
    rw [← prime.pow_mem_iff_mem (Nat.card (𝓞 F ⧸ p.asIdeal)) Nat.card_pos]
    exact ⟨fun h => by simpa using P.add_mem e h, fun h => by simpa using P.sub_mem h e⟩
  have le : procyclicSubgroup φ ≤ MulAction.stabilizer Gal(L/F) P :=
    Subgroup.topologicalClosure_minimal _
      (Subgroup.zpowers_le.mpr hf) (decomposition_closed P)
  exact MulAction.mem_stabilizer_iff.mp ((MulAction.stabilizer Gal(L/F) P).mul_mem
    (Ideal.inertia_le_stabilizer _ hs) (le ht))

end B0198.RamifiedCharacters
