module

public import B0198.Cohomology.Defs

public section

namespace B0198.Cohomology

open IntermediateField

variable {K L : Type} [Field K] [Field L] [Algebra K L] {J H : Subgroup Gal(L/K)}
  {τ : Gal(L/K)} {z : L}

theorem conjugates (hi : J.relIndex H = 2) (ht : τ ∈ H) (nt : τ ∉ J)
    (hz : z ∈ fixedField J) (g : Gal(L/K)) (hg : g ∈ H) :
    (g ∈ J → g z = z ∧ g (τ z) = τ z) ∧ (g ∉ J → g z = τ z ∧ g (τ z) = z) := by
  have mul (a b : Gal(L/K)) (ha : a ∈ H) (hb : b ∈ H) :
      a * b ∈ J ↔ (a ∈ J ↔ b ∈ J) :=
    Subgroup.mul_mem_iff_of_index_two (H := J.subgroupOf H) hi
      (a := ⟨a, ha⟩) (b := ⟨b, hb⟩)
  have fixed := (mem_fixedField_iff J z).mp hz
  have other (a : Gal(L/K)) (ha : a ∈ H) (na : a ∉ J) : a z = τ z := by
    have e : τ⁻¹ * a ∈ J :=
      (mul _ _ (H.inv_mem ht) ha).mpr (iff_of_false (mt J.inv_mem_iff.mp nt) na)
    simpa using congrArg (fun x => τ x) (fixed _ e)
  constructor
  · intro hj
    exact ⟨fixed g hj, other (g * τ) (H.mul_mem hg ht)
      (fun h => nt (((mul _ _ hg ht).mp h).mp hj))⟩
  · intro hj
    exact ⟨other g hg hj, fixed (g * τ) ((mul _ _ hg ht).mpr (iff_of_false hj nt))⟩

theorem quadraticGenerator : Statements.QuadraticGenerator := by
  intro K L _ _ _ _ J H oj le hi
  obtain ⟨τ, nt, _⟩ := Subgroup.index_eq_two_iff_exists_notMem_and.mp
    (show (J.subgroupOf H).index = 2 from hi)
  have nf : τ.val ∉ (fixedField J).fixingSubgroup := by
    have e : (fixedField J).fixingSubgroup = J :=
      InfiniteGalois.fixingSubgroup_fixedField ⟨J, J.isClosed_of_isOpen oj⟩
    rw [e]
    exact nt
  rw [IntermediateField.mem_fixingSubgroup_iff] at nf
  push Not at nf
  obtain ⟨z, hz, ne⟩ := nf
  have e := conjugates hi τ.property (show τ.val ∉ J from nt) hz
  refine ⟨z - τ.val z, sub_ne_zero.mpr (Ne.symm ne), ?_, ?_⟩
  · intro g hg
    obtain ⟨h, k⟩ := (e g (le hg)).1 hg
    rw [map_sub, h, k]
  · intro g hg ng
    obtain ⟨h, k⟩ := (e g hg).2 ng
    rw [map_sub, h, k, neg_sub]

end B0198.Cohomology
