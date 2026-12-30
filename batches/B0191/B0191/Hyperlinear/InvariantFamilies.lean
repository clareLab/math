module

public import B0191.Hyperlinear.FamilyStabilizer

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

open Filter Topology

variable {I : ℕ → Type} [∀ n, Fintype (I n)] {d : ℕ → ℕ}
  {X : ∀ n, I n → ComplexMatrix (d n)}

theorem unitaryClass_mem_familyStabilizer (h : ∀ n, IsContractiveFamily (X n))
    (u : UnitarySequence d) :
    unitaryClass u ∈ (familyStabilizer X).map unitaryClass ↔
      Tendsto (fun n => familyDisplacement (X n) (u n)) (hyperfilter ℕ) (𝓝 0) := by
  change _ ↔ u ∈ familyStabilizer X
  constructor
  · rintro ⟨v, hv, he⟩
    have hh : v⁻¹ * u ∈ unitaryNullSubgroup d := QuotientGroup.eq.mp he
    have ht := (familyStabilizer X).mul_mem hv
      (unitaryNullSubgroup_le_familyStabilizer X h hh)
    rwa [mul_inv_cancel_left] at ht
  exact fun hu => ⟨u, hu, rfl⟩

namespace UnitaryModel

variable {G : Type} [Group G] (U : UnitaryModel G)
  {Y : ∀ n, I n → ComplexMatrix (U.size n)} {H : Subgroup G}

def PreservesFamily (H : Subgroup G) (Y : ∀ n, I n → ComplexMatrix (U.size n)) : Prop :=
  ∀ a ∈ H, Tendsto (fun n => familyDisplacement (Y n) (U.unitary n a)) (hyperfilter ℕ) (𝓝 0)

theorem preservesFamily_iff (hY : ∀ n, IsContractiveFamily (Y n)) :
    U.PreservesFamily H Y ↔ H ≤
      ((familyStabilizer Y).map unitaryClass).comap U.toMonoidHom := by
  constructor
  · intro h a ha
    exact (unitaryClass_mem_familyStabilizer hY (fun n => U.unitary n a)).mpr (h a ha)
  · intro h a ha
    exact (unitaryClass_mem_familyStabilizer hY (fun n => U.unitary n a)).mp (h ha)

theorem preservesFamily_of_generators (hY : ∀ n, IsContractiveFamily (Y n))
    {S : Set G} (hS : H ≤ Subgroup.closure S)
    (h : ∀ a ∈ S, Tendsto (fun n => familyDisplacement (Y n) (U.unitary n a))
      (hyperfilter ℕ) (𝓝 0)) :
    U.PreservesFamily H Y := by
  rw [U.preservesFamily_iff hY]
  refine hS.trans ?_
  rw [Subgroup.closure_le]
  intro a ha
  exact (unitaryClass_mem_familyStabilizer hY (fun n => U.unitary n a)).mpr (h a ha)

theorem preservesFamily_inv_conjugate (hY : ∀ n, IsContractiveFamily (Y n))
    (h : U.PreservesFamily H Y) {t : G} (ht : ∀ a ∈ H, t * a * t⁻¹ ∈ H) :
    U.PreservesFamily H (fun n => conjugateFamily (U.unitary n t)⁻¹ (Y n)) := by
  intro a ha
  let u : UnitarySequence U.size := fun n => U.unitary n t
  let v : UnitarySequence U.size := fun n => U.unitary n a
  have hh : U.toMonoidHom (t * a * t⁻¹) ∈ (familyStabilizer Y).map unitaryClass :=
    (U.preservesFamily_iff hY).mp h (ht a ha)
  rw [map_mul, map_mul, map_inv] at hh
  have hm : unitaryClass (u * v * u⁻¹) ∈ (familyStabilizer Y).map unitaryClass := by
    rw [map_mul, map_mul, map_inv]
    exact hh
  have hu := (unitaryClass_mem_familyStabilizer hY _).mp hm
  simp only [familyDisplacement_conjugate, inv_inv]
  exact hu

end UnitaryModel

end

end B0191
