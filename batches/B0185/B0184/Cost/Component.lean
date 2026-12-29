module

public import B0184.Cost.Common
public import B0184.Cost.Minimum

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B}

theorem components_eq (P : Table A B) : components P = supportImage P (component P) := by
  ext j
  simp [components, supportImage]

omit [Fintype A] [Fintype B] in
theorem adjacent_symm {z w : A × B} (h : Adjacent P z w) : Adjacent P w z :=
  ⟨h.2.1, h.1, h.2.2.imp Eq.symm Eq.symm⟩

theorem component_eq {z w : A × B} (h : Relation.ReflTransGen (Adjacent P) z w) :
    component P z = component P w := by
  have hh : Relation.ReflTransGen (Adjacent P) w z := by
    induction h with
    | refl => exact .refl
    | tail _ e ih => exact ih.head (adjacent_symm e)
  ext a
  simp only [component, mem_filter]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun e => hh.trans e, fun e => h.trans e⟩

theorem component_mem {j : Finset (A × B)} (hj : j ∈ components P)
    {z : A × B} (hz : 0 < P z) : z ∈ j ↔ component P z = j := by
  obtain ⟨w, _, rfl⟩ := mem_image.mp hj
  constructor
  · intro h
    exact (component_eq (mem_filter.mp h).2.2).symm
  · intro h
    rw [← h]
    exact mem_filter.mpr ⟨mem_univ _, hz, .refl⟩

theorem component_weight (hP : IsLaw P) {j : Finset (A × B)} (hj : j ∈ components P) :
    componentWeight P j = law P (component P) j := by
  rw [componentWeight, prob, law_def, sum_filter, sum_filter]
  refine sum_congr rfl fun z _ => ?_
  rcases (hP.1 z).eq_or_lt with h | h
  · simp [← h]
  · simp [component_mem hj h]

theorem component_pos (hP : IsLaw P) {j : Finset (A × B)} (hj : j ∈ components P) :
    0 < componentWeight P j := by
  rw [component_weight hP hj]
  exact law_pos_of_mem hP.1 (components_eq P ▸ hj)

theorem component_given (hP : IsLaw P) {j : Finset (A × B)} (hj : j ∈ components P) :
    componentLaw P j = given P (component P) j := by
  funext z
  rw [componentLaw, condLaw, given_eq]
  rw [← component_weight hP hj]
  unfold componentWeight
  rcases (hP.1 z).eq_or_lt with h | h
  · simp [← h]
  · simp [component_mem hj h]

theorem component_isLaw (hP : IsLaw P) {j : Finset (A × B)} (hj : j ∈ components P) :
    IsLaw (componentLaw P j) := by
  rw [component_given hP hj]
  exact isLaw_given hP (law_pos_of_mem hP.1 (components_eq P ▸ hj))

theorem component_sum (hP : IsLaw P) :
    ∑ j ∈ components P, componentWeight P j = 1 := by
  rw [sum_congr rfl (fun _ hj => component_weight hP hj)]
  rw [components_eq, sum_law hP]

theorem component_entropy_eq (hP : IsLaw P) :
    componentEntropy P = ∑ j ∈ components P, negMulLog (componentWeight P j) := by
  rw [sum_congr rfl (fun _ hj => congrArg negMulLog (component_weight hP hj))]
  rw [components_eq]
  exact entropy_eq_sum_support hP.1 (component P)

theorem M_components (hP : IsLaw P) :
    M P = componentEntropy P + ∑ j ∈ components P, componentWeight P j * M (componentLaw P j) := by
  have hx : IsFnOf P (component P) Prod.fst := fun _ _ hi hk e =>
    component_eq (.single ⟨hi, hk, Or.inl e⟩)
  have hy : IsFnOf P (component P) Prod.snd := fun _ _ hi hk e =>
    component_eq (.single ⟨hi, hk, Or.inr e⟩)
  rw [M, hx.mutualInfo_eq hP hy, ← components_eq]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [component_given hP hj, component_weight hP hj]
  rfl

end B0184
