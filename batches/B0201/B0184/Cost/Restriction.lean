module

public import B0184.Cost.Component

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B}

variable (r : Extension P)

def Extension.index (i : r.Ω) := component P (r.X i, r.Y i)

theorem index_law (j : Finset (A × B)) : law r.μ r.index j = law P (component P) j :=
  r.law_source (component P) j

theorem index_entropy (hP : IsLaw P) : entropy r.μ r.index = componentEntropy P :=
  r.entropy_source hP (component P)

theorem index_support (hP : IsLaw P) : supportImage r.μ r.index = components P := by
  rw [components_eq]
  ext j
  rw [mem_supportImage_iff r.isLaw.1, mem_supportImage_iff hP.1, index_law]

theorem index_isFnOf :
    IsFnOf r.μ r.index r.X ∧ IsFnOf r.μ r.index r.Y := by
  have hp : ∀ i, 0 < r.μ i → 0 < P (r.X i, r.Y i) := by
    intro i hi
    rw [← congrFun r.marginal _]
    exact law_pos r.isLaw.1 _ hi
  exact ⟨fun i j hi hj e => component_eq (.single ⟨hp i hi, hp j hj, Or.inl e⟩),
    fun i j hi hj e => component_eq (.single ⟨hp i hi, hp j hj, Or.inr e⟩)⟩

def Extension.restrict (hP : IsLaw P) {j : Finset (A × B)} (hj : j ∈ components P) :
    Extension (componentLaw P j) where
  Ω := r.Ω
  μ := given r.μ r.index j
  isLaw := isLaw_given r.isLaw (by
    rw [index_law, ← component_weight hP hj]
    exact component_pos hP hj)
  X := r.X
  Y := r.Y
  C := r.C
  D := r.D
  marginal := by
    funext z
    rw [law_given, index_law, component_given hP hj]
    have h := r.law_source (fun w => (component P w, w)) (j, z)
    change law r.μ (fun i => (r.index i, r.X i, r.Y i)) (j, z) = _ at h
    rw [h, given_eq, law_def, sum_filter, sum_eq_single z]
    · by_cases e : component P z = j <;> simp [e]
    · intro w _ hw
      simp [hw]
    · simp

theorem E_components_ge (hP : IsLaw P) :
    ∑ j ∈ components P, componentWeight P j * E (componentLaw P j) ≤ E P := by
  have := nonempty_extension hP
  apply le_E
  intro q
  obtain ⟨hx, hy⟩ := index_isFnOf q
  rw [Extension.costE_eq, hx.costE q.isLaw hy, index_support q hP]
  apply le_add_of_nonneg_of_le (sub_nonneg.mpr (entropy_le_pair q.isLaw.1 _ _))
  refine sum_le_sum fun j hj => ?_
  rw [index_law, ← component_weight hP hj]
  exact mul_le_mul_of_nonneg_left (E_le (q.restrict hP hj)) (component_pos hP hj).le

theorem T_components_ge (hP : IsLaw P) :
    componentEntropy P + ∑ j ∈ components P, componentWeight P j * T (componentLaw P j) ≤ T P := by
  have := nonempty_extension hP
  apply le_T
  intro q
  obtain ⟨hx, hy⟩ := index_isFnOf q
  rw [Extension.costT_eq, hx.costT q.isLaw hy, index_support q hP, index_entropy q hP]
  refine add_le_add (le_add_of_nonneg_right (sub_nonneg.mpr (entropy_le_pair q.isLaw.1 _ _)))
    (sum_le_sum fun j hj => ?_)
  rw [index_law, ← component_weight hP hj]
  exact mul_le_mul_of_nonneg_left (T_le (q.restrict hP hj)) (component_pos hP hj).le

end B0184
