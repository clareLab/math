module

public import B0184.Cost.AssemblyCost

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B}

open Components

theorem E_components (hP : IsLaw P) :
    E P = ∑ j ∈ components P, componentWeight P j * E (componentLaw P j) := by
  refine le_antisymm ?_ (E_components_ge hP)
  have he : ∀ i : Part P, ∃ r : Extension (componentLaw P i.val),
      r.costE = E (componentLaw P i.val) := by
    intro i
    obtain ⟨r, hr, _⟩ := Posterior.minimum (component_isLaw hP i.property)
    exact ⟨r, hr⟩
  choose r hr using he
  refine (E_le (assemble r hP)).trans ?_
  rw [assemble_costE, ← sum_coe_sort (components P)
    (fun j => componentWeight P j * E (componentLaw P j))]
  exact le_of_eq (sum_congr rfl fun j _ => congrArg (fun x => weight P j * x) (hr j))

theorem T_components (hP : IsLaw P) :
    T P = componentEntropy P +
      ∑ j ∈ components P, componentWeight P j * T (componentLaw P j) := by
  refine le_antisymm ?_ (T_components_ge hP)
  refine le_of_forall_pos_lt_add fun δ hδ => ?_
  have he : ∀ i : Part P, ∃ r : Extension (componentLaw P i.val),
      r.costT < T (componentLaw P i.val) + δ / 2 := by
    intro i
    have := nonempty_extension (component_isLaw hP i.property)
    exact exists_costT_lt (half_pos hδ)
  choose r hr using he
  refine (T_le (assemble r hP)).trans_lt ?_
  rw [assemble_costT, ← sum_coe_sort (components P)
    (fun j => componentWeight P j * T (componentLaw P j))]
  have hs := sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (hr i).le ((weight_law hP).1 i))
  simp only [mul_add, sum_add_distrib, ← sum_mul, (weight_law hP).2] at hs
  unfold weight at hs ⊢
  linarith

theorem optimal_auxiliary : Statements.OptimalAuxiliary := by
  intro A B _ _ P hP
  obtain ⟨hx, hy⟩ := Perturbation.strict_conditional hP
  exact ⟨hx, hy, Posterior.minimum hP, E_components hP, M_components hP, T_components hP,
    Perturbation.full_support hP⟩

end B0184
