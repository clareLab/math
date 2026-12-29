module

public import B0184.Cost.Restriction
public import B0184.Finite.Sigma

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B}

namespace Components

abbrev Part (P : Table A B) := ↥(components P)

abbrev Family (P : Table A B) :=
  ∀ j : Part P, Extension (componentLaw P j.val)

variable (r : Family P)

abbrev Sample := Σ j : Part P, (r j).Ω

def μ (j : Part P) := (r j).μ

def weight (P : Table A B) (j : Part P) := componentWeight P j.val

def X (z : Sample r) := (r z.1).X z.2
def Y (z : Sample r) := (r z.1).Y z.2
def C (z : Sample r) := Nat.pair (code z.1) ((r z.1).C z.2)
def D (z : Sample r) := Nat.pair (code z.1) ((r z.1).D z.2)

theorem weight_law (hP : IsLaw P) : IsLaw (weight P) := by
  refine ⟨fun j => (component_pos hP j.property).le, ?_⟩
  exact (sum_coe_sort _ (componentWeight P)).trans (component_sum hP)

theorem weight_entropy (hP : IsLaw P) :
    ∑ i, negMulLog (weight P i) = componentEntropy P := by
  rw [component_entropy_eq hP]
  exact sum_coe_sort _ (fun j => negMulLog (componentWeight P j))

theorem weighted_cell (hP : IsLaw P) (j : Part P) (z : A × B) :
    weight P j * componentLaw P j.val z = if component P z = j.val then P z else 0 := by
  rw [weight, component_weight hP j.property, component_given hP j.property, given_eq]
  have hp := component_pos hP j.property
  rw [component_weight hP j.property] at hp
  by_cases e : component P z = j.val
  · simp [e, mul_div_cancel₀ _ hp.ne']
  · simp [e]

def assemble (hP : IsLaw P) : Extension P where
  Ω := Sample r
  μ := sigmaWeight (weight P) (μ r)
  isLaw := isLaw_sigmaWeight (weight_law hP) (fun j => (r j).isLaw)
  X := X r
  Y := Y r
  C := C r
  D := D r
  marginal := by
    funext z
    rw [law_sigmaWeight]
    refine Eq.trans (sum_congr rfl fun j _ => (congrArg (fun x => weight P j * x)
      (congrFun (r j).marginal z)).trans (weighted_cell hP j z)) ?_
    rcases (hP.1 z).eq_or_lt with h | h
    · simp [← h]
    let i : Part P := ⟨component P z, mem_image.mpr
      ⟨z, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩⟩
    rw [Fintype.sum_eq_single i]
    · simp [i]
    · intro j hj
      exact ite_eq_right (fun e => hj (Subtype.ext e.symm))

theorem index_eq (hP : IsLaw P) (j : Part P) (u : (r j).Ω) (hu : 0 < μ r j u) :
    0 < P (X r ⟨j, u⟩, Y r ⟨j, u⟩) ∧
      component P (X r ⟨j, u⟩, Y r ⟨j, u⟩) = j.val := by
  let z := (X r ⟨j, u⟩, Y r ⟨j, u⟩)
  have he : 0 < componentLaw P j.val z := by
    rw [← congrFun (r j).marginal z]
    exact law_pos (r j).isLaw.1 (fun w => ((r j).X w, (r j).Y w)) hu
  have hp : 0 < weight P j * componentLaw P j.val z := mul_pos (component_pos hP j.property) he
  rw [weighted_cell hP] at hp
  split_ifs at hp with h
  · exact ⟨hp, h⟩
  · exact absurd hp (lt_irrefl _)

theorem separate_X (hP : IsLaw P) : Separates (μ r) (X r) := by
  intro i j u v hu hv e
  obtain ⟨hi, hi'⟩ := index_eq r hP i u hu
  obtain ⟨hj, hj'⟩ := index_eq r hP j v hv
  apply Subtype.ext
  rw [← hi', ← hj']
  exact component_eq (.single ⟨hi, hj, Or.inl e⟩)

theorem separate_Y (hP : IsLaw P) : Separates (μ r) (Y r) := by
  intro i j u v hu hv e
  obtain ⟨hi, hi'⟩ := index_eq r hP i u hu
  obtain ⟨hj, hj'⟩ := index_eq r hP j v hv
  apply Subtype.ext
  rw [← hi', ← hj']
  exact component_eq (.single ⟨hi, hj, Or.inr e⟩)

theorem separate_C : Separates (μ r) (C r) :=
  fun _ _ _ _ _ _ e => code_injective (Nat.pair_eq_pair.mp e).1

theorem separate_D : Separates (μ r) (D r) :=
  fun _ _ _ _ _ _ e => code_injective (Nat.pair_eq_pair.mp e).1

end Components

end B0184
