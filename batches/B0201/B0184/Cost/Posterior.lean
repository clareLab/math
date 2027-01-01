module

public import B0184.Cost.Strict
public import B0184.Finite.ConvexHull

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

namespace Posterior

variable {Ω ι A B U V : Type} [Fintype Ω] [Fintype ι] [Fintype A] [Fintype B]
  [Fintype U] [Fintype V]

theorem entropy_image {μ : Ω → ℝ} (hμ : IsLaw μ) (f : Ω → U) (C : Ω → ℕ)
    (l : ι → ℕ) (hl : Function.Injective l)
    (hc : ∀ i, 0 < μ i → C i ∈ Set.range l) :
    entropy μ (fun i => (f i, C i)) =
      ∑ j, ∑ u, negMulLog (law μ (fun i => (f i, C i)) (u, l j)) := by
  let G : ι × U → U × ℕ := fun p => (p.2, l p.1)
  have hg : Function.Injective G := by
    rintro ⟨i, u⟩ ⟨j, v⟩ h
    exact Prod.ext (hl (Prod.mk.inj h).2) (Prod.mk.inj h).1
  let F := fun i => (f i, C i)
  rw [← Fintype.sum_prod_type', entropy_eq_sum_support hμ.1]
  change _ = ∑ p : ι × U, negMulLog (law μ F (G p))
  rw [← sum_image (f := fun z => negMulLog (law μ F z)) hg.injOn]
  apply sum_subset
  · intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_supportImage.mp hz
    obtain ⟨j, hj⟩ := hc i hi
    exact mem_image.mpr ⟨(j, f i), mem_univ _, Prod.ext rfl hj⟩
  · intro z _ hz
    rw [law_eq_zero_of_notMem hμ.1 hz, negMulLog_zero]

theorem entropy_joint {μ : Ω → ℝ} (hμ : IsLaw μ) (f : Ω → U) (C : Ω → ℕ)
    (l : ι → ℕ) (hl : Function.Injective l) (hc : ∀ i, 0 < μ i → C i ∈ Set.range l)
    (w : ι → ℝ) (Q : ι → U → ℝ) (hq : ∀ j, IsLaw (Q j))
    (h : ∀ u j, law μ (fun i => (f i, C i)) (u, l j) = w j * Q j u) (φ : U → V) :
    entropy μ (fun i => (φ (f i), C i)) =
      ∑ j, (negMulLog (w j) + w j * entropy (Q j) φ) := by
  have he : ∀ v j, law μ (fun i => (φ (f i), C i)) (v, l j) = w j * law (Q j) φ v := by
    intro v j
    rw [law_def, law_def, mul_sum, ← sum_fiberwise _ f μ]
    conv_rhs => rw [sum_filter]
    refine sum_congr rfl fun u _ => ?_
    rw [← h, law_def, filter_filter]
    by_cases hv : φ u = v
    · rw [ite_eq_left hv]
      congr 1
      ext i
      by_cases hi : f i = u <;> simp [hi, hv]
    · rw [ite_eq_right hv]
      apply sum_eq_zero
      intro i hi
      simp only [mem_filter] at hi
      obtain ⟨_, he, hf⟩ := hi
      exact absurd (hf ▸ (Prod.mk.inj he).1) hv
  rw [entropy_image hμ _ C l hl hc]
  refine sum_congr rfl fun j _ => ?_
  simp only [he, Real.negMulLog_mul, sum_add_distrib, ← sum_mul, ← mul_sum,
    law_sum, (hq j).2, one_mul, Alphabet.H_law, Alphabet.H]

def objective (Q : Table A B) :=
  2 * hX Q + 2 * hY Q - 3 * entropy Q id

variable {P : Table A B}

theorem cost_posterior (r : Extension P) (hP : IsLaw P)
    (l : ι → ℕ) (hl : Function.Injective l)
    (hc : ∀ i, 0 < r.μ i → r.C i ∈ Set.range l)
    (w : ι → ℝ) (Q : ι → Table A B) (hq : ∀ j, IsLaw (Q j))
    (h : ∀ z j, law r.μ (fun i => ((r.X i, r.Y i), r.C i)) (z, l j) = w j * Q j z) :
    r.costE = 2 * entropy P id - hX P - hY P + ∑ j, w j * objective (Q j) := by
  have hh := fun {V : Type} [Fintype V] (φ : A × B → V) =>
    entropy_joint r.isLaw (fun i => (r.X i, r.Y i)) r.C l hl hc w Q hq h φ
  have hw := hh (fun _ => ())
  rw [entropy_congr r.isLaw.1 (g := r.C) (fun _ _ _ _ => by simp)] at hw
  simp only [entropy_const (hq _), mul_zero, add_zero] at hw
  have hz : entropy r.μ (fun i => (r.X i, r.Y i, r.C i)) =
      entropy r.μ (fun i => (id (r.X i, r.Y i), r.C i)) :=
    entropy_congr r.isLaw.1 fun _ _ _ _ => by simp [and_assoc]
  have hx := hh Prod.fst
  have hy := hh Prod.snd
  dsimp only at hx hy
  rw [Perturbation.cost_identity r hP, hx, hy, hw, hz, hh id]
  simp only [objective, hX, hY, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib,
    ← mul_sum, mul_left_comm (w _) (2 : ℝ), mul_left_comm (w _) (3 : ℝ)]
  ring

end Posterior

end B0184
