module

public import B0184.Continuity.Information

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {Ω A B U V W : Type} [Fintype Ω] {μ : Ω → ℝ}

theorem entropy_expected (hμ : IsLaw μ) (F : Ω → U) (X : Ω → A) :
    ∑ i, μ i * entropy (given μ F (F i)) X = condEntropy μ X F := by
  rw [sum_mul_comp hμ.1 F (fun a => entropy (given μ F a) X), condEntropy,
    entropy_congr hμ.1 (f := fun i => (X i, F i)) (g := fun i => (F i, X i))
    (fun _ _ _ _ => by simp [and_comm]), entropy_given hμ, add_sub_cancel_left]

theorem info_expected (hμ : IsLaw μ) (F : Ω → U) (X : Ω → A) (Y : Ω → B) :
    ∑ i, μ i * mutualInfo (given μ F (F i)) X Y = condMutualInfo μ X Y F := by
  simp only [mutualInfo, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib,
    entropy_expected hμ F]
  exact (condInfo_expansion hμ X Y F).symm

theorem conditional_expected (hμ : IsLaw μ) (F : Ω → U) (X : Ω → A)
    (Y : Ω → B) (C : Ω → V) :
    ∑ i, μ i * condMutualInfo (given μ F (F i)) X Y C =
      condMutualInfo μ X Y (fun i => (C i, F i)) := by
  simp only [condMutualInfo, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib,
    entropy_expected hμ F, condEntropy]
  rw [entropy_congr hμ.1 (f := fun i => ((X i, C i), F i))
      (g := fun i => (X i, C i, F i)) (fun _ _ _ _ => by simp [and_assoc]),
    entropy_congr hμ.1 (f := fun i => ((Y i, C i), F i))
      (g := fun i => (Y i, C i, F i)) (fun _ _ _ _ => by simp [and_assoc]),
    entropy_congr hμ.1 (f := fun i => ((X i, Y i, C i), F i))
      (g := fun i => (X i, Y i, C i, F i)) (fun _ _ _ _ => by simp [and_assoc])]
  ring

def conditionalCost (μ : Ω → ℝ) (X : Ω → A) (Y : Ω → B) (C : Ω → V)
    (D : Ω → W) (R : Ω → U) :=
  condMutualInfo μ X Y (fun i => (C i, R i)) + condMutualInfo μ X Y (fun i => (D i, R i)) +
    condMutualInfo μ C D R

theorem cost_expected (hμ : IsLaw μ) (R : Ω → U) (X : Ω → A) (Y : Ω → B)
    (C : Ω → V) (D : Ω → W) :
    ∑ i, μ i * costTOf (given μ R (R i)) X Y C D = conditionalCost μ X Y C D R := by
  simp only [costTOf, mul_add, sum_add_distrib, conditional_expected hμ R,
    info_expected hμ R, conditionalCost]

variable [Fintype A] [Fintype B] [Fintype V] [Fintype W]

theorem T_le_conditional (hμ : IsLaw μ) (R : Ω → U) (X : Ω → A) (Y : Ω → B)
    (C : Ω → V) (D : Ω → W) :
    let Z := fun i => (X i, Y i)
    T (law μ Z) ≤ conditionalCost μ X Y C D R +
      6 * ∑ i, μ i * entropyModulus (Fintype.card (A × B)) (tv (posterior μ Z R i) (law μ Z)) := by
  intro Z
  let P := law μ Z
  have hp := isLaw_law hμ Z
  rw [← cost_expected hμ, mul_sum, ← sum_add_distrib]
  calc
    _ = ∑ i, μ i * T P := by rw [← sum_mul, hμ.2, one_mul]
    _ ≤ _ := by
      refine sum_le_sum fun i _ => ?_
      rcases (hμ.1 i).eq_or_lt with he | he
      · simp [← he]
      have hi := isLaw_given hμ (law_pos hμ.1 R he)
      let r := Extension.ofRecords (law (given μ R (R i)) (fun k => (X k, Y k))) _
        hi X Y C D rfl
      have ht := (T_le _).trans (corrected_cost r hp (le_refl _))
      unfold r at ht
      rw [Extension.ofRecords_costT] at ht
      rw [mul_left_comm 6, ← mul_add]
      exact mul_le_mul_of_nonneg_left ht he.le

end B0184
