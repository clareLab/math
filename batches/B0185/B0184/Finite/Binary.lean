module

public import B0184.Finite.Mixture
public import B0184.Cost.Power

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {Ω α : Type} [Fintype Ω] {p : ℝ} {μ ν : Ω → ℝ}

def binaryMix (p : ℝ) (μ ν : Ω → ℝ) (z : Bool × Ω) :=
  if z.1 then p * μ z.2 else (1 - p) * ν z.2

theorem isLaw_binaryMix (hp : p ∈ Set.Icc (0 : ℝ) 1) (hμ : IsLaw μ) (hν : IsLaw ν) :
    IsLaw (binaryMix p μ ν) := by
  refine ⟨fun z => ?_, ?_⟩
  · unfold binaryMix
    split
    · exact mul_nonneg hp.1 (hμ.1 _)
    · exact mul_nonneg (sub_nonneg.mpr hp.2) (hν.1 _)
  · simp [binaryMix, Fintype.sum_prod_type, ← mul_sum, hμ.2, hν.2]

theorem law_binaryMix (p : ℝ) (μ ν : Ω → ℝ) (f : Bool × Ω → α) (a : α) :
    law (binaryMix p μ ν) f a =
      p * law μ (fun z => f (true, z)) a + (1 - p) * law ν (fun z => f (false, z)) a := by
  simp [binaryMix, law_def, sum_filter, Fintype.sum_prod_type, mul_sum, mul_ite]

theorem entropy_binaryMix (hp : p ∈ Set.Icc (0 : ℝ) 1) (hμ : IsLaw μ) (hν : IsLaw ν)
    (f : Bool × Ω → α) (hf : ∀ a b, f (true, a) ≠ f (false, b)) :
    entropy (binaryMix p μ ν) f = binEntropy p +
      p * entropy μ (fun z => f (true, z)) + (1 - p) * entropy ν (fun z => f (false, z)) := by
  let w := fun z => p * μ z
  let v := fun z => (1 - p) * ν z
  have hw : ∀ z, 0 ≤ w z := fun z => mul_nonneg hp.1 (hμ.1 _)
  have hv : ∀ z, 0 ≤ v z := fun z => mul_nonneg (sub_nonneg.mpr hp.2) (hν.1 _)
  let F : Ω ⊕ Ω → α := Sum.elim (fun z => f (true, z)) (fun z => f (false, z))
  have eq : ∀ a, law (binaryMix p μ ν) f a = law (sumWeight w v) F a := by
    intro a
    rw [law_binaryMix, law_sumWeight]
    simp only [F, Sum.elim_inl, Sum.elim_inr, w, v, law_def, mul_sum]
  rw [entropy_eq_of_law_eq (isLaw_binaryMix hp hμ hν).1 (sumWeight_nonneg hw hv) f F eq,
    entropy_sumWeight hw hv _ hf]
  simp only [F, w, v, Sum.elim_inl, Sum.elim_inr, entropy_smul hμ.1 hp.1,
    entropy_smul hν.1 (sub_nonneg.mpr hp.2), hμ.2, hν.2,
    binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog]
  ring

theorem entropy_binaryMix_same (hp : p ∈ Set.Icc (0 : ℝ) 1) (hμ : IsLaw μ)
    (f : Bool × Ω → α) (hf : ∀ z, f (true, z) = f (false, z)) :
    entropy (binaryMix p μ μ) f = entropy μ (fun z => f (false, z)) := by
  apply entropy_eq_of_law_eq (isLaw_binaryMix hp hμ hμ).1 hμ.1
  intro a
  rw [law_binaryMix]
  simp only [hf]
  ring

theorem entropy_binaryMix_ge (hp : p ∈ Set.Icc (0 : ℝ) 1) (hμ : IsLaw μ) (hν : IsLaw ν)
    (f : Bool × Ω → α) :
    p * entropy μ (fun z => f (true, z)) + (1 - p) * entropy ν (fun z => f (false, z)) ≤
      entropy (binaryMix p μ ν) f := by
  have hh := entropy_pair_le_add (isLaw_binaryMix hp hμ hν) Prod.fst f
  rw [entropy_binaryMix hp hμ hν _ (fun a b e => by simp at e),
    entropy_binaryMix hp hμ hν Prod.fst (fun a b => by simp)] at hh
  simp only [entropy_const hμ, entropy_const hν] at hh
  rw [entropy_congr hμ.1 (g := fun z => f (true, z))
        (f := fun z => (true, f (true, z))) (fun _ _ _ _ => by simp),
      entropy_congr hν.1 (g := fun z => f (false, z))
        (f := fun z => (false, f (false, z))) (fun _ _ _ _ => by simp)] at hh
  linarith

end B0184
