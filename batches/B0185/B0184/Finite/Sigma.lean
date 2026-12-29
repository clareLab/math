module

public import B0184.Finite.Mixture

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {ι α : Type} [Fintype ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
  {μ : ∀ i, Ω i → ℝ} {w : ι → ℝ}

def sigmaWeight (w : ι → ℝ) (μ : ∀ i, Ω i → ℝ) (z : Σ i, Ω i) :=
  w z.1 * μ z.1 z.2

theorem isLaw_sigmaWeight (hw : IsLaw w) (hμ : ∀ i, IsLaw (μ i)) :
    IsLaw (sigmaWeight w μ) := by
  refine ⟨fun z => mul_nonneg (hw.1 _) ((hμ _).1 _), ?_⟩
  simp only [sigmaWeight, Fintype.sum_sigma, ← mul_sum, (hμ _).2, mul_one, hw.2]

theorem law_sigmaWeight (w : ι → ℝ) (μ : ∀ i, Ω i → ℝ) (f : (Σ i, Ω i) → α) (x : α) :
    law (sigmaWeight w μ) f x = ∑ i, w i * law (μ i) (fun u => f ⟨i, u⟩) x := by
  simp only [law_def, sum_filter, Fintype.sum_sigma, sigmaWeight, mul_sum, mul_ite, mul_zero]

def Separates (μ : ∀ i, Ω i → ℝ) (f : (Σ i, Ω i) → α) :=
  ∀ (i j : ι) (u : Ω i) (v : Ω j), 0 < μ i u → 0 < μ j v → f ⟨i, u⟩ = f ⟨j, v⟩ → i = j

omit [Fintype ι] [∀ i, Fintype (Ω i)] in
theorem Separates.pair {β : Type} {f : (Σ i, Ω i) → α} (g : (Σ i, Ω i) → β)
    (hf : Separates μ f) : Separates μ (fun z => (f z, g z)) :=
  fun i j u v hu hv h => hf i j u v hu hv (Prod.mk.inj h).1

theorem Separates.entropy (hw : IsLaw w) (hμ : ∀ i, IsLaw (μ i)) {f : (Σ i, Ω i) → α}
    (hf : Separates μ f) :
    entropy (sigmaWeight w μ) f =
      (∑ i, negMulLog (w i)) + ∑ i, w i * entropy (μ i) (fun u => f ⟨i, u⟩) := by
  rw [entropy_eq (isLaw_sigmaWeight hw hμ).1, Fintype.sum_sigma, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hi : ∀ u, 0 ≤ w i * μ i u := fun u => mul_nonneg (hw.1 _) ((hμ _).1 _)
  have he := entropy_smul (hμ i).1 (hw.1 i) (fun u => f ⟨i, u⟩)
  rw [(hμ i).2, mul_one, entropy_eq hi] at he
  refine Eq.trans ?_ (he.trans (by unfold negMulLog; ring))
  refine sum_congr rfl fun u _ => ?_
  rcases ((hμ i).1 u).eq_or_lt with h | h
  · simp [sigmaWeight, ← h]
  rw [law_sigmaWeight, sum_eq_single i]
  · have e : law (fun u => w i * μ i u) (fun u => f ⟨i, u⟩) (f ⟨i, u⟩) =
        w i * law (μ i) (fun u => f ⟨i, u⟩) (f ⟨i, u⟩) := by
      rw [law_def, law_def, mul_sum]
    rw [e]
    rfl
  · intro j _ hj
    rw [law_eq_zero_of_notMem (hμ j).1, mul_zero]
    intro hc
    obtain ⟨v, hv, e⟩ := mem_supportImage.mp hc
    exact hj (hf j i v u hv h e)
  · simp

end B0184
