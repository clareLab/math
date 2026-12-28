module

public import B0174.Linear.Filtration
public import B0174.Graded.Half
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace B0174

open Module B0038 Polynomial

noncomputable section

variable {k : Type*} [Field k]
variable {V : Type*} [AddCommGroup V] [Module k V]

theorem finrank_ker_piMap_le [FiniteDimensional k V] (b : ℕ) (G : Module.End k V) :
    finrank k ↥(LinearMap.ker (piMap b G)) ≤ b * finrank k ↥(LinearMap.ker G) := by
  have h := (layer_sum (LinearMap.ker (piMap b G)) G).1
  have hle : ∀ j, finrank k ↥(layer (LinearMap.ker (piMap b G)) j) ≤
      finrank k ↥(LinearMap.ker G) := by
    intro j
    refine Submodule.finrank_mono ?_
    rintro _ ⟨x, hx, rfl⟩
    have h0 := congr_fun (LinearMap.mem_ker.mp hx.1) j
    simpa using h0
  have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hle j
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
  omega

theorem piMap_sub_algebraMap (b : ℕ) (G : Module.End k V) (μ : k) :
    piMap b G - algebraMap k _ μ = piMap b (G - algebraMap k _ μ) := by
  ext x j
  simp [Module.algebraMap_end_apply]

theorem piMap_one (b : ℕ) : piMap b (1 : Module.End k V) = 1 := by
  ext x j
  rfl

theorem finrank_fin_pi (b : ℕ) [FiniteDimensional k V] :
    finrank k (Fin b → V) = b * finrank k V := by
  rw [Module.finrank_pi_fintype]
  simp

theorem graded_bound [IsAlgClosed k] {E : Type*} [AddCommGroup E] [Module k E]
    [FiniteDimensional k E] [FiniteDimensional k V] (b : ℕ) (hb : 1 ≤ b)
    (ι : (Fin b → V) →ₗ[k] E) (π : E →ₗ[k] (Fin b → V)) (hinj : Function.Injective ι)
    (hsurj : Function.Surjective π)
    (A : Module.End k V) (B : Fin 5 → Module.End k V) (hB : B 0 = 1) (γ c₁ : ℝ)
    (hγ : 0 ≤ γ)
    (hH : ∀ W : Submodule k V,
      ((min (finrank k W) (finrank k V - finrank k W) : ℕ) : ℝ) / 2 ≤
        (defect (B 4) W : ℝ) + γ * (defect (B 1) W + defect (B 2) W + defect (B 3) W) + c₁)
    (mA : ℕ) (hmA : ∀ μ : k, finrank k ↥(LinearMap.ker (A - algebraMap k _ μ)) ≤ mA)
    (T T' : Module.End k E) (hT : T ∘ₗ ι = ι ∘ₗ piMap b A) (C' : Fin 5 → Module.End k E)
    (hC' : ∀ i, T' * C' i = C' i * T') (r : ℕ) (hrT : rk (T' - T) ≤ r)
    (hrC : ∀ i, rk (C' i - ι ∘ₗ piMap b (B i) ∘ₗ π) ≤ 4 * r) :
    (finrank k V : ℝ) / 4 - b * mA / 2 - b * c₁ ≤ r * (54.5 + 144 * γ) := by
  set d := finrank k V with hd
  have hmα : ∀ μ : k, finrank k ↥(LinearMap.ker (piMap b A - algebraMap k _ μ)) ≤ b * mA := by
    intro μ
    rw [piMap_sub_algebraMap]
    exact (finrank_ker_piMap_le b _).trans (Nat.mul_le_mul_left b (hmA μ))
  have ht : d ≤ finrank k (Fin b → V) := by
    rw [finrank_fin_pi]
    exact Nat.le_mul_of_pos_left d hb
  obtain ⟨W, hW1, hW2, hW3⟩ := exists_half_subspace ι π hinj hsurj (piMap b A)
    (fun i => piMap b (B i)) (by simp only [hB, piMap_one]) T T' hT C' hC' (b * mA) r d ht hmα
    hrT hrC
  set w : Fin b → ℕ := fun j => finrank k ↥(layer W j) with hw
  have hsum : ∑ j, w j = finrank k W := (layer_sum W (B 0)).1
  have hdef : ∀ i, ∑ j, defect (B i) (layer W j) ≤ 48 * r := fun i =>
    (layer_sum W (B i)).2.trans (hW3 i)
  have hwd : ∀ j ∈ Finset.univ, w j ≤ d := fun j _ => Submodule.finrank_le _
  have h27 := sum_min_ge Finset.univ w d hwd
  have hHs : ∑ j, ((min (w j) (d - w j) : ℕ) : ℝ) / 2 ≤
      ∑ j, ((defect (B 4) (layer W j) : ℝ) + γ * (defect (B 1) (layer W j) +
        defect (B 2) (layer W j) + defect (B 3) (layer W j)) + c₁) :=
    Finset.sum_le_sum fun j _ => hH (layer W j)
  have hcast : ∀ j, ((min (w j) (d - w j) : ℕ) : ℝ) = (((min (w j : ℤ) (d - w j)) : ℤ) : ℝ) := by
    intro j
    have hj := hwd j (Finset.mem_univ j)
    rw [Nat.cast_min, Int.cast_min, Nat.cast_sub hj]
    push_cast
    rfl
  have hR : ∑ j, ((defect (B 4) (layer W j) : ℝ) + γ * (defect (B 1) (layer W j) +
      defect (B 2) (layer W j) + defect (B 3) (layer W j)) + c₁) ≤
      48 * r + γ * (3 * (48 * r)) + b * c₁ := by
    have e1 : ∀ i, (∑ j, (defect (B i) (layer W j) : ℝ)) ≤ 48 * r := fun i => by
      exact_mod_cast hdef i
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have := e1 1
    have := e1 2
    have := e1 3
    have := e1 4
    nlinarith
  have hL : ((d : ℤ) - |2 * (∑ j, (w j : ℤ)) - d| : ℝ) ≤
      2 * ∑ j, ((min (w j) (d - w j) : ℕ) : ℝ) := by
    simp only [hcast]
    exact_mod_cast h27
  have hsumR : (∑ j, (w j : ℝ)) = finrank k W := by exact_mod_cast hsum
  have habs : |2 * (∑ j, (w j : ℝ)) - d| ≤ 2 * (b * mA : ℝ) + 26 * r := by
    rw [hsumR, abs_le]
    have e1 : (d : ℝ) ≤ 2 * finrank k W + 2 * (b * mA : ℕ) + 26 * r := by exact_mod_cast hW1
    have e2 : 2 * (finrank k W : ℝ) ≤ d + 8 * r := by exact_mod_cast hW2
    push_cast at e1
    constructor <;> nlinarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r),
      (Nat.cast_nonneg (b * mA) : (0 : ℝ) ≤ (b * mA : ℕ))]
  have hL' : (d : ℝ) - |2 * (∑ j, (w j : ℝ)) - d| ≤
      2 * ∑ j, ((min (w j) (d - w j) : ℕ) : ℝ) := by
    have := hL
    push_cast at this ⊢
    exact this
  have hdiv : ∑ j, ((min (w j) (d - w j) : ℕ) : ℝ) =
      2 * ∑ j, ((min (w j) (d - w j) : ℕ) : ℝ) / 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  linarith

end

end B0174
