module

public import B0184.Lists.Bits

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {Ω γ α : Type} [Fintype Ω] {m : ℕ}

def kernelWeight (μ : Ω → ℝ) (κ : γ → Bits m → ℝ) (G : Ω → γ) (z : Ω × Bits m) : ℝ :=
  μ z.1 * κ (G z.1) z.2

section Kernel

variable {μ : Ω → ℝ} {κ : γ → Bits m → ℝ} {G : Ω → γ}

theorem isLaw_kernelWeight (hμ : IsLaw μ) (hκ : ∀ c, IsLaw (κ c)) :
    IsLaw (kernelWeight μ κ G) := by
  refine ⟨fun z => mul_nonneg (hμ.1 _) ((hκ _).1 _), ?_⟩
  unfold kernelWeight
  rw [Fintype.sum_prod_type]
  simp_rw [← mul_sum, (hκ _).2, mul_one, hμ.2]

theorem law_kernelWeight_fst (hκ : ∀ c, IsLaw (κ c)) (F : Ω → α) (a : α) :
    law (kernelWeight μ κ G) (fun z => F z.1) a = law μ F a := by
  simp only [law_def, sum_filter, kernelWeight, Fintype.sum_prod_type]
  refine sum_congr rfl fun ω _ => ?_
  by_cases h : F ω = a <;> simp [h, ← mul_sum, (hκ _).2]

theorem entropy_kernelWeight_fst (hμ : IsLaw μ) (hκ : ∀ c, IsLaw (κ c)) (F : Ω → α) :
    entropy (kernelWeight μ κ G) (fun z => F z.1) = entropy μ F :=
  entropy_eq_of_law_eq (isLaw_kernelWeight hμ hκ).1 hμ.1 _ _ (law_kernelWeight_fst hκ F)

theorem entropy_kernelWeight_pair (hμ : IsLaw μ) (hκ : ∀ c, IsLaw (κ c)) {k : ℝ}
    (hk : 0 < k) (hval : ∀ c u, κ c u = 0 ∨ κ c u = k) (F : Ω → α)
    (hF : ∀ ω ω', 0 < μ ω → 0 < μ ω' → F ω = F ω' → G ω = G ω') :
    entropy (kernelWeight μ κ G) (fun z => (F z.1, z.2)) = entropy μ F - log k := by
  have hw := isLaw_kernelWeight (G := G) hμ hκ
  have hlaw : ∀ z, 0 < kernelWeight μ κ G z →
      law (kernelWeight μ κ G) (fun z => (F z.1, z.2)) (F z.1, z.2) = k * law μ F (F z.1) := by
    intro z hz
    have hμz : 0 < μ z.1 := by
      by_contra h
      have : μ z.1 = 0 := le_antisymm (not_lt.1 h) (hμ.1 _)
      simp [kernelWeight, this] at hz
    have hκz : κ (G z.1) z.2 = k := by
      rcases hval (G z.1) z.2 with h | h
      · simp [kernelWeight, h] at hz
      · exact h
    simp only [law_def, sum_filter, kernelWeight, Fintype.sum_prod_type, Prod.mk.injEq]
    rw [mul_sum]
    refine sum_congr rfl fun ω _ => ?_
    by_cases h : F ω = F z.1
    · simp only [h, true_and, ite_true]
      rw [sum_ite_eq']
      simp only [mem_univ, ite_true]
      rcases (hμ.1 ω).eq_or_lt with h0 | h0
      · rw [← h0]
        ring
      · rw [hF ω z.1 h0 hμz h, hκz]
        ring
    · simp [h]
  rw [entropy_eq hw.1, entropy_eq hμ.1]
  have e : ∀ z, kernelWeight μ κ G z *
      -log (law (kernelWeight μ κ G) (fun z => (F z.1, z.2)) (F z.1, z.2)) =
      kernelWeight μ κ G z * -log k + kernelWeight μ κ G z * -log (law μ F (F z.1)) := by
    intro z
    rcases (hw.1 z).eq_or_lt with h0 | h0
    · rw [← h0]
      ring
    · have hμz : 0 < μ z.1 := by
        by_contra h
        have : μ z.1 = 0 := le_antisymm (not_lt.1 h) (hμ.1 _)
        simp [kernelWeight, this] at h0
      rw [hlaw z h0, Real.log_mul hk.ne' (law_pos hμ.1 F hμz).ne']
      ring
  rw [sum_congr rfl fun z _ => e z, sum_add_distrib, ← sum_mul, hw.2]
  have e2 : ∑ z, kernelWeight μ κ G z * -log (law μ F (F z.1)) =
      ∑ ω, μ ω * -log (law μ F (F ω)) := by
    unfold kernelWeight
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun ω _ => ?_
    simp only
    rw [← sum_mul, ← mul_sum, (hκ _).2, mul_one]
  rw [e2]
  ring

end Kernel

def uniformKernel (m : ℕ) (_ : Unit) (_ : Bits m) : ℝ := 1 / 2 ^ m

def directedKernel (m : ℕ) (s : Fin m) (u : Bits m) : ℝ := if u s = true then 0 else 2 / 2 ^ m

theorem isLaw_uniformKernel (c : Unit) : IsLaw (uniformKernel m c) := by
  refine ⟨fun _ => by unfold uniformKernel; positivity, ?_⟩
  simp only [uniformKernel]
  rw [sum_const, card_univ, card_bits, nsmul_eq_mul]
  push_cast
  field_simp

theorem isLaw_directedKernel (s : Fin m) : IsLaw (directedKernel m s) := by
  refine ⟨fun _ => by unfold directedKernel; split_ifs <;> positivity, ?_⟩
  have h := card_bits_false (m := m) (i := s)
  have h' : ((univ.filter fun u : Bits m => u s = false).card : ℝ) * 2 = 2 ^ m := by
    exact_mod_cast h
  have e : ∀ u : Bits m, directedKernel m s u = if u s = false then 2 / 2 ^ m else 0 := by
    intro u
    unfold directedKernel
    cases u s <;> simp
  rw [sum_congr rfl fun u _ => e u, ← sum_filter, sum_const, nsmul_eq_mul]
  field_simp
  linarith

theorem uniformKernel_val (c : Unit) (u : Bits m) :
    uniformKernel m c u = 0 ∨ uniformKernel m c u = 1 / 2 ^ m := Or.inr rfl

theorem directedKernel_val (s : Fin m) (u : Bits m) :
    directedKernel m s u = 0 ∨ directedKernel m s u = 2 / 2 ^ m := by
  unfold directedKernel
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem neg_log_uniform (m : ℕ) : -log (1 / 2 ^ m : ℝ) = m * log 2 := by
  rw [one_div, Real.log_inv, neg_neg, Real.log_pow]

theorem neg_log_directed (m : ℕ) :
    -log (2 / 2 ^ m : ℝ) = (m - 1 : ℝ) * log 2 := by
  rw [Real.log_div (by norm_num) (by positivity), Real.log_pow]
  ring

theorem entropy_uniform_fin {μ : Ω → ℝ} (hm : 0 < m) {S : Ω → Fin m}
    (h : ∀ i, law μ S i = 1 / (m : ℝ)) : entropy μ S = log m := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  rw [entropy, sum_subset (subset_univ _) fun x _ hx => ?_]
  · simp only [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [negMulLog, one_div, Real.log_inv]
    field_simp
  · have h0 : law μ S x = 0 := by
      rw [law_def]
      refine sum_eq_zero fun ω hω => ?_
      simp only [mem_filter, mem_univ, true_and] at hω
      subst hω
      exact absurd (by convert mem_image_of_mem S (mem_univ ω)) hx
    rw [h0, negMulLog_zero]

end B0184
