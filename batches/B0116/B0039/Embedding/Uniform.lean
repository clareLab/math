module

public import B0039.Embedding.Cone

@[expose] public section

namespace B0039

open Topology Filter Set Real

noncomputable section

section Uniform

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]

def lengths (c : V → V → ℝ) (x y : V) : ℝ := 1 + if y = x then 0 else c x y

omit [Nonempty V] in
theorem kraft_lengths (c : V → V → ℝ) (x : V)
    (hkraft : ∑ y ∈ Finset.univ.erase x, (2 : ℝ) ^ (-c x y) ≤ 1) :
    ∑ y, (2 : ℝ) ^ (-lengths c x y) ≤ 1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
  have h1 : (2 : ℝ) ^ (-lengths c x x) = 1 / 2 := by
    rw [lengths, ite_eq_left rfl, add_zero, Real.rpow_neg_one]
    norm_num
  have h2 : ∑ y ∈ Finset.univ.erase x, (2 : ℝ) ^ (-lengths c x y) =
      (1 / 2) * ∑ y ∈ Finset.univ.erase x, (2 : ℝ) ^ (-c x y) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [lengths, ite_eq_right (Finset.ne_of_mem_erase hy), neg_add, Real.rpow_add two_pos,
      Real.rpow_neg_one]
    norm_num
  rw [h1, h2]
  linarith

omit [DecidableEq V] [Nonempty V] in
theorem row_entropy_le {α : V × V → ℝ} (hα : IsLaw α) (ℓ : V → V → ℝ)
    (hK : ∀ x, ∑ y, (2 : ℝ) ^ (-ℓ x y) ≤ 1) (x : V) :
    marg α x * entropy (condLaw α x) ≤ ∑ y, α (x, y) * ℓ x y := by
  by_cases h : marg α x = 0
  · have hz : ∀ y, α (x, y) = 0 := by
      intro y
      have hs := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hα.1 (x, y)).1 h y
        (Finset.mem_univ y)
      exact hs
    simp [h, hz]
  · have hpos : 0 < marg α x := lt_of_le_of_ne (marg_nonneg hα.1 x) (Ne.symm h)
    have h1 := entropy_le_of_kraft (isLaw_condLaw hα.1 x h) (ℓ x) (hK x)
    have h2 : marg α x * ∑ y, condLaw α x y * ℓ x y = ∑ y, α (x, y) * ℓ x y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      unfold condLaw
      field_simp
    calc marg α x * entropy (condLaw α x) ≤ marg α x * ∑ y, condLaw α x y * ℓ x y :=
          mul_le_mul_of_nonneg_left h1 hpos.le
      _ = ∑ y, α (x, y) * ℓ x y := h2

omit [DecidableEq V] [Nonempty V] in
theorem condEntropy_le_of_kraft {α : V × V → ℝ} (hα : IsLaw α) (ℓ : V → V → ℝ)
    (hK : ∀ x, ∑ y, (2 : ℝ) ^ (-ℓ x y) ≤ 1) :
    condEntropy α ≤ ∑ x, ∑ y, α (x, y) * ℓ x y := by
  rw [condEntropy_eq]
  exact Finset.sum_le_sum fun x _ => row_entropy_le hα ℓ hK x

theorem condEntropy_le_of_expect_le {C : ℝ} (hCpos : 0 < C) (hC : EntropyEnergyComparison C)
    (c : V → V → ℝ)
    (hsymm : ∀ x y, c x y = c y x) (hone : ∀ x y, x ≠ y → 1 ≤ c x y) (hdiag : ∀ x, 0 ≤ c x x)
    (hkraft : ∀ x, ∑ y ∈ Finset.univ.erase x, (2 : ℝ) ^ (-c x y) ≤ 1)
    {μ : V × V → ℝ} (hμ : IsLaw μ) {M : ℝ} (hM : ∀ D ∈ boundedRealizableSet c, expect μ D ≤ M) :
    condEntropy μ ≤ 4 * C * (1 + M) := by
  have hc0 : ∀ x y, 0 ≤ c x y := fun x y => by
    by_cases h : x = y
    · rw [h]
      exact hdiag y
    · linarith [hone x y h]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨w, hw0, hwdiag, hwD, hwc⟩ :=
    exists_dual_weights μ c hc0 M hM (div_pos hε (by positivity : (0 : ℝ) < 4 * C))
  set W := ∑ x, ∑ y, w x y with hWdef
  set S := ∑ x, ∑ y, w x y * c x y with hSdef
  set β := max 1 W with hβdef
  have hβ1 : 1 ≤ β := le_max_left _ _
  have hβ0 : 0 < β := lt_of_lt_of_le one_pos hβ1
  have hWβ : W ≤ β := le_max_right _ _
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hw0 x y
  have hWS : W ≤ S := by
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    by_cases h : x = y
    · rw [h, hwdiag]
      simp
    · have := hone x y h
      nlinarith [hw0 x y]
  have hβS : β ≤ 1 + S := max_le (by linarith) (by linarith)
  let s : V → V → ℝ := fun x y => (w x y + w y x) / 2
  have hs0 : ∀ x y, 0 ≤ s x y := fun x y => by
    have := hw0 x y
    have := hw0 y x
    simp only [s]
    positivity
  have hsdiag : ∀ x, s x x = 0 := fun x => by simp [s, hwdiag]
  have hssum : ∑ x, ∑ y, s x y = W := by
    have h1 : ∑ x, ∑ y, w y x = ∑ x, ∑ y, w x y := Finset.sum_comm
    simp only [s, add_div, Finset.sum_add_distrib, ← Finset.sum_div, h1, hWdef]
    ring
  have hsD : ∀ D : V → V → ℝ, (∀ x y, D x y = D y x) →
      ∑ x, ∑ y, s x y * D x y = ∑ x, ∑ y, w x y * D x y := by
    intro D hD
    have e : ∑ x, ∑ y, w y x * D x y = ∑ x, ∑ y, w x y * D x y := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hD]
    have e2 : ∑ x, ∑ y, s x y * D x y =
        (∑ x, ∑ y, w x y * D x y + ∑ x, ∑ y, w y x * D x y) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [s]
      ring
    rw [e2, e]
    ring
  have hsc : ∑ x, ∑ y, s x y * c x y = S := hsD c hsymm
  let δ : ℝ := (1 - W / β) / Fintype.card V
  have hcard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  have hδ0 : 0 ≤ δ := div_nonneg (by rw [sub_nonneg, div_le_one hβ0]; exact hWβ) hcard.le
  let α : V × V → ℝ := fun p => s p.1 p.2 / β + if p.1 = p.2 then δ else 0
  have hαlaw : IsLaw α := by
    refine ⟨fun p => ?_, ?_⟩
    · have := hs0 p.1 p.2
      simp only [α]
      split_ifs <;> positivity
    · rw [Fintype.sum_prod_type]
      simp only [α, Finset.sum_add_distrib, ← Finset.sum_div]
      rw [hssum]
      have e : ∑ x : V, ∑ y : V, (if x = y then δ else 0) = Fintype.card V * δ := by
        simp [Finset.sum_ite_eq]
      rw [e]
      simp only [δ]
      have := hβ0.ne'
      have := hcard.ne'
      field_simp
      ring
  have hαsymm : (fun p : V × V => (α p + α p.swap) / 2) = α := by
    funext p
    have e : α p.swap = α p := by
      simp only [α, Prod.fst_swap, Prod.snd_swap, s]
      by_cases h : p.1 = p.2
      · rw [ite_eq_left h, ite_eq_left h.symm]
        ring
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
        ring
    rw [e]
    ring
  have hen : ∀ (X : HadamardSpace) (f : V → X), energy μ f ≤ β * energy α f := by
    intro X f
    have hDf : Realizable fun x y => dist (f x) (f y) ^ 2 := ⟨X, f, fun _ _ => rfl⟩
    rw [energy_eq_expect]
    refine (hwD _ hDf).trans (le_of_eq ?_)
    rw [← hsD _ fun x y => by rw [dist_comm], energy, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [α]
    split_ifs with h
    · rw [h, dist_self, hsdiag]
      ring
    · field_simp
      ring
  have hcomp := hC V μ α β hμ hαlaw hβ0.le hen
  rw [hαsymm] at hcomp
  have hHα : condEntropy α ≤ 1 + S / β := by
    refine (condEntropy_le_of_kraft hαlaw (lengths c) fun x => kraft_lengths c x (hkraft x)).trans
      (le_of_eq ?_)
    have e : ∀ x y, α (x, y) * lengths c x y = α (x, y) + s x y * c x y / β := by
      intro x y
      simp only [α, lengths]
      by_cases h : x = y
      · subst h
        simp [hsdiag]
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
        ring
    simp only [e, Finset.sum_add_distrib, ← Finset.sum_div]
    rw [hsc, ← Fintype.sum_prod_type (f := α), hαlaw.2]
  have hS0 : 0 ≤ S := le_trans hW0 hWS
  have hfin : (1 + β) * (2 + S / β) ≤ 4 * (1 + S) := by
    have e : (1 + β) * (2 + S / β) = 2 + 2 * β + S + S / β := by
      field_simp
      ring
    have h1 : S / β ≤ S := div_le_self hS0 hβ1
    rw [e]
    linarith
  have hCβ : 0 ≤ C * (1 + β) := by positivity
  calc condEntropy μ ≤ C * (1 + β) * (1 + condEntropy α) := hcomp
    _ ≤ C * (1 + β) * (2 + S / β) := by
        refine mul_le_mul_of_nonneg_left ?_ hCβ
        linarith
    _ = C * ((1 + β) * (2 + S / β)) := by ring
    _ ≤ C * (4 * (1 + S)) := mul_le_mul_of_nonneg_left hfin hCpos.le
    _ ≤ 4 * C * (1 + M) + ε := by
        have h1 : S < M + ε / (4 * C) := hwc
        have h2 : C * (4 * (1 + S)) = 4 * C * (1 + S) := by ring
        rw [h2]
        have h3 : 4 * C * S ≤ 4 * C * (M + ε / (4 * C)) :=
          mul_le_mul_of_nonneg_left h1.le (by positivity)
        have h4 : 4 * C * (M + ε / (4 * C)) = 4 * C * M + ε := by
          field_simp
        nlinarith

end Uniform

end

end B0039
