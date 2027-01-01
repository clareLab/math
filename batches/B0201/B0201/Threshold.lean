module

public import B0201.Necklace
public import B0184.Verify

@[expose] public section

noncomputable section

namespace B0201

open B0184 Finset Real Classical

section Independence

variable {Ω α β : Type} [Fintype Ω] {μ : Ω → ℝ}

theorem sum_mul_div_pair_le_one (hμ : IsLaw μ) (f : Ω → α) (g : Ω → β) :
    ∑ ω, μ ω * (law μ f (f ω) * law μ g (g ω) / law μ (fun ω => (f ω, g ω)) (f ω, g ω)) ≤ 1 := by
  have h := sum_mul_div_law hμ.1 (fun ω => (f ω, g ω)) (fun p => law μ f p.1 * law μ g p.2)
  simp only at h
  rw [h]
  calc ∑ p ∈ supportImage μ (fun ω => (f ω, g ω)), law μ f p.1 * law μ g p.2
      ≤ ∑ p ∈ supportImage μ f ×ˢ supportImage μ g, law μ f p.1 * law μ g p.2 := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ =>
          mul_nonneg (law_nonneg hμ.1 _ _) (law_nonneg hμ.1 _ _)
        intro p hp
        obtain ⟨ω, hω, rfl⟩ := mem_supportImage.1 hp
        exact mem_product.2 ⟨mem_supportImage.2 ⟨ω, hω, rfl⟩, mem_supportImage.2 ⟨ω, hω, rfl⟩⟩
    _ = 1 := by rw [sum_product, ← sum_mul_sum, sum_law hμ, sum_law hμ, one_mul]

theorem law_pair_of_mutualInfo_eq_zero (hμ : IsLaw μ) (f : Ω → α) (g : Ω → β)
    (h : mutualInfo μ f g = 0) {ω₀ : Ω} (hω₀ : 0 < μ ω₀) :
    law μ (fun ω => (f ω, g ω)) (f ω₀, g ω₀) = law μ f (f ω₀) * law μ g (g ω₀) := by
  by_contra hne
  let F : Ω → ℝ := fun ω => law μ (fun ω => (f ω, g ω)) (f ω, g ω)
  let G : Ω → ℝ := fun ω => law μ f (f ω) * law μ g (g ω)
  have hF : ∀ ω, 0 < μ ω → 0 < F ω := fun ω hω => law_pos hμ.1 (fun ω => (f ω, g ω)) hω
  have hG : ∀ ω, 0 < μ ω → 0 < G ω := fun ω hω =>
    mul_pos (law_pos hμ.1 f hω) (law_pos hμ.1 g hω)
  have hle : ∀ ω ∈ univ, μ ω * log (G ω / F ω) ≤ μ ω * (G ω / F ω - 1) := by
    intro ω _
    rcases (hμ.1 ω).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos (hG ω h0) (hF ω h0))) h0.le
  have hlt : μ ω₀ * log (G ω₀ / F ω₀) < μ ω₀ * (G ω₀ / F ω₀ - 1) := by
    refine mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos
      (div_pos (hG ω₀ hω₀) (hF ω₀ hω₀)) fun he => hne ?_) hω₀
    have := (div_eq_one_iff_eq (hF ω₀ hω₀).ne').1 he
    exact this.symm
  have hs := sum_lt_sum hle ⟨ω₀, mem_univ _, hlt⟩
  have h1 := sum_mul_div_pair_le_one hμ f g
  have e1 : ∑ ω, μ ω * (G ω / F ω - 1) = ∑ ω, μ ω * (G ω / F ω) - 1 := by
    simp only [mul_sub, mul_one, sum_sub_distrib, hμ.2]
  have e2 : mutualInfo μ f g = -∑ ω, μ ω * log (G ω / F ω) := by
    rw [mutualInfo_eq hμ.1, ← sum_neg_distrib]
    refine sum_congr rfl fun ω _ => ?_
    rw [log_div_rev]
    ring
  have h1' : ∑ ω, μ ω * (G ω / F ω) ≤ 1 := h1
  linarith

end Independence

section BitLaw

variable {ε : ℝ}

theorem erasure_transpose (ε : ℝ) : transpose (erasure ε) = erasure ε := by
  funext z
  obtain ⟨a, b⟩ := z
  cases a <;> cases b <;> rfl

theorem isLaw_erasure (h0 : 0 < ε) (h1 : ε < 1) : IsLaw (erasure ε) := by
  refine ⟨fun z => ?_, ?_⟩
  · obtain ⟨a, b⟩ := z
    cases a <;> cases b <;> simp only [erasure] <;> linarith
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool, erasure]
    ring

theorem law_bool_first_pair (Q : Bool × Bool × Bool → ℝ) (a b : Bool) :
    law Q (fun z => (z.1, z.2.1)) (a, b) = Q (a, b, false) + Q (a, b, true) := by
  simp only [law_def, sum_filter, Fintype.sum_prod_type, Fintype.sum_bool, Prod.mk.injEq]
  cases a <;> cases b <;> simp <;> ring

theorem law_bool_third_pair (Q : Bool × Bool × Bool → ℝ) (a b : Bool) :
    law Q (fun z => (z.1, z.2.2)) (a, b) = Q (a, false, b) + Q (a, true, b) := by
  simp only [law_def, sum_filter, Fintype.sum_prod_type, Fintype.sum_bool, Prod.mk.injEq]
  cases a <;> cases b <;> simp <;> ring

theorem law_bool_second_pair (Q : Bool × Bool × Bool → ℝ) (a b : Bool) :
    law Q (fun z => (z.2.1, z.2.2)) (a, b) = Q (false, a, b) + Q (true, a, b) := by
  simp only [law_def, sum_filter, Fintype.sum_prod_type, Fintype.sum_bool, Prod.mk.injEq]
  cases a <;> cases b <;> simp <;> ring

theorem rowMass_erasure_false : rowMass (erasure ε) false = (1 + ε) / 2 := by
  simp only [rowMass, Fintype.sum_bool, erasure]
  ring

theorem rowMass_erasure_true : rowMass (erasure ε) true = (1 - ε) / 2 := by
  simp only [rowMass, Fintype.sum_bool, erasure]
  ring

theorem sqrt_five_sub_two_le_of (h0 : 0 < ε) (h : 2 * (1 - ε) ≤ (1 + ε) ^ 2) : √5 - 2 ≤ ε := by
  have h5 : √5 ≤ ε + 2 := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  linarith

theorem le_of_sqrt_five_sub_two_le (h0 : 0 < ε) (h : √5 - 2 ≤ ε) : 2 * (1 - ε) ≤ (1 + ε) ^ 2 := by
  have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hs := Real.sqrt_nonneg 5
  nlinarith

theorem threshold_necessary (h0 : 0 < ε) (h1 : ε < 1) (hJ : rowCopyBound (erasure ε) = 0) :
    √5 - 2 ≤ ε := by
  have hP := isLaw_erasure h0 h1
  obtain ⟨Q, hQ, eQ⟩ := exists_copyCoupling_eq hP
  rw [hJ] at eQ
  have hq0 : Q (false, true, true) = 0 :=
    le_antisymm ((le_second hQ (false, true, true)).trans (le_of_eq rfl)) (hQ.1.1 _)
  have hq1 : Q (false, false, true) = (1 - ε) / 2 := by
    have := congrFun hQ.2.1 (false, true)
    rw [law_bool_third_pair, hq0] at this
    simpa [erasure] using this
  have hpos : 0 < Q (false, false, true) := by rw [hq1]; linarith
  have hind := law_pair_of_mutualInfo_eq_zero hQ.1 (fun z => z.1) (fun z => z.2.1) eQ hpos
  simp only at hind
  rw [law_bool_first_pair, law_first_eq hQ, law_second_eq hQ, rowMass_erasure_false, hq1] at hind
  have hnn := hQ.1.1 (false, false, false)
  apply sqrt_five_sub_two_le_of h0
  nlinarith

def thresholdCoupling (ε : ℝ) : Bool × Bool × Bool → ℝ
  | (false, false, false) => ((1 + ε) / 2) ^ 2 - (1 - ε) / 2
  | (false, false, true) => (1 - ε) / 2
  | (false, true, false) => (1 - ε) * (1 + ε) / 4
  | (true, false, false) => (1 - ε) * (1 + ε) / 4
  | (true, true, false) => ((1 - ε) / 2) ^ 2
  | _ => 0

theorem isCopyCoupling_thresholdCoupling (h0 : 0 < ε) (h1 : ε < 1) (h : √5 - 2 ≤ ε) :
    IsCopyCoupling (erasure ε) (thresholdCoupling ε) := by
  have hq := le_of_sqrt_five_sub_two_le h0 h
  refine ⟨⟨fun z => ?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨a, b, c⟩ := z
    cases a <;> cases b <;> cases c <;> simp only [thresholdCoupling] <;> nlinarith
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool, thresholdCoupling]
    ring
  · funext z
    obtain ⟨a, b⟩ := z
    rw [law_bool_third_pair]
    cases a <;> cases b <;> simp only [thresholdCoupling, erasure] <;> ring
  · funext z
    obtain ⟨a, b⟩ := z
    rw [law_bool_second_pair]
    cases a <;> cases b <;> simp only [thresholdCoupling, erasure] <;> ring

theorem copyInfo_thresholdCoupling (h0 : 0 < ε) (h1 : ε < 1) (h : √5 - 2 ≤ ε) :
    copyInfo (thresholdCoupling ε) = 0 := by
  have hQ := isCopyCoupling_thresholdCoupling h0 h1 h
  have hi : IndepPair (thresholdCoupling ε) (fun z => z.1) (fun z => z.2.1) := by
    intro a b
    rw [law_bool_first_pair, law_first_eq hQ, law_second_eq hQ]
    cases a <;> cases b <;>
      simp only [thresholdCoupling, rowMass_erasure_false, rowMass_erasure_true] <;> ring
  unfold copyInfo mutualInfo
  rw [entropy_pair_of_indep hQ.1.1 hi]
  ring

theorem copy_bound_threshold :
  ∀ ε : ℝ, 0 < ε → ε < 1 →
    colCopyBound (erasure ε) = rowCopyBound (erasure ε) ∧
    (rowCopyBound (erasure ε) = 0 ↔ √5 - 2 ≤ ε) ∧
    (√5 - 2 ≤ ε → ε < 1 / 2 → rowCopyBound (erasure ε) = 0 ∧ 0 < Tinf (erasure ε)) := by
  intro ε h0 h1
  have hP := isLaw_erasure h0 h1
  have hc : colCopyBound (erasure ε) = rowCopyBound (erasure ε) := by
    rw [colCopyBound, erasure_transpose]
  have hiff : rowCopyBound (erasure ε) = 0 ↔ √5 - 2 ≤ ε := by
    refine ⟨threshold_necessary h0 h1, fun h => le_antisymm ?_ (rowCopyBound_nonneg hP)⟩
    have := rowCopyBound_le (isCopyCoupling_thresholdCoupling h0 h1 h)
    rwa [copyInfo_thresholdCoupling h0 h1 h] at this
  refine ⟨hc, hiff, fun h h2 => ⟨hiff.2 h, ?_⟩⟩
  exact ((B0184.R0478.2.2.1.2.2 ε h0 h1).2.2 h2).1

end BitLaw

end B0201
