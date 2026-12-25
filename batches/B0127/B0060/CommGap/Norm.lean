module

public import B0060.CommGap.Blocks

@[expose] public section

namespace B0060

open Statements

universe u

variable {σ : Signature} {X A : Struct σ} {orac : Bool}

theorem maxComm_nonneg {α β : Type} [Fintype α] [Fintype β] {𝒜 : Type*} [NormedRing 𝒜]
    (p : α → β → 𝒜) : 0 ≤ maxComm p :=
  NNReal.coe_nonneg _

theorem norm_comm_le_maxComm {α β : Type} [Fintype α] [Fintype β] {𝒜 : Type*} [NormedRing 𝒜]
    (p : α → β → 𝒜) (x : α) (a : β) (y : α) (b : β) :
    ‖p x a * p y b - p y b * p x a‖ ≤ maxComm p := by
  have h := Finset.le_sup (f := fun q : (α × β) × (α × β) =>
    ‖p q.1.1 q.1.2 * p q.2.1 q.2.2 - p q.2.1 q.2.2 * p q.1.1 q.1.2‖₊)
    (Finset.mem_univ ((x, a), (y, b)))
  exact NNReal.coe_le_coe.mpr h

theorem maxComm_le {α β : Type} [Fintype α] [Fintype β] {𝒜 : Type*} [NormedRing 𝒜]
    (p : α → β → 𝒜) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x a y b, ‖p x a * p y b - p y b * p x a‖ ≤ B) : maxComm p ≤ B := by
  have hs : (Finset.univ : Finset ((α × β) × (α × β))).sup (fun q =>
      ‖p q.1.1 q.1.2 * p q.2.1 q.2.2 - p q.2.1 q.2.2 * p q.1.1 q.1.2‖₊) ≤ Real.toNNReal B :=
    Finset.sup_le fun q _ => by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal B hB]
      exact h q.1.1 q.1.2 q.2.1 q.2.2
  have h2 := NNReal.coe_le_coe.mpr hs
  rw [Real.coe_toNNReal B hB] at h2
  exact h2

theorem norm_intCast_le_abs {𝒜 : Type*} [CStarAlgebra 𝒜] (r : ℤ) : ‖(r : 𝒜)‖ ≤ |(r : ℝ)| := by
  rw [← zsmul_one]
  calc ‖r • (1 : 𝒜)‖ ≤ ‖r‖ * ‖(1 : 𝒜)‖ := norm_zsmul_le r 1
    _ ≤ ‖r‖ * 1 := mul_le_mul_of_nonneg_left (IsStarProjection.norm_le _ (IsStarProjection.one 𝒜))
        (norm_nonneg _)
    _ = |(r : ℝ)| := by rw [mul_one, Int.norm_eq_abs]

theorem norm_rep_le (d : DAlg orac X A) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (𝒜 : Type u) [CStarAlgebra 𝒜] (h : X.Dom → A.Dom → 𝒜) (hh : IsQHom orac X A h),
      ‖DAlg.rep h hh d‖ ≤ K := by
  induction d using DAlg.induction with
  | algebraMap r =>
    refine ⟨|(r : ℝ)|, abs_nonneg _, fun 𝒜 _ h hh => ?_⟩
    have h1 : DAlg.rep h hh (algebraMap ℤ (DAlg orac X A) r) = algebraMap ℤ 𝒜 r :=
      (RingQuot.liftAlgHom ℤ _).commutes r
    rw [h1, algebraMap_int_eq, eq_intCast]
    exact norm_intCast_le_abs r
  | gen x a =>
    refine ⟨1, zero_le_one, fun 𝒜 _ h hh => ?_⟩
    rw [DAlg.rep_gen]
    exact IsStarProjection.norm_le _ (hh.proj x a)
  | mul a b ha hb =>
    obtain ⟨Ka, hKa0, hKa⟩ := ha
    obtain ⟨Kb, hKb0, hKb⟩ := hb
    refine ⟨Ka * Kb, mul_nonneg hKa0 hKb0, fun 𝒜 _ h hh => ?_⟩
    rw [map_mul]
    exact (norm_mul_le _ _).trans (mul_le_mul (hKa 𝒜 h hh) (hKb 𝒜 h hh) (norm_nonneg _) hKa0)
  | add a b ha hb =>
    obtain ⟨Ka, hKa0, hKa⟩ := ha
    obtain ⟨Kb, hKb0, hKb⟩ := hb
    refine ⟨Ka + Kb, add_nonneg hKa0 hKb0, fun 𝒜 _ h hh => ?_⟩
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (hKa 𝒜 h hh) (hKb 𝒜 h hh))

theorem norm_rep_le_of_mem_span (n : ℕ) {S : Set (DAlg orac X A)} {l : DAlg orac X A}
    (hl : l ∈ TwoSidedIdeal.span S)
    (hS : ∀ c ∈ S, ∃ K : ℝ, 0 ≤ K ∧
      ∀ (𝒜 : Type u) [CStarAlgebra 𝒜] (h : X.Dom → A.Dom → 𝒜) (hh : IsQHom orac X A h),
        ‖DAlg.rep h hh c‖ ≤ K * maxComm h ^ n) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (𝒜 : Type u) [CStarAlgebra 𝒜] (h : X.Dom → A.Dom → 𝒜) (hh : IsQHom orac X A h),
        ‖DAlg.rep h hh l‖ ≤ K * maxComm h ^ n := by
  induction hl using TwoSidedIdeal.span_induction with
  | mem c hc => exact hS c hc
  | zero => exact ⟨0, le_refl 0, fun 𝒜 _ h hh => by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨Ka, hKa0, hKa⟩ := ha
    obtain ⟨Kb, hKb0, hKb⟩ := hb
    refine ⟨Ka + Kb, add_nonneg hKa0 hKb0, fun 𝒜 _ h hh => ?_⟩
    rw [map_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hKa 𝒜 h hh) (hKb 𝒜 h hh))
  | neg a _ ha =>
    obtain ⟨K, hK0, hK⟩ := ha
    exact ⟨K, hK0, fun 𝒜 _ h hh => by rw [map_neg, norm_neg]; exact hK 𝒜 h hh⟩
  | left_absorb d a _ ha =>
    obtain ⟨K, hK0, hK⟩ := ha
    obtain ⟨Kd, hKd0, hKd⟩ := norm_rep_le.{u} d
    refine ⟨Kd * K, mul_nonneg hKd0 hK0, fun 𝒜 _ h hh => ?_⟩
    rw [map_mul, mul_assoc]
    exact (norm_mul_le _ _).trans (mul_le_mul (hKd 𝒜 h hh) (hK 𝒜 h hh) (norm_nonneg _) hKd0)
  | right_absorb d a _ ha =>
    obtain ⟨K, hK0, hK⟩ := ha
    obtain ⟨Kd, hKd0, hKd⟩ := norm_rep_le.{u} d
    refine ⟨K * Kd, mul_nonneg hK0 hKd0, fun 𝒜 _ h hh => ?_⟩
    rw [map_mul, mul_right_comm]
    exact (norm_mul_le _ _).trans (mul_le_mul (hK 𝒜 h hh) (hKd 𝒜 h hh) (norm_nonneg _)
      (mul_nonneg hK0 (pow_nonneg (maxComm_nonneg h) n)))

theorem norm_rep_le_of_mem_commIdeal (l : DAlg orac X A) (hl : l ∈ commIdeal orac X A) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (𝒜 : Type u) [CStarAlgebra 𝒜] (h : X.Dom → A.Dom → 𝒜) (hh : IsQHom orac X A h),
        ‖DAlg.rep h hh l‖ ≤ K * maxComm h ^ 1 := by
  refine norm_rep_le_of_mem_span 1 hl fun c hc => ?_
  obtain ⟨x, a, y, b, rfl⟩ := hc
  refine ⟨1, zero_le_one, fun 𝒜 _ h hh => ?_⟩
  rw [one_mul, pow_one, map_sub, map_mul, map_mul, DAlg.rep_gen, DAlg.rep_gen]
  exact norm_comm_le_maxComm h x a y b

theorem norm_rep_le_of_mem_sq (m : DAlg orac X A) (hm : m ∈ idealSq (commIdeal orac X A)) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (𝒜 : Type u) [CStarAlgebra 𝒜] (h : X.Dom → A.Dom → 𝒜) (hh : IsQHom orac X A h),
        ‖DAlg.rep h hh m‖ ≤ K * maxComm h ^ 2 := by
  refine norm_rep_le_of_mem_span 2 hm fun c hc => ?_
  obtain ⟨l, hl, l', hl', rfl⟩ := hc
  obtain ⟨K, hK0, hK⟩ := norm_rep_le_of_mem_commIdeal.{u} l hl
  obtain ⟨K', hK'0, hK'⟩ := norm_rep_le_of_mem_commIdeal.{u} l' hl'
  refine ⟨K * K', mul_nonneg hK0 hK'0, fun 𝒜 _ h hh => ?_⟩
  rw [map_mul]
  calc ‖DAlg.rep h hh l * DAlg.rep h hh l'‖ ≤ ‖DAlg.rep h hh l‖ * ‖DAlg.rep h hh l'‖ :=
        norm_mul_le _ _
    _ ≤ (K * maxComm h ^ 1) * (K' * maxComm h ^ 1) := mul_le_mul (hK 𝒜 h hh) (hK' 𝒜 h hh)
        (norm_nonneg _) (mul_nonneg hK0 (pow_nonneg (maxComm_nonneg h) 1))
    _ = K * K' * maxComm h ^ 2 := by ring

theorem gap_of_eq_sq (hL : commIdeal orac X A = idealSq (commIdeal orac X A)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (𝒜 : Type u) [CStarAlgebra 𝒜] (h : X.Dom → A.Dom → 𝒜),
      IsQHom orac X A h → maxComm h ≤ C * maxComm h ^ 2 := by
  have hK : ∀ q : (X.Dom × A.Dom) × (X.Dom × A.Dom), ∃ K : ℝ, 0 ≤ K ∧
      ∀ (𝒜 : Type u) [CStarAlgebra 𝒜] (h : X.Dom → A.Dom → 𝒜) (hh : IsQHom orac X A h),
        ‖DAlg.rep h hh (cg orac X A q.1.1 q.1.2 q.2.1 q.2.2)‖ ≤ K * maxComm h ^ 2 :=
    fun q => norm_rep_le_of_mem_sq.{u} _ (hL ▸ cg_mem q.1.1 q.1.2 q.2.1 q.2.2)
  choose K hK0 hK using hK
  have hS : 0 ≤ ∑ q, K q := Finset.sum_nonneg fun q _ => hK0 q
  refine ⟨1 + ∑ q, K q, by linarith, fun 𝒜 _ h hh => ?_⟩
  refine maxComm_le h (mul_nonneg (by linarith) (sq_nonneg _)) fun x a y b => ?_
  have h1 := hK ((x, a), (y, b)) 𝒜 h hh
  rw [cg, map_sub, map_mul, map_mul, DAlg.rep_gen, DAlg.rep_gen] at h1
  have h2 : K ((x, a), (y, b)) ≤ 1 + ∑ q, K q := by
    have := Finset.single_le_sum (fun q _ => hK0 q) (Finset.mem_univ ((x, a), (y, b)))
    linarith
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))

end B0060
