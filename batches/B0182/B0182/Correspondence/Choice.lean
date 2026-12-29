module

public import B0182.Correspondence.Pattern
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace B0182

open Finset
open scoped BigOperators Classical

section Choice

variable {G : Type*} [AddCommGroup G] [Fintype G] {m : ℕ}

def restrictHom {N L : ℕ} (hNL : N ≤ L) : (Fin L → G) →+ (Fin N → G) where
  toFun h i := h (Fin.castLE hNL i)
  map_zero' := rfl
  map_add' _ _ := rfl

omit [Fintype G] in
theorem restrictHom_surjective {N L : ℕ} (hNL : N ≤ L) :
    Function.Surjective (restrictHom (G := G) hNL) := fun g =>
  ⟨fun i => if hi : (i : ℕ) < N then g ⟨i, hi⟩ else 0, funext fun i => by
    simp [restrictHom, i.2]⟩

theorem expect_comp_restrict {N L : ℕ} (hNL : N ≤ L) (φ : (Fin N → G) → ℝ) :
    𝔼 h : Fin L → G, φ (fun i => h (Fin.castLE hNL i)) = 𝔼 h, φ h :=
  B0057.expect_comp_surjective (restrictHom hNL) (restrictHom_surjective hNL) φ

noncomputable def samplingError [NeZero m] (s : ℕ) {t n : ℕ} (f : G → ℂ)
    (F : ((Fin t → ZMod m) → ℂ) → ℂ) (h : Fin (t + n) → G) : ℝ :=
  ‖sampledCubeAverage s f F (fun i => h (Fin.castAdd n i)) (fun i => h (Fin.natAdd t i)) -
    patternCubeAverage s f F (fun i => h (Fin.castAdd n i))‖

noncomputable def samplingBound (m s n : ℕ) : ℝ :=
  4 * ∑ p ∈ m.primeFactors, ((s + s : ℕ) : ℝ) * p ^ (s + s) / p ^ n

theorem expect_samplingError_gt_le [NeZero m] (hG : ∀ g : G, m • g = 0) (s : ℕ) {t n : ℕ}
    (ht : 0 < t) {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    {F : ((Fin t → ZMod m) → ℂ) → ℂ} (hF : ∀ v, (∀ a, ‖v a‖ ≤ 1) → ‖F v‖ ≤ 1) :
    𝔼 h : Fin (t + n) → G, (if 1 / (t : ℝ) < samplingError s f F h then (1 : ℝ) else 0) ≤
      (t : ℝ) ^ 2 * samplingBound m s n := by
  have htR : (0 : ℝ) < t := Nat.cast_pos.2 ht
  rw [← B0057.AffineInvariantFamily.expect_append_eq]
  simp only [samplingError, Fin.append_left, Fin.append_right]
  refine (expect_le_expect fun a _ => ?_).trans_eq (Fintype.expect_const _)
  refine (expect_ite_lt_norm_le _ (by positivity)).trans ?_
  rw [div_le_iff₀ (by positivity)]
  refine (expect_norm_sq_sampledCubeAverage_sub_le (n := n) hG s hf hF a).trans_eq ?_
  rw [samplingBound]
  field_simp

def IsSampling [NeZero m] (a : ℕ → ℕ) (S : Finset ℕ)
    (net : (t : ℕ) → Finset (((Fin t → ZMod m) → ℂ) → ℂ)) (f : G → ℂ) {L : ℕ}
    (h : Fin L → G) : Prop :=
  ∀ t n, 1 ≤ t → a t ≤ n → ∀ hle : t + n ≤ L, ∀ s ∈ S, ∀ F ∈ net t,
    samplingError s f F (fun i => h (Fin.castLE hle i)) ≤ 1 / t

noncomputable def samplingIndicator [NeZero m] (a : ℕ → ℕ) (f : G → ℂ) {L : ℕ}
    (t n s : ℕ) (F : ((Fin t → ZMod m) → ℂ) → ℂ) (h : Fin L → G) : ℝ :=
  if hc : 1 ≤ t ∧ a t ≤ n ∧ t + n ≤ L then
    (if 1 / (t : ℝ) < samplingError s f F (fun i => h (Fin.castLE hc.2.2 i)) then 1 else 0)
  else 0

theorem samplingIndicator_nonneg [NeZero m] (a : ℕ → ℕ) (f : G → ℂ) {L : ℕ} (t n s : ℕ)
    (F : ((Fin t → ZMod m) → ℂ) → ℂ) (h : Fin L → G) : 0 ≤ samplingIndicator a f t n s F h := by
  unfold samplingIndicator
  split_ifs <;> norm_num

theorem not_isSampling_le [NeZero m] (a : ℕ → ℕ) (S : Finset ℕ)
    (net : (t : ℕ) → Finset (((Fin t → ZMod m) → ℂ) → ℂ)) (f : G → ℂ) {L : ℕ}
    (h : Fin L → G) :
    (if IsSampling a S net f h then (0 : ℝ) else 1) ≤
      ∑ t ∈ range (L + 1), ∑ n ∈ range (L + 1), ∑ s ∈ S, ∑ F ∈ net t,
        samplingIndicator a f t n s F h := by
  have h0 : ∀ t ∈ range (L + 1), 0 ≤ ∑ n ∈ range (L + 1), ∑ s ∈ S, ∑ F ∈ net t,
      samplingIndicator a f t n s F h := fun t _ => sum_nonneg fun n _ => sum_nonneg fun s _ =>
    sum_nonneg fun F _ => samplingIndicator_nonneg a f t n s F h
  split_ifs with hs
  · exact sum_nonneg h0
  · simp only [IsSampling, not_forall, not_le] at hs
    obtain ⟨t, n, ht, han, hle, s, hsS, F, hF, hlt⟩ := hs
    have hval : samplingIndicator a f t n s F h = 1 := by
      unfold samplingIndicator
      rw [dite_eq_left ⟨ht, han, hle⟩, ite_eq_left hlt]
    have hmt : t ∈ range (L + 1) := mem_range.2 (by omega)
    have hmn : n ∈ range (L + 1) := mem_range.2 (by omega)
    refine le_trans ?_ (single_le_sum h0 hmt)
    refine le_trans ?_ (single_le_sum (fun n _ => sum_nonneg fun s _ => sum_nonneg fun F _ =>
      samplingIndicator_nonneg a f t n s F h) hmn)
    refine le_trans ?_ (single_le_sum (fun s _ => sum_nonneg fun F _ =>
      samplingIndicator_nonneg a f t n s F h) hsS)
    refine le_trans ?_ (single_le_sum (fun F _ => samplingIndicator_nonneg a f t n s F h) hF)
    rw [hval]

theorem expect_samplingIndicator_le [NeZero m] (hG : ∀ g : G, m • g = 0) (a : ℕ → ℕ)
    {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) {L : ℕ} (t n s : ℕ) {F : ((Fin t → ZMod m) → ℂ) → ℂ}
    (hF : ∀ v, (∀ a, ‖v a‖ ≤ 1) → ‖F v‖ ≤ 1) :
    𝔼 h : Fin L → G, samplingIndicator a f t n s F h ≤
      if 1 ≤ t ∧ a t ≤ n ∧ t + n ≤ L then (t : ℝ) ^ 2 * samplingBound m s n else 0 := by
  by_cases hc : 1 ≤ t ∧ a t ≤ n ∧ t + n ≤ L
  · rw [ite_eq_left hc]
    have e : ∀ h : Fin L → G, samplingIndicator a f t n s F h =
        (fun h' : Fin (t + n) → G => if 1 / (t : ℝ) < samplingError s f F h' then (1 : ℝ) else 0)
          (fun i => h (Fin.castLE hc.2.2 i)) := fun h => by
      unfold samplingIndicator
      rw [dite_eq_left hc]
    calc 𝔼 h : Fin L → G, samplingIndicator a f t n s F h
        = 𝔼 h : Fin L → G, (fun h' : Fin (t + n) → G =>
            if 1 / (t : ℝ) < samplingError s f F h' then (1 : ℝ) else 0)
              (fun i => h (Fin.castLE hc.2.2 i)) := expect_congr rfl fun h _ => e h
      _ = 𝔼 h' : Fin (t + n) → G, if 1 / (t : ℝ) < samplingError s f F h' then (1 : ℝ) else 0 :=
          expect_comp_restrict hc.2.2
            (fun h' => if 1 / (t : ℝ) < samplingError s f F h' then (1 : ℝ) else 0)
      _ ≤ _ := expect_samplingError_gt_le hG s hc.1 hf hF
  · rw [ite_eq_right hc]
    refine (expect_le_expect fun h _ => ?_).trans_eq (Fintype.expect_const (0 : ℝ))
    unfold samplingIndicator
    rw [dite_eq_right hc]

theorem expect_not_isSampling_le [NeZero m] (hG : ∀ g : G, m • g = 0) (a : ℕ → ℕ)
    (S : Finset ℕ) (net : (t : ℕ) → Finset (((Fin t → ZMod m) → ℂ) → ℂ))
    (hnet : ∀ t, ∀ F ∈ net t, ∀ v, (∀ a, ‖v a‖ ≤ 1) → ‖F v‖ ≤ 1)
    {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (L : ℕ) :
    𝔼 h : Fin L → G, (if IsSampling a S net f h then (0 : ℝ) else 1) ≤
      ∑ t ∈ range (L + 1), ∑ n ∈ range (L + 1),
        if 1 ≤ t ∧ a t ≤ n ∧ t + n ≤ L then
          ∑ s ∈ S, ((net t).card : ℝ) * ((t : ℝ) ^ 2 * samplingBound m s n) else 0 := by
  refine (expect_le_expect fun h _ => not_isSampling_le a S net f h).trans ?_
  rw [expect_sum_comm]
  refine sum_le_sum fun t _ => ?_
  rw [expect_sum_comm]
  refine sum_le_sum fun n _ => ?_
  rw [expect_sum_comm]
  by_cases hc : 1 ≤ t ∧ a t ≤ n ∧ t + n ≤ L
  · rw [ite_eq_left hc]
    refine sum_le_sum fun s _ => ?_
    rw [expect_sum_comm]
    refine (sum_le_sum fun F hF => (expect_samplingIndicator_le hG a hf t n s
      (hnet t F hF)).trans_eq (ite_eq_left hc)).trans_eq ?_
    rw [sum_const, nsmul_eq_mul]
  · rw [ite_eq_right hc]
    refine (sum_le_sum fun s _ => ?_).trans_eq sum_const_zero
    rw [expect_sum_comm]
    exact (sum_le_sum fun F hF => (expect_samplingIndicator_le hG a hf t n s
      (hnet t F hF)).trans_eq (ite_eq_right hc)).trans_eq sum_const_zero

noncomputable def samplingConst (m s : ℕ) : ℝ :=
  4 * ∑ p ∈ m.primeFactors, ((s + s : ℕ) : ℝ) * p ^ (s + s)

theorem samplingConst_nonneg (m s : ℕ) : 0 ≤ samplingConst m s := by
  unfold samplingConst
  positivity

theorem samplingBound_le (m s n : ℕ) : samplingBound m s n ≤ samplingConst m s / 2 ^ n := by
  rw [samplingBound, samplingConst, mul_div_assoc, sum_div]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun p hp => ?_) (by norm_num)
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  gcongr

theorem sum_range_ite_le_pow_half (a M : ℕ) :
    ∑ n ∈ range M, (if a ≤ n then (1 / 2 : ℝ) ^ n else 0) ≤ 2 * (1 / 2) ^ a := by
  rw [← sum_filter]
  have e : (range M).filter (fun n => a ≤ n) = Ico a M := by
    ext n
    simp only [mem_filter, mem_range, mem_Ico]
    exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  rw [e, sum_Ico_eq_sum_range]
  simp only [pow_add]
  calc ∑ k ∈ range (M - a), (1 / 2 : ℝ) ^ a * (1 / 2) ^ k
      = (1 / 2 : ℝ) ^ a * ∑ k ∈ range (M - a), (1 / 2 : ℝ) ^ k := by rw [mul_sum]
    _ ≤ (1 / 2 : ℝ) ^ a * 2 := by
        gcongr
        exact sum_geometric_two_le _
    _ = 2 * (1 / 2) ^ a := by ring

theorem sampling_sum_le (S : Finset ℕ) (net : (t : ℕ) → Finset (((Fin t → ZMod m) → ℂ) → ℂ))
    (a : ℕ → ℕ) (ha : ∀ t, (∑ s ∈ S, ((net t).card : ℝ) * ((t : ℝ) ^ 2 * samplingConst m s)) *
      2 ^ (t + 4) ≤ 2 ^ a t) (L : ℕ) :
    ∑ t ∈ range (L + 1), ∑ n ∈ range (L + 1),
      (if 1 ≤ t ∧ a t ≤ n ∧ t + n ≤ L then
        ∑ s ∈ S, ((net t).card : ℝ) * ((t : ℝ) ^ 2 * samplingBound m s n) else 0) ≤ 1 / 4 := by
  set c : ℕ → ℝ := fun t => ∑ s ∈ S, ((net t).card : ℝ) * ((t : ℝ) ^ 2 * samplingConst m s)
    with hc
  have hc0 : ∀ t, 0 ≤ c t := fun t => sum_nonneg fun s _ =>
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) (samplingConst_nonneg m s))
  have step : ∀ t n, (if 1 ≤ t ∧ a t ≤ n ∧ t + n ≤ L then
      ∑ s ∈ S, ((net t).card : ℝ) * ((t : ℝ) ^ 2 * samplingBound m s n) else 0) ≤
        c t * (if a t ≤ n then (1 / 2 : ℝ) ^ n else 0) := by
    intro t n
    by_cases h1 : 1 ≤ t ∧ a t ≤ n ∧ t + n ≤ L
    · rw [ite_eq_left h1, ite_eq_left h1.2.1, hc, sum_mul]
      refine sum_le_sum fun s _ => ?_
      have hb := samplingBound_le m s n
      calc ((net t).card : ℝ) * ((t : ℝ) ^ 2 * samplingBound m s n)
          ≤ ((net t).card : ℝ) * ((t : ℝ) ^ 2 * (samplingConst m s / 2 ^ n)) := by gcongr
        _ = ((net t).card : ℝ) * ((t : ℝ) ^ 2 * samplingConst m s) * (1 / 2) ^ n := by
            rw [one_div_pow]
            ring
    · rw [ite_eq_right h1]
      exact mul_nonneg (hc0 t) (by split_ifs <;> positivity)
  calc _ ≤ ∑ t ∈ range (L + 1), ∑ n ∈ range (L + 1),
        c t * (if a t ≤ n then (1 / 2 : ℝ) ^ n else 0) :=
        sum_le_sum fun t _ => sum_le_sum fun n _ => step t n
    _ = ∑ t ∈ range (L + 1), c t * ∑ n ∈ range (L + 1),
        (if a t ≤ n then (1 / 2 : ℝ) ^ n else 0) := by simp only [mul_sum]
    _ ≤ ∑ t ∈ range (L + 1), c t * (2 * (1 / 2) ^ a t) :=
        sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (sum_range_ite_le_pow_half _ _) (hc0 t)
    _ ≤ ∑ t ∈ range (L + 1), (1 / 8 : ℝ) * (1 / 2) ^ t := by
        refine sum_le_sum fun t _ => ?_
        have key : c t * 2 ^ (t + 4) ≤ 2 ^ a t := ha t
        have h2 : ((1 : ℝ) / 2) ^ t * 2 ^ t = 1 := by
          rw [← mul_pow]
          norm_num
        have h3 : (2 : ℝ) ^ a t * (1 / 2) ^ a t = 1 := by
          rw [← mul_pow]
          norm_num
        calc c t * (2 * (1 / 2) ^ a t)
            = c t * 2 ^ (t + 4) * (1 / 2) ^ a t * ((1 / 8 : ℝ) * (1 / 2) ^ t) := by
              linear_combination (-2 * c t * (1 / 2 : ℝ) ^ a t) * h2
          _ ≤ 2 ^ a t * (1 / 2) ^ a t * ((1 / 8 : ℝ) * (1 / 2) ^ t) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right key (by positivity))
                (by positivity)
          _ = (1 / 8 : ℝ) * (1 / 2) ^ t := by rw [h3, one_mul]
    _ = (1 / 8 : ℝ) * ∑ t ∈ range (L + 1), (1 / 2 : ℝ) ^ t := by rw [mul_sum]
    _ ≤ (1 / 8 : ℝ) * 2 := by
        gcongr
        exact sum_geometric_two_le _
    _ = 1 / 4 := by norm_num

theorem exists_samplingThreshold (c : ℕ → ℝ) : ∃ a : ℕ → ℕ, ∀ t, c t * 2 ^ (t + 4) ≤ 2 ^ a t :=
  ⟨fun t => Classical.choose (pow_unbounded_of_one_lt (c t * 2 ^ (t + 4)) one_lt_two),
    fun t => (Classical.choose_spec (pow_unbounded_of_one_lt (c t * 2 ^ (t + 4))
      (one_lt_two : (1 : ℝ) < 2))).le⟩

theorem exists_isSampling_threshold (m : ℕ) [NeZero m] (S : Finset ℕ)
    (net : (t : ℕ) → Finset (((Fin t → ZMod m) → ℂ) → ℂ))
    (hnet : ∀ t, ∀ F ∈ net t, ∀ v, (∀ a, ‖v a‖ ≤ 1) → ‖F v‖ ≤ 1) :
    ∃ a : ℕ → ℕ, ∀ (G : Type*) [AddCommGroup G] [Fintype G], (∀ g : G, m • g = 0) →
      ∀ f : G → ℂ, (∀ x, ‖f x‖ ≤ 1) → ∀ L : ℕ,
        𝔼 h : Fin L → G, (if IsSampling a S net f h then (0 : ℝ) else 1) ≤ 1 / 4 := by
  obtain ⟨a, ha⟩ := exists_samplingThreshold fun t =>
    ∑ s ∈ S, ((net t).card : ℝ) * ((t : ℝ) ^ 2 * samplingConst m s)
  exact ⟨a, fun G _ _ hG f hf L =>
    (expect_not_isSampling_le hG a S net hnet hf L).trans (sampling_sum_le S net a ha L)⟩

end Choice

end B0182
