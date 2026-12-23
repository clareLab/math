module

public import HNS.FiniteOrder
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.FieldSimp

/-!
# Matching cores along a permutation

`cores` is a family of pairwise disjoint finite sets, `typs ⊆ cores` the typical
ones, and `σ` a permutation of the ambient set.  Suppose each typical core `K`
has a forward partner `fwd K` and a backward partner `bwd K` among the cores,
with `σ` sending all but an `η` fraction of `K` into `fwd K` and `σ⁻¹` sending
all but an `η` fraction of `K` into `bwd K`.

Then `K ↦ fwd K`, on the typical cores whose forward partner is typical and
has `K` as its backward partner, is a near measure-preserving partial injection
for the weights `|K| / N`, with error `2 · (atypical mass) + 2η`.
-/

@[expose] public section

namespace HNS

open Finset

/-- Mass over the elements of a finset is a filtered sum. -/
theorem mass_coe_sort {α : Type*} (s : Finset α) (f : α → ℝ) (P : α → Prop) [DecidablePred P] :
    mass (fun ω : ↥s ↦ f ω) (fun ω ↦ P ω) = ∑ a ∈ s.filter P, f a := by
  classical
  unfold mass
  rw [Finset.sum_filter, ← Finset.sum_coe_sort s (fun a ↦ if P a then f a else 0)]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : P ω
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]

/-- Mass only depends on the weights where the predicate holds. -/
theorem mass_congr_fun {Ω : Type*} [Fintype Ω] {μ μ' : Ω → ℝ} {P : Ω → Prop}
    (h : ∀ ω, P ω → μ ω = μ' ω) : mass μ P = mass μ' P := by
  classical
  unfold mass
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hP : P ω
  · rw [ite_eq_left hP, ite_eq_left hP, h ω hP]
  · rw [ite_eq_right hP, ite_eq_right hP]

variable {W : Type*} [DecidableEq W]

/-- Subsets `O K ⊆ K` of pairwise disjoint sets that a permutation sends into `U`
have total size at most `|U|`. -/
theorem sum_card_overlap_le (σ : Equiv.Perm W) (I : Finset (Finset W))
    (hdisj : ∀ K ∈ I, ∀ D ∈ I, K ≠ D → Disjoint K D)
    (O : Finset W → Finset W) (hO : ∀ K ∈ I, O K ⊆ K) (U : Finset W)
    (hU : ∀ K ∈ I, ∀ x ∈ O K, σ x ∈ U) :
    ∑ K ∈ I, (O K).card ≤ U.card := by
  classical
  have hpd : (I : Set (Finset W)).PairwiseDisjoint O := by
    intro K hK D hD hne
    exact (hdisj K (Finset.mem_coe.mp hK) D (Finset.mem_coe.mp hD) hne).mono
      (hO K (Finset.mem_coe.mp hK)) (hO D (Finset.mem_coe.mp hD))
  rw [← Finset.card_biUnion hpd, ← Finset.card_image_of_injective _ σ.injective]
  apply Finset.card_le_card
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨K, hK, hxK⟩ := Finset.mem_biUnion.mp hx
  exact hU K hK x hxK

/-- If `σ` sends all but an `η` fraction of `K` outside `D`'s complement, the
overlap has at least `(1 - η) |K|` points. -/
theorem overlap_ge (σ : Equiv.Perm W) (K D : Finset W) {η : ℝ}
    (h : ((K.filter fun x ↦ σ x ∉ D).card : ℝ) ≤ η * K.card) :
    (K.card : ℝ) - η * K.card ≤ ((K.filter fun x ↦ σ x ∈ D).card : ℝ) := by
  have h1 : (K.filter fun x ↦ σ x ∈ D).card + (K.filter fun x ↦ σ x ∉ D).card = K.card :=
    Finset.card_filter_add_card_filter_not (s := K) (fun x ↦ σ x ∈ D)
  have h1R : ((K.filter fun x ↦ σ x ∈ D).card : ℝ) + (K.filter fun x ↦ σ x ∉ D).card =
      K.card := by exact_mod_cast h1
  linarith

theorem card_le_two_overlap (σ : Equiv.Perm W) (K D : Finset W) {η : ℝ} (hη : η ≤ 1 / 2)
    (h : ((K.filter fun x ↦ σ x ∉ D).card : ℝ) ≤ η * K.card) :
    (K.card : ℝ) ≤ 2 * ((K.filter fun x ↦ σ x ∈ D).card : ℝ) := by
  have h1 := overlap_ge σ K D h
  have h2 : η * (K.card : ℝ) ≤ 1 / 2 * K.card := mul_le_mul_of_nonneg_right hη (by positivity)
  linarith

/-- Typical cores whose forward partner is not typical. -/
theorem matching_bound_one (cores typs : Finset (Finset W)) (hsub : typs ⊆ cores)
    (hdisj : ∀ K ∈ cores, ∀ D ∈ cores, K ≠ D → Disjoint K D)
    (σ : Equiv.Perm W) (fwd : Finset W → Finset W)
    (hfwdmem : ∀ K ∈ typs, fwd K ∈ cores) {η : ℝ} (hη : η ≤ 1 / 2)
    (hfwd : ∀ K ∈ typs, ((K.filter fun x ↦ σ x ∉ fwd K).card : ℝ) ≤ η * K.card) :
    ∑ K ∈ typs.filter (fun K ↦ fwd K ∉ typs), (K.card : ℝ) ≤
      2 * ∑ D ∈ cores \ typs, (D.card : ℝ) := by
  classical
  have hF := sum_card_overlap_le σ (typs.filter (fun K ↦ fwd K ∉ typs))
    (fun K hK D hD ↦ hdisj K (hsub (Finset.mem_of_mem_filter K hK)) D
      (hsub (Finset.mem_of_mem_filter D hD)))
    (fun K ↦ K.filter fun x ↦ σ x ∈ fwd K) (fun K _ ↦ Finset.filter_subset _ _)
    ((cores \ typs).biUnion id)
    (by
      intro K hK x hx
      rw [Finset.mem_filter] at hK hx
      exact Finset.mem_biUnion.mpr
        ⟨fwd K, Finset.mem_sdiff.mpr ⟨hfwdmem K hK.1, hK.2⟩, hx.2⟩)
  have hU : ((cores \ typs).biUnion id).card ≤ ∑ D ∈ cores \ typs, D.card :=
    Finset.card_biUnion_le
  have hFR : ∑ K ∈ typs.filter (fun K ↦ fwd K ∉ typs),
      ((K.filter fun x ↦ σ x ∈ fwd K).card : ℝ) ≤ ∑ D ∈ cores \ typs, (D.card : ℝ) := by
    exact_mod_cast le_trans hF hU
  calc ∑ K ∈ typs.filter (fun K ↦ fwd K ∉ typs), (K.card : ℝ)
      ≤ ∑ K ∈ typs.filter (fun K ↦ fwd K ∉ typs),
          2 * ((K.filter fun x ↦ σ x ∈ fwd K).card : ℝ) :=
        Finset.sum_le_sum (fun K hK ↦ card_le_two_overlap σ K (fwd K) hη
          (hfwd K (Finset.mem_of_mem_filter K hK)))
    _ = 2 * ∑ K ∈ typs.filter (fun K ↦ fwd K ∉ typs),
          ((K.filter fun x ↦ σ x ∈ fwd K).card : ℝ) := by rw [Finset.mul_sum]
    _ ≤ _ := by linarith

/-- Typical cores whose typical forward partner points back at another core. -/
theorem matching_bound_two (cores typs : Finset (Finset W)) (hsub : typs ⊆ cores)
    (hdisj : ∀ K ∈ cores, ∀ D ∈ cores, K ≠ D → Disjoint K D)
    (σ : Equiv.Perm W) (fwd bwd : Finset W → Finset W)
    (hbwdmem : ∀ K ∈ typs, bwd K ∈ cores)
    {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2)
    (hfwd : ∀ K ∈ typs, ((K.filter fun x ↦ σ x ∉ fwd K).card : ℝ) ≤ η * K.card)
    (hbwd : ∀ K ∈ typs, ((K.filter fun x ↦ σ.symm x ∉ bwd K).card : ℝ) ≤ η * K.card)
    {N : ℝ} (hKN : ∑ K ∈ cores, (K.card : ℝ) ≤ N) :
    ∑ K ∈ typs.filter (fun K ↦ fwd K ∈ typs ∧ bwd (fwd K) ≠ K), (K.card : ℝ) ≤
      2 * (η * N) := by
  classical
  have hF := sum_card_overlap_le σ (typs.filter (fun K ↦ fwd K ∈ typs ∧ bwd (fwd K) ≠ K))
    (fun K hK D hD ↦ hdisj K (hsub (Finset.mem_of_mem_filter K hK)) D
      (hsub (Finset.mem_of_mem_filter D hD)))
    (fun K ↦ K.filter fun x ↦ σ x ∈ fwd K) (fun K _ ↦ Finset.filter_subset _ _)
    (typs.biUnion fun D ↦ D.filter fun y ↦ σ.symm y ∉ bwd D)
    (by
      intro K hK x hx
      rw [Finset.mem_filter] at hK hx
      obtain ⟨hKt, hft, hne⟩ := hK
      refine Finset.mem_biUnion.mpr ⟨fwd K, hft, Finset.mem_filter.mpr ⟨hx.2, ?_⟩⟩
      rw [Equiv.symm_apply_apply]
      exact Finset.disjoint_left.mp
        (hdisj K (hsub hKt) (bwd (fwd K)) (hbwdmem (fwd K) hft) (Ne.symm hne)) hx.1)
  have hU : (typs.biUnion fun D ↦ D.filter fun y ↦ σ.symm y ∉ bwd D).card ≤
      ∑ D ∈ typs, (D.filter fun y ↦ σ.symm y ∉ bwd D).card := Finset.card_biUnion_le
  have hFR : ∑ K ∈ typs.filter (fun K ↦ fwd K ∈ typs ∧ bwd (fwd K) ≠ K),
      ((K.filter fun x ↦ σ x ∈ fwd K).card : ℝ) ≤
      ∑ D ∈ typs, ((D.filter fun y ↦ σ.symm y ∉ bwd D).card : ℝ) := by
    exact_mod_cast le_trans hF hU
  have h3 : ∑ D ∈ typs, ((D.filter fun y ↦ σ.symm y ∉ bwd D).card : ℝ) ≤ η * N := by
    calc ∑ D ∈ typs, ((D.filter fun y ↦ σ.symm y ∉ bwd D).card : ℝ)
        ≤ ∑ D ∈ typs, η * (D.card : ℝ) := Finset.sum_le_sum hbwd
      _ = η * ∑ D ∈ typs, (D.card : ℝ) := by rw [Finset.mul_sum]
      _ ≤ η * ∑ D ∈ cores, (D.card : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ hη0
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
      _ ≤ η * N := mul_le_mul_of_nonneg_left hKN hη0
  calc ∑ K ∈ typs.filter (fun K ↦ fwd K ∈ typs ∧ bwd (fwd K) ≠ K), (K.card : ℝ)
      ≤ ∑ K ∈ typs.filter (fun K ↦ fwd K ∈ typs ∧ bwd (fwd K) ≠ K),
          2 * ((K.filter fun x ↦ σ x ∈ fwd K).card : ℝ) :=
        Finset.sum_le_sum (fun K hK ↦ card_le_two_overlap σ K (fwd K) hη
          (hfwd K (Finset.mem_of_mem_filter K hK)))
    _ = 2 * ∑ K ∈ typs.filter (fun K ↦ fwd K ∈ typs ∧ bwd (fwd K) ≠ K),
          ((K.filter fun x ↦ σ x ∈ fwd K).card : ℝ) := by rw [Finset.mul_sum]
    _ ≤ _ := by linarith

/-- The typical cores outside the domain of the matching. -/
theorem matching_off (typs : Finset (Finset W)) (fwd bwd : Finset W → Finset W) :
    ∑ K ∈ typs.filter (fun K ↦ ¬ (fwd K ∈ typs ∧ bwd (fwd K) = K)), (K.card : ℝ) ≤
      ∑ K ∈ typs.filter (fun K ↦ fwd K ∉ typs), (K.card : ℝ) +
      ∑ K ∈ typs.filter (fun K ↦ fwd K ∈ typs ∧ bwd (fwd K) ≠ K), (K.card : ℝ) := by
  classical
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro K _
  by_cases h1 : fwd K ∈ typs
  · by_cases h2 : bwd (fwd K) = K
    · simp [h1, h2]
    · simp [h1, h2]
  · simp [h1]

/-- A matched pair of cores have comparable sizes. -/
theorem matching_card_le (σ : Equiv.Perm W) (K D : Finset W) {η : ℝ} (hη0 : 0 ≤ η)
    (hη : η ≤ 1 / 2)
    (hKD : ((K.filter fun x ↦ σ x ∉ D).card : ℝ) ≤ η * K.card)
    (hDK : ((D.filter fun y ↦ σ.symm y ∉ K).card : ℝ) ≤ η * D.card) :
    |(D.card : ℝ) - K.card| ≤ 2 * η * K.card := by
  classical
  have h1 : ((K.filter fun x ↦ σ x ∈ D).card : ℝ) ≤ D.card := by
    have : (K.filter fun x ↦ σ x ∈ D).card ≤ D.card :=
      Finset.card_le_card_of_injOn σ
        (fun x hx ↦ Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2)
        σ.injective.injOn
    exact_mod_cast this
  have h2 : ((D.filter fun y ↦ σ.symm y ∈ K).card : ℝ) ≤ K.card := by
    have : (D.filter fun y ↦ σ.symm y ∈ K).card ≤ K.card :=
      Finset.card_le_card_of_injOn σ.symm
        (fun y hy ↦ Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2)
        σ.symm.injective.injOn
    exact_mod_cast this
  have h3 := overlap_ge σ K D hKD
  have h4 := overlap_ge σ.symm D K hDK
  have h5 : η * (K.card : ℝ) ≤ 1 / 2 * K.card := mul_le_mul_of_nonneg_right hη (by positivity)
  have h6 : η * (D.card : ℝ) ≤ 1 / 2 * D.card := mul_le_mul_of_nonneg_right hη (by positivity)
  have hD2 : (D.card : ℝ) ≤ 2 * K.card := by linarith
  have h7 : η * (D.card : ℝ) ≤ η * (2 * K.card) := mul_le_mul_of_nonneg_left hD2 hη0
  have h8 : (0 : ℝ) ≤ η * K.card := by positivity
  rw [abs_le]
  constructor <;> linarith

theorem div_helper (A η N : ℝ) (hN : N ≠ 0) :
    (2 * A + 2 * (η * N)) / N = 2 * A / N + 2 * η := by
  field_simp

/-- The total change of weights along the matching. -/
theorem matching_var (cores typs : Finset (Finset W)) (hsub : typs ⊆ cores)
    (σ : Equiv.Perm W) (fwd bwd : Finset W → Finset W)
    {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2)
    (hfwd : ∀ K ∈ typs, ((K.filter fun x ↦ σ x ∉ fwd K).card : ℝ) ≤ η * K.card)
    (hbwd : ∀ K ∈ typs, ((K.filter fun x ↦ σ.symm x ∉ bwd K).card : ℝ) ≤ η * K.card)
    {N : ℝ} (hN : 0 < N) (hKN : ∑ K ∈ cores, (K.card : ℝ) ≤ N) :
    ∑ K ∈ typs.filter (fun K ↦ fwd K ∈ typs ∧ bwd (fwd K) = K),
      |((fwd K).card : ℝ) / N - (K.card : ℝ) / N| ≤ 2 * η := by
  classical
  have hpt : ∀ K ∈ typs.filter (fun K ↦ fwd K ∈ typs ∧ bwd (fwd K) = K),
      |((fwd K).card : ℝ) / N - (K.card : ℝ) / N| ≤ 2 * η * ((K.card : ℝ) / N) := by
    intro K hK
    rw [Finset.mem_filter] at hK
    obtain ⟨hKt, hft, hbk⟩ := hK
    have hDK := hbwd (fwd K) hft
    rw [hbk] at hDK
    have h := matching_card_le σ K (fwd K) hη0 hη (hfwd K hKt) hDK
    rw [← sub_div, abs_div, abs_of_pos hN,
      show 2 * η * ((K.card : ℝ) / N) = (2 * η * K.card) / N by ring]
    exact div_le_div_of_nonneg_right h hN.le
  have hsum1 : ∑ K ∈ typs.filter (fun K ↦ fwd K ∈ typs ∧ bwd (fwd K) = K),
      2 * η * ((K.card : ℝ) / N) ≤ ∑ K ∈ cores, 2 * η * ((K.card : ℝ) / N) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact (Finset.filter_subset _ _).trans hsub
    · intro K _ _
      exact mul_nonneg (mul_nonneg (by norm_num) hη0) (div_nonneg (Nat.cast_nonneg _) hN.le)
  have hsum2 : ∑ K ∈ cores, 2 * η * ((K.card : ℝ) / N) =
      2 * η * ((∑ K ∈ cores, (K.card : ℝ)) / N) := by
    rw [← Finset.mul_sum, Finset.sum_div]
  have hsum3 : 2 * η * ((∑ K ∈ cores, (K.card : ℝ)) / N) ≤ 2 * η * 1 := by
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) hη0)
    rw [div_le_one hN]
    exact hKN
  calc ∑ K ∈ typs.filter (fun K ↦ fwd K ∈ typs ∧ bwd (fwd K) = K),
        |((fwd K).card : ℝ) / N - (K.card : ℝ) / N|
      ≤ ∑ K ∈ typs.filter (fun K ↦ fwd K ∈ typs ∧ bwd (fwd K) = K),
          2 * η * ((K.card : ℝ) / N) := Finset.sum_le_sum hpt
    _ ≤ ∑ K ∈ cores, 2 * η * ((K.card : ℝ) / N) := hsum1
    _ = 2 * η * ((∑ K ∈ cores, (K.card : ℝ)) / N) := hsum2
    _ ≤ 2 * η * 1 := hsum3
    _ = 2 * η := mul_one _

/-- The mass of the typical cores outside the domain of the matching. -/
theorem matching_off_le (cores typs : Finset (Finset W)) (hsub : typs ⊆ cores)
    (hdisj : ∀ K ∈ cores, ∀ D ∈ cores, K ≠ D → Disjoint K D)
    (σ : Equiv.Perm W) (fwd bwd : Finset W → Finset W)
    (hfwdmem : ∀ K ∈ typs, fwd K ∈ cores) (hbwdmem : ∀ K ∈ typs, bwd K ∈ cores)
    {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2)
    (hfwd : ∀ K ∈ typs, ((K.filter fun x ↦ σ x ∉ fwd K).card : ℝ) ≤ η * K.card)
    (hbwd : ∀ K ∈ typs, ((K.filter fun x ↦ σ.symm x ∉ bwd K).card : ℝ) ≤ η * K.card)
    {N : ℝ} (hN : 0 < N) (hKN : ∑ K ∈ cores, (K.card : ℝ) ≤ N) :
    ∑ K ∈ typs.filter (fun K ↦ ¬ (fwd K ∈ typs ∧ bwd (fwd K) = K)), (K.card : ℝ) / N ≤
      2 * (∑ K ∈ cores \ typs, (K.card : ℝ)) / N + 2 * η := by
  classical
  rw [← Finset.sum_div]
  have h1 := matching_off typs fwd bwd
  have h2 := matching_bound_one cores typs hsub hdisj σ fwd hfwdmem hη hfwd
  have h3 := matching_bound_two cores typs hsub hdisj σ fwd bwd hbwdmem hη0 hη hfwd hbwd hKN
  refine le_trans (div_le_div_of_nonneg_right (le_trans h1 (add_le_add h2 h3)) hN.le) ?_
  rw [div_helper _ η N hN.ne']

/-- **The matching of cores along a permutation.** -/
theorem exists_nearMP_of_matching (cores typs : Finset (Finset W)) (hsub : typs ⊆ cores)
    (hdisj : ∀ K ∈ cores, ∀ D ∈ cores, K ≠ D → Disjoint K D)
    (σ : Equiv.Perm W) (fwd bwd : Finset W → Finset W)
    (hfwdmem : ∀ K ∈ typs, fwd K ∈ cores) (hbwdmem : ∀ K ∈ typs, bwd K ∈ cores)
    {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2)
    (hfwd : ∀ K ∈ typs, ((K.filter fun x ↦ σ x ∉ fwd K).card : ℝ) ≤ η * K.card)
    (hbwd : ∀ K ∈ typs, ((K.filter fun x ↦ σ.symm x ∉ bwd K).card : ℝ) ≤ η * K.card)
    {N : ℝ} (hN : 0 < N) (hKN : ∑ K ∈ cores, (K.card : ℝ) ≤ N)
    {ε : ℝ} (hε : 2 * (∑ K ∈ cores \ typs, (K.card : ℝ)) / N + 2 * η ≤ ε) :
    ∃ T : NearMP (fun ω : ↥typs ↦ ((ω : Finset W).card : ℝ) / N) ε,
      ∀ ω, T.dom ω → ((T.φ ω : ↥typs) : Finset W) = fwd ω ∧
        fwd (ω : Finset W) ∈ typs ∧ bwd (fwd ω) = ω := by
  classical
  -- the map
  let φ : ↥typs → ↥typs := fun ω ↦ if h : fwd (ω : Finset W) ∈ typs then ⟨fwd ω, h⟩ else ω
  have hφ : ∀ ω : ↥typs, fwd (ω : Finset W) ∈ typs →
      ((φ ω : ↥typs) : Finset W) = fwd ω := by
    intro ω h
    simp only [φ, dite_eq_left h]
  -- off the domain
  have hoff : mass (fun ω : ↥typs ↦ ((ω : Finset W).card : ℝ) / N)
      (fun ω ↦ ¬ (fwd (ω : Finset W) ∈ typs ∧ bwd (fwd (ω : Finset W)) = ω)) ≤ ε := by
    rw [mass_coe_sort typs (fun K ↦ (K.card : ℝ) / N)
      (fun K ↦ ¬ (fwd K ∈ typs ∧ bwd (fwd K) = K))]
    exact le_trans (matching_off_le cores typs hsub hdisj σ fwd bwd hfwdmem hbwdmem hη0 hη
      hfwd hbwd hN hKN) hε
  -- the change of weights
  have h0 : 0 ≤ 2 * (∑ K ∈ cores \ typs, (K.card : ℝ)) / N :=
    div_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun K _ ↦ Nat.cast_nonneg _)) hN.le
  have hvar : mass (fun ω : ↥typs ↦
      |(((φ ω : ↥typs) : Finset W).card : ℝ) / N - ((ω : Finset W).card : ℝ) / N|)
      (fun ω ↦ fwd (ω : Finset W) ∈ typs ∧ bwd (fwd (ω : Finset W)) = ω) ≤ ε := by
    rw [mass_congr_fun (μ' := fun ω : ↥typs ↦
      |((fwd (ω : Finset W)).card : ℝ) / N - ((ω : Finset W).card : ℝ) / N|)
      (fun ω hω ↦ by rw [hφ ω hω.1])]
    rw [mass_coe_sort typs (fun K ↦ |((fwd K).card : ℝ) / N - (K.card : ℝ) / N|)
      (fun K ↦ fwd K ∈ typs ∧ bwd (fwd K) = K)]
    have h1 := matching_var cores typs hsub σ fwd bwd hη0 hη hfwd hbwd hN hKN
    exact le_trans h1 (le_trans (le_add_of_nonneg_left h0) hε)
  refine ⟨{ dom := fun ω ↦ fwd (ω : Finset W) ∈ typs ∧ bwd (fwd (ω : Finset W)) = ω
            φ := φ
            inj := ?_
            off := hoff
            var := hvar }, ?_⟩
  · intro ω ω' hd hd' hEq
    have h1 : fwd (ω : Finset W) = fwd (ω' : Finset W) := by
      rw [← hφ ω hd.1, ← hφ ω' hd'.1, hEq]
    apply Subtype.ext
    rw [← hd.2, ← hd'.2, h1]
  · intro ω hd
    exact ⟨hφ ω hd.1, hd.1, hd.2⟩

end HNS
