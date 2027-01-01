module

public import B0198.Statements.Main
public import B0198.Arithmetic.DiscriminantBound
public import Mathlib.Topology.Algebra.Monoid

public section

noncomputable section

namespace B0198.Twists

open B0198.Arithmetic Filter Topology Finset
open scoped Classical

variable {F : Type} [Field F] [NumberField F]

theorem sample_finite (U : Set (SquareClass F)) (X : ℕ) : (sample U X).Finite :=
  (finiteDiscriminantSublevels F X).subset fun _ h => h.2

def sampleSet (U : Set (SquareClass F)) (X : ℕ) : Finset (SquareClass F) :=
  (sample_finite U X).toFinset

theorem mem_sampleSet {U : Set (SquareClass F)} {X : ℕ} {a : SquareClass F} :
    a ∈ sampleSet U X ↔ a ∈ U ∧ discriminantNorm a ≤ X := by
  simp [sampleSet, sample]

theorem average_eq (U : Set (SquareClass F)) (f : SquareClass F → ℝ) (X : ℕ) :
    average U f X = (∑ a ∈ sampleSet U X, f a) / (sampleSet U X).card := by
  unfold average sampleSet
  rw [finsum_mem_eq_finite_toFinset_sum _ (sample_finite U X),
    Nat.card_eq_card_finite_toFinset (sample_finite U X)]

theorem average_nonneg {U : Set (SquareClass F)} {f : SquareClass F → ℝ} (hf : ∀ a, 0 ≤ f a)
    (X : ℕ) : 0 ≤ average U f X := by
  rw [average_eq]
  exact div_nonneg (sum_nonneg fun a _ => hf a) (Nat.cast_nonneg _)

theorem average_mono {U : Set (SquareClass F)} {f g : SquareClass F → ℝ} (h : ∀ a, f a ≤ g a)
    (X : ℕ) : average U f X ≤ average U g X := by
  rw [average_eq, average_eq]
  exact div_le_div_of_nonneg_right (sum_le_sum fun a _ => h a) (Nat.cast_nonneg _)

theorem average_add (U : Set (SquareClass F)) (f g : SquareClass F → ℝ) (X : ℕ) :
    average U (fun a => f a + g a) X = average U f X + average U g X := by
  rw [average_eq, average_eq, average_eq, sum_add_distrib, add_div]

theorem average_const_mul (U : Set (SquareClass F)) (c : ℝ) (f : SquareClass F → ℝ) (X : ℕ) :
    average U (fun a => c * f a) X = c * average U f X := by
  rw [average_eq, average_eq, ← mul_sum, mul_div_assoc]

theorem average_sum (U : Set (SquareClass F)) {ι : Type} (s : Finset ι)
    (f : ι → SquareClass F → ℝ) (X : ℕ) :
    average U (fun a => ∑ i ∈ s, f i a) X = ∑ i ∈ s, average U (f i) X := by
  rw [average_eq]
  simp_rw [average_eq]
  rw [sum_comm, sum_div]

theorem tendsto_average_of_le {U : Set (SquareClass F)} {f g : SquareClass F → ℝ}
    (hf : ∀ a, 0 ≤ f a) (h : ∀ a, f a ≤ g a) (hg : Tendsto (average U g) atTop (𝓝 0)) :
    Tendsto (average U f) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg (average_nonneg hf)
    (average_mono h)

omit [NumberField F] in
theorem sum_indicator_eq_card (s : Finset (SquareClass F)) (P : SquareClass F → Prop) :
    ∑ a ∈ s, B0198.Sums.indicator (P a) = ((s.filter P).card : ℝ) := by
  rw [card_filter, Nat.cast_sum]
  refine sum_congr rfl fun a _ => ?_
  unfold B0198.Sums.indicator
  split_ifs <;> simp

theorem mass_eq (U : Set (SquareClass F)) (P : SquareClass F → Prop) (X : ℕ) :
    mass U P X = ((sampleSet U X).filter P).card / (sampleSet U X).card := by
  rw [mass, average_eq, sum_indicator_eq_card]

theorem sampleSet_inter (U : Set (SquareClass F)) (X : ℕ) :
    (sampleSet (Set.univ : Set (SquareClass F)) X).filter (· ∈ U) = sampleSet U X := by
  ext a
  simp only [mem_filter, mem_sampleSet, Set.mem_univ, true_and]
  tauto

theorem mass_univ_eq (U : Set (SquareClass F)) (X : ℕ) :
    mass Set.univ (· ∈ U) X =
      (sampleSet U X).card / (sampleSet (Set.univ : Set (SquareClass F)) X).card := by
  rw [mass_eq, sampleSet_inter]

theorem sampleSet_subset (U : Set (SquareClass F)) (X : ℕ) :
    sampleSet U X ⊆ sampleSet (Set.univ : Set (SquareClass F)) X := by
  intro a ha
  rw [mem_sampleSet] at ha ⊢
  exact ⟨Set.mem_univ a, ha.2⟩

theorem eventually_card_pos {U : Set (SquareClass F)} (hU : PositiveLowerDensity U) :
    ∀ᶠ X in atTop, 0 < (sampleSet U X).card := by
  obtain ⟨c, hc, h⟩ := hU
  filter_upwards [h] with X hX
  rw [mass_univ_eq] at hX
  rcases Nat.eq_zero_or_pos (sampleSet U X).card with h0 | h0
  · rw [h0] at hX
    simp at hX
    linarith
  · exact h0

theorem tendsto_average_of_density {U : Set (SquareClass F)} (hU : PositiveLowerDensity U)
    {f : SquareClass F → ℝ} (hf : ∀ a, 0 ≤ f a)
    (h : Tendsto (average Set.univ f) atTop (𝓝 0)) : Tendsto (average U f) atTop (𝓝 0) := by
  obtain ⟨c, hc, hX⟩ := hU
  have hle : ∀ᶠ X in atTop, average U f X ≤ average Set.univ f X / c := by
    filter_upwards [hX] with X hX
    rw [mass_univ_eq] at hX
    rw [average_eq, average_eq]
    set T := sampleSet (Set.univ : Set (SquareClass F)) X
    have hs : (∑ a ∈ sampleSet U X, f a) ≤ ∑ a ∈ T, f a :=
      sum_le_sum_of_subset_of_nonneg (sampleSet_subset U X) fun a _ _ => hf a
    have hn : (0 : ℝ) ≤ ∑ a ∈ sampleSet U X, f a := sum_nonneg fun a _ => hf a
    rcases Nat.eq_zero_or_pos T.card with h0 | h0
    · rw [h0, Nat.cast_zero, div_zero] at hX
      linarith
    have h0' : (0 : ℝ) < T.card := by exact_mod_cast h0
    have hcU : c * T.card ≤ (sampleSet U X).card :=
      (le_div_iff₀ h0').mp hX
    have hU0 : (0 : ℝ) < (sampleSet U X).card := lt_of_lt_of_le (mul_pos hc h0') hcU
    rw [div_div, div_le_div_iff₀ hU0 (mul_pos h0' hc)]
    calc (∑ a ∈ sampleSet U X, f a) * (T.card * c)
        ≤ (∑ a ∈ T, f a) * (T.card * c) := by gcongr
      _ ≤ (∑ a ∈ T, f a) * (sampleSet U X).card :=
          mul_le_mul_of_nonneg_left (by linarith) (hn.trans hs)
  have hlim : Tendsto (fun X => average Set.univ f X / c) atTop (𝓝 0) := by
    simpa using h.div_const c
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun X => average_nonneg hf X) hle

theorem vanishes_of_density {U : Set (SquareClass F)} (hU : PositiveLowerDensity U)
    {r : SquareClass F → ℕ} (h : Vanishes Set.univ r) : Vanishes U r := fun k hk =>
  tendsto_average_of_density hU (fun a => by positivity) (h k hk)

theorem vanishes_of_le {U : Set (SquareClass F)} {r s : SquareClass F → ℕ} (hrs : ∀ a, r a ≤ s a)
    (h : Vanishes U s) : Vanishes U r := fun k hk =>
  tendsto_average_of_le (fun a => by positivity)
    (fun a => pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hrs a) k) (h k hk)

theorem pow_sum_le {ι : Type} (s : Finset ι) (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) {k : ℕ}
    (hk : 0 < k) : (∑ i ∈ s, x i) ^ k ≤ (s.card : ℝ) ^ k * ∑ i ∈ s, x i ^ k := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [zero_pow hk.ne']
  obtain ⟨j, hj, hmax⟩ := s.exists_max_image x hs
  have h1 : ∑ i ∈ s, x i ≤ s.card * x j := by
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul s x (x j) hmax
  have h2 : x j ^ k ≤ ∑ i ∈ s, x i ^ k :=
    single_le_sum (f := fun i => x i ^ k) (fun i _ => pow_nonneg (hx i) k) hj
  calc (∑ i ∈ s, x i) ^ k ≤ (s.card * x j) ^ k :=
        pow_le_pow_left₀ (sum_nonneg fun i _ => hx i) h1 k
    _ = (s.card : ℝ) ^ k * x j ^ k := mul_pow _ _ _
    _ ≤ (s.card : ℝ) ^ k * ∑ i ∈ s, x i ^ k := by gcongr

theorem vanishes_sum {U : Set (SquareClass F)} {ι : Type} (s : Finset ι)
    (r : ι → SquareClass F → ℕ) (h : ∀ i ∈ s, Vanishes U (r i)) :
    Vanishes U fun a => ∑ i ∈ s, r i a := by
  intro k hk
  have hb : Tendsto (fun X => (s.card : ℝ) ^ k * ∑ i ∈ s, moment U (r i) k X) atTop
      (𝓝 ((s.card : ℝ) ^ k * ∑ i ∈ s, (0 : ℝ))) :=
    (tendsto_finsetSum s fun i hi => h i hi k hk).const_mul _
  simp only [sum_const_zero, mul_zero] at hb
  refine tendsto_average_of_le (g := fun a => (s.card : ℝ) ^ k * ∑ i ∈ s, (r i a : ℝ) ^ k)
    (fun a => by positivity) (fun a => ?_) ?_
  · push_cast
    exact pow_sum_le s (fun i => (r i a : ℝ)) (fun i => Nat.cast_nonneg _) hk
  · have : average U (fun a => (s.card : ℝ) ^ k * ∑ i ∈ s, (r i a : ℝ) ^ k) =
        fun X => (s.card : ℝ) ^ k * ∑ i ∈ s, moment U (r i) k X := by
      funext X
      rw [average_const_mul, average_sum]
      rfl
    rw [this]
    exact hb

theorem mass_compl {U : Set (SquareClass F)} (P : SquareClass F → Prop) (X : ℕ)
    (h : 0 < (sampleSet U X).card) : mass U P X = 1 - mass U (fun a => ¬ P a) X := by
  rw [mass_eq, mass_eq]
  have h' : (0 : ℝ) < (sampleSet U X).card := by exact_mod_cast h
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq h'.ne']
  norm_cast
  convert card_filter_add_card_filter_not (s := sampleSet U X) P

theorem mass_le_moment {U : Set (SquareClass F)} (r : SquareClass F → ℕ) (X : ℕ) :
    mass U (fun a => r a ≠ 0) X ≤ moment U r 1 X := by
  rw [mass, moment]
  refine average_mono (fun a => ?_) X
  unfold B0198.Sums.indicator
  split_ifs with h
  · simp only [pow_one, Nat.one_le_cast]
    exact Nat.one_le_iff_ne_zero.mpr h
  · simp

theorem tendsto_mass_zero_of_vanishes {U : Set (SquareClass F)} (hU : PositiveLowerDensity U)
    {r : SquareClass F → ℕ} (h : Vanishes U r) :
    Tendsto (mass U fun a => r a = 0) atTop (𝓝 1) := by
  have h1 : Tendsto (mass U fun a => r a ≠ 0) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h 1 one_pos)
      (fun X => average_nonneg (fun a => by unfold B0198.Sums.indicator; split_ifs <;> simp) X)
      (mass_le_moment r)
  have h2 : Tendsto (fun X => 1 - mass U (fun a => r a ≠ 0) X) atTop (𝓝 1) := by
    simpa using h1.const_sub 1
  refine h2.congr' ?_
  filter_upwards [eventually_card_pos hU] with X hX
  rw [mass_compl (fun a => r a = 0) X hX]

end B0198.Twists
