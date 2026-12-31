module

public import B0198.Ranks.Elliptic
public import B0198.Ranks.Parity
public import B0198.Densities.Limits
public import B0198.Densities.LocalFamilies
public import B0198.Signs.GlobalSign

@[expose] public section

noncomputable section

namespace B0198.Twists

open B0198.Arithmetic NumberField Filter Topology

theorem two_mul_rank_eq {r : ℕ} {s : ℤˣ} (hpar : (-1 : ℤ) ^ r = s) (hr : r ≤ 1) :
    2 * (r : ℤ) = 1 - (s : ℤ) := by
  interval_cases r
  · rw [pow_zero] at hpar
    rw [← hpar]
    norm_num
  · rw [pow_one] at hpar
    rw [← hpar]
    norm_num

theorem rank_one_iff {r : ℕ} {s : ℤˣ} (hpar : (-1 : ℤ) ^ r = s) (hr : r ≤ 1) :
    r = 1 ↔ s = -1 := by
  rw [Units.ext_iff, Units.val_neg, Units.val_one]
  interval_cases r
  · rw [pow_zero] at hpar
    rw [← hpar]
    norm_num
  · rw [pow_one] at hpar
    rw [← hpar]
    norm_num

theorem indicator_le_pow (r h : ℕ) : B0198.Sums.indicator (r = 1) ≤ (r : ℝ) ^ h := by
  rcases Classical.em (r = 1) with hr | hr
  · rw [indicator_of_true hr, hr]
    simp
  · rw [indicator_of_false hr]
    positivity

theorem pow_le_indicator_add (r h : ℕ) (hh : 0 < h) :
    (r : ℝ) ^ h ≤ B0198.Sums.indicator (r = 1) + 2 ^ h * ((r - 1 : ℕ) : ℝ) ^ h := by
  rcases Nat.lt_or_ge r 2 with hr | hr
  · interval_cases r
    · rw [indicator_of_false (by norm_num)]
      simp [zero_pow hh.ne']
    · rw [indicator_of_true rfl]
      simp [zero_pow hh.ne']
  · have h1 : (r : ℝ) ≤ 2 * ((r - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      have : (2 : ℝ) ≤ r := by exact_mod_cast hr
      push_cast
      linarith
    calc (r : ℝ) ^ h ≤ (2 * ((r - 1 : ℕ) : ℝ)) ^ h := pow_le_pow_left₀ (by positivity) h1 h
      _ = 2 ^ h * ((r - 1 : ℕ) : ℝ) ^ h := mul_pow _ _ _
      _ ≤ _ := le_add_of_nonneg_left (indicator_nonneg _)

theorem goldfeldConjecture (hG : Statements.GeneratingClasses) :
    Statements.GoldfeldConjecture := by
  intro 𝒜 w hE F _ _ E _ S Ω hcov hΩ U ρ r
  have hel : ∀ a, (quadraticTwist E a).IsElliptic := isElliptic_quadraticTwist E
  have hU : PositiveLowerDensity U := (localFamilyMass F S Ω hΩ).1
  have hvan : Vanishes U fun a => r a - 1 :=
    vanishes_of_density hU (vanishes_rank_sub_one hG hE.toSemisimpleRealizationHypotheses E)
  have hpar : ∀ a, (-1 : ℤ) ^ r a = w.global F (quadraticTwist E a) := fun a => by
    have := hel a
    exact rank_parity w hE.shaFinite hE.pointParity (quadraticTwist E a)
  have hcen : ∀ a, (∃ Λ, IsHasseWeilLFunction (quadraticTwist E a) Λ) ∧
      ∀ Λ, IsHasseWeilLFunction (quadraticTwist E a) Λ → analyticOrderAt Λ 1 = r a := fun a => by
    have := hel a
    exact hE.centralOrder F (quadraticTwist E a)
  have han : ∀ a, analyticRank (quadraticTwist E a) = r a := fun a =>
    (hcen a).2 _ (Classical.epsilon_spec (hcen a).1)
  have h2 : Tendsto (mass U fun a => 2 ≤ r a) atTop (𝓝 0) := by
    rw [mass_congr (P := fun a => 2 ≤ r a) (Q := fun a => r a - 1 ≠ 0) fun a => by omega]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hvan 1 one_pos)
      (mass_nonneg U _) (mass_le_moment _)
  have hw : Tendsto (mass U fun a => w.global F (quadraticTwist E a) = -1) atTop (𝓝 ρ) := by
    rw [mass_congr (P := fun a => w.global F (quadraticTwist E a) = -1)
      (Q := fun a => signAt w E S (localize S a) = -1) fun a => by
        rw [global_eq_signAt w hE.rootProduct hE.rootGood E S hcov a]]
    exact (localFamilyMass F S Ω hΩ).2 _
  have h1 : Tendsto (mass U fun a => r a = 1) atTop (𝓝 ρ) := by
    refine tendsto_mass_of_le_add (fun a ha => ?_) (fun a ha => ?_) hw h2
    · by_cases h : r a ≤ 1
      · exact Or.inl ((rank_one_iff (hpar a) h).mp ha)
      · exact Or.inr (by omega)
    · by_cases h : r a ≤ 1
      · exact Or.inl ((rank_one_iff (hpar a) h).mpr ha)
      · exact Or.inr (by omega)
  have hmom : ∀ h : ℕ, 0 < h → Tendsto (moment U r h) atTop (𝓝 ρ) := by
    intro h hh
    have hup : Tendsto (fun X => mass U (fun a => r a = 1) X +
        2 ^ h * moment U (fun a => r a - 1) h X) atTop (𝓝 ρ) := by
      simpa using h1.add ((hvan h hh).const_mul (2 ^ h))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 hup (fun X => ?_) (fun X => ?_)
    · exact average_mono (fun a => indicator_le_pow (r a) h) X
    · change average U _ X ≤ average U _ X + 2 ^ h * average U _ X
      rw [← average_const_mul, ← average_add]
      exact average_mono (fun a => pow_le_indicator_add (r a) h hh) X
  have h0 : Tendsto (mass U fun a => r a = 0) atTop (𝓝 (1 - ρ)) := by
    have : ∀ᶠ X in atTop, 1 - (mass U (fun a => r a = 1) X + mass U (fun a => 2 ≤ r a) X) =
        mass U (fun a => r a = 0) X := by
      filter_upwards [eventually_card_pos hU] with X hX
      rw [mass_compl (fun a => r a = 0) X hX,
        ← mass_or (Q := fun a => r a = 1) (R := fun a => 2 ≤ r a) (fun a => by omega),
        congrFun (mass_congr (P := fun a => ¬r a = 0)
          (Q := fun a => r a = 1 ∨ 2 ≤ r a) fun a => by omega) X]
    refine Tendsto.congr' this ?_
    simpa using (h1.add h2).const_sub 1
  refine ⟨fun a => ⟨(hcen a).1, fun Λ Λ' h h' => by rw [(hcen a).2 Λ h, (hcen a).2 Λ' h']⟩,
    ?_, hw, fun h hh => ⟨hmom h hh, ?_⟩, h0, h1, h2⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using h2.const_sub 1)
      tendsto_const_nhds ?_ (Eventually.of_forall fun X => mass_le_one _ _ _)
    filter_upwards [eventually_card_pos hU] with X hX
    have hc := mass_compl (fun a => 2 ≤ r a) X hX
    have hm := mass_mono (U := U) (P := fun a => ¬2 ≤ r a)
      (Q := fun a => (r a : ℕ∞) = analyticRank (quadraticTwist E a) ∧
        2 * (r a : ℤ) = 1 - (w.global F (quadraticTwist E a) : ℤ))
      (fun a ha => ⟨(han a).symm, two_mul_rank_eq (hpar a) (by omega)⟩) X
    linarith
  · have : moment U (fun a => (analyticRank (quadraticTwist E a)).toNat) h = moment U r h := by
      congr 1
      funext a
      rw [han a]
      rfl
    rw [this]
    exact hmom h hh

end B0198.Twists
