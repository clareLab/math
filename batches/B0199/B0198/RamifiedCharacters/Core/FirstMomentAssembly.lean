module

public import B0198.RamifiedCharacters.Core.MeanBounds
public import B0198.RamifiedCharacters.Matching.FirstMoment

public section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField B0198.RamifiedCharacters Topology Filter

theorem two_pow_le_rpow {b e : ℝ} (N m : ℕ) (hb : (2 : ℝ) ^ N ≤ b) (he : 0 < e)
    (hNe : (m : ℝ) ≤ N * e) : (2 : ℝ) ^ m ≤ b ^ e := by
  have h2 : (0 : ℝ) ≤ 2 ^ N := by positivity
  calc (2 : ℝ) ^ m = (2 : ℝ) ^ (m : ℝ) := (Real.rpow_natCast 2 m).symm
    _ ≤ (2 : ℝ) ^ ((N : ℝ) * e) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hNe
    _ = ((2 : ℝ) ^ N) ^ e := by rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
    _ ≤ b ^ e := Real.rpow_le_rpow h2 hb he.le

theorem rpow_mul_rpow {b : ℝ} (hb : 0 < b) {x y z : ℝ} (h : x + y = z) :
    b ^ x * b ^ y = b ^ z := by
  rw [← Real.rpow_add hb, h]

theorem mul_le_of_factor {u t v : ℝ} (c : ℝ) (hu : 0 ≤ u) (ht : c ≤ t) (h : u * t = v) :
    c * u ≤ v := by
  calc c * u = u * c := mul_comm c u
    _ ≤ u * t := mul_le_mul_of_nonneg_left ht hu
    _ = v := h

theorem lowIntervals_spec : ∀ I ∈ lowIntervals, ∀ᶠ b : ℝ in atTop,
    b ^ (0.35 : ℝ) ≤ (I b).1 ∧ (I b).2 ≤ 0.9 * b ∧
      (1 / 10 : ℝ) * b ^ (0.35 : ℝ) ≤ (I b).2 - (I b).1 := by
  intro I hI
  filter_upwards [eventually_ge_atTop ((2 : ℝ) ^ 25)] with b hb
  have hb1 : (1 : ℝ) ≤ b := le_trans (one_le_pow₀ (by norm_num)) hb
  have hb0 : (0 : ℝ) < b := by linarith
  have h8 : (2 : ℝ) ^ 3 ≤ b ^ (0.65 : ℝ) := two_pow_le_rpow 25 3 hb (by norm_num) (by norm_num)
  have hsplit : b ^ (0.35 : ℝ) * b ^ (0.65 : ℝ) = b := by
    rw [rpow_mul_rpow hb0 (by norm_num : (0.35 : ℝ) + 0.65 = 1), Real.rpow_one]
  have hpos : 0 ≤ b ^ (0.35 : ℝ) := Real.rpow_nonneg hb0.le _
  have hsmall : b ^ (0.35 : ℝ) * 8 ≤ b := by
    calc b ^ (0.35 : ℝ) * 8 = b ^ (0.35 : ℝ) * 2 ^ 3 := by norm_num
      _ ≤ b ^ (0.35 : ℝ) * b ^ (0.65 : ℝ) := mul_le_mul_of_nonneg_left h8 hpos
      _ = b := hsplit
  simp only [lowIntervals, List.mem_cons, List.mem_nil_iff, or_false] at hI
  rcases hI with rfl | rfl
  · show b ^ (0.35 : ℝ) ≤ 0.15 * b ∧ 0.25 * b ≤ 0.9 * b ∧
      (1 / 10 : ℝ) * b ^ (0.35 : ℝ) ≤ 0.25 * b - 0.15 * b
    refine ⟨by linarith, by linarith, by linarith⟩
  · show b ^ (0.35 : ℝ) ≤ 0.6 * b ∧ 0.7 * b ≤ 0.9 * b ∧
      (1 / 10 : ℝ) * b ^ (0.35 : ℝ) ≤ 0.7 * b - 0.6 * b
    refine ⟨by linarith, by linarith, by linarith⟩

theorem intervalList_spec {k : ℕ} (hk : 1 ≤ k) : ∀ I ∈ intervalList k, ∀ᶠ b : ℝ in atTop,
    b ^ (0.35 : ℝ) ≤ (I b).1 ∧ (I b).2 ≤ 0.9 * b ∧
      (1 / k : ℝ) * b ^ (0.35 : ℝ) ≤ (I b).2 - (I b).1 := by
  intro I hI
  filter_upwards [eventually_ge_atTop ((2 : ℝ) ^ 25)] with b hb
  have hb1 : (1 : ℝ) ≤ b := le_trans (one_le_pow₀ (by norm_num)) hb
  have hb0 : (0 : ℝ) < b := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 / k : ℝ) ≤ 1 := by
    rw [div_le_one hk0]
    exact_mod_cast hk
  have p35 : 0 ≤ b ^ (0.35 : ℝ) := Real.rpow_nonneg hb0.le _
  have e1 : (2 : ℝ) ^ 1 ≤ b ^ (0.1 : ℝ) := two_pow_le_rpow 25 1 hb (by norm_num) (by norm_num)
  have e2 : (2 : ℝ) ^ 1 ≤ b ^ (0.55 : ℝ) := two_pow_le_rpow 25 1 hb (by norm_num) (by norm_num)
  have e3 : (2 : ℝ) ^ 1 ≤ b ^ (0.24 : ℝ) := two_pow_le_rpow 25 1 hb (by norm_num) (by norm_num)
  have e4 : (2 : ℝ) ^ 1 ≤ b ^ (0.04 : ℝ) := two_pow_le_rpow 25 1 hb (by norm_num) (by norm_num)
  have e5 : (2 : ℝ) ^ 1 ≤ b ^ (0.06 : ℝ) := two_pow_le_rpow 25 1 hb (by norm_num) (by norm_num)
  have e6 : (1 : ℝ) ≤ b ^ (0.37 : ℝ) := Real.one_le_rpow hb1 (by norm_num)
  have e7 : (1 : ℝ) ≤ b ^ (0.49 : ℝ) := Real.one_le_rpow hb1 (by norm_num)
  have s45 : b ^ (0.35 : ℝ) * b ^ (0.1 : ℝ) = b ^ (0.45 : ℝ) :=
    rpow_mul_rpow hb0 (by norm_num)
  have s1 : b ^ (0.45 : ℝ) * b ^ (0.55 : ℝ) = b := by
    rw [rpow_mul_rpow hb0 (by norm_num : (0.45 : ℝ) + 0.55 = 1), Real.rpow_one]
  have s72 : b ^ (0.35 : ℝ) * b ^ (0.37 : ℝ) = b ^ (0.72 : ℝ) :=
    rpow_mul_rpow hb0 (by norm_num)
  have s76 : b ^ (0.72 : ℝ) * b ^ (0.04 : ℝ) = b ^ (0.76 : ℝ) :=
    rpow_mul_rpow hb0 (by norm_num)
  have s2 : b ^ (0.76 : ℝ) * b ^ (0.24 : ℝ) = b := by
    rw [rpow_mul_rpow hb0 (by norm_num : (0.76 : ℝ) + 0.24 = 1), Real.rpow_one]
  have s84 : b ^ (0.35 : ℝ) * b ^ (0.49 : ℝ) = b ^ (0.84 : ℝ) :=
    rpow_mul_rpow hb0 (by norm_num)
  have s9 : b ^ (0.84 : ℝ) * b ^ (0.06 : ℝ) = b ^ (0.9 : ℝ) :=
    rpow_mul_rpow hb0 (by norm_num)
  have s3 : b ^ (0.9 : ℝ) * b ^ (0.1 : ℝ) = b := by
    rw [rpow_mul_rpow hb0 (by norm_num : (0.9 : ℝ) + 0.1 = 1), Real.rpow_one]
  have p45 : 0 ≤ b ^ (0.45 : ℝ) := Real.rpow_nonneg hb0.le _
  have p72 : 0 ≤ b ^ (0.72 : ℝ) := Real.rpow_nonneg hb0.le _
  have p76 : 0 ≤ b ^ (0.76 : ℝ) := Real.rpow_nonneg hb0.le _
  have p84 : 0 ≤ b ^ (0.84 : ℝ) := Real.rpow_nonneg hb0.le _
  have p9 : 0 ≤ b ^ (0.9 : ℝ) := Real.rpow_nonneg hb0.le _
  rw [pow_one] at e1 e2 e3 e4 e5
  have v2u := mul_le_of_factor 2 p35 e1 s45
  have vb := mul_le_of_factor 2 p45 e2 s1
  have w72 := mul_le_of_factor 1 p35 e6 s72
  have w76 := mul_le_of_factor 2 p72 e4 s76
  have wb76 := mul_le_of_factor 2 p76 e3 s2
  have w84 := mul_le_of_factor 1 p35 e7 s84
  have w9 := mul_le_of_factor 2 p84 e5 s9
  have wb9 := mul_le_of_factor 2 p9 e1 s3
  have hδ : (1 / k : ℝ) * b ^ (0.35 : ℝ) ≤ 1 * b ^ (0.35 : ℝ) :=
    mul_le_mul_of_nonneg_right hk1 p35
  simp only [intervalList, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
    List.mem_nil_iff, or_false] at hI
  rcases hI with ⟨i, hi, rfl⟩ | rfl | rfl
  · have hik : ((i : ℝ) + 1) ≤ k := by exact_mod_cast hi
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    set u := b ^ (0.35 : ℝ)
    set v := b ^ (0.45 : ℝ)
    have hvu : 0 ≤ v - u := by linarith
    refine ⟨?_, ?_, ?_⟩
    · show u ≤ u + i * (v - u) / k
      have : 0 ≤ i * (v - u) / k := div_nonneg (mul_nonneg hi0 hvu) hk0.le
      linarith
    · show u + (i + 1) * (v - u) / k ≤ 0.9 * b
      have : (i + 1) * (v - u) / k ≤ v - u := by
        rw [div_le_iff₀ hk0]
        calc ((i : ℝ) + 1) * (v - u) ≤ k * (v - u) := mul_le_mul_of_nonneg_right hik hvu
          _ = (v - u) * k := mul_comm _ _
      linarith
    · show 1 / k * u ≤ u + (i + 1) * (v - u) / k - (u + i * (v - u) / k)
      have e : u + (i + 1) * (v - u) / k - (u + i * (v - u) / k) = (v - u) / k := by
        field_simp
        ring
      rw [e, one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right (by linarith) hk0.le
  · show b ^ (0.35 : ℝ) ≤ b ^ (0.72 : ℝ) ∧ b ^ (0.76 : ℝ) ≤ 0.9 * b ∧
      (1 / k : ℝ) * b ^ (0.35 : ℝ) ≤ b ^ (0.76 : ℝ) - b ^ (0.72 : ℝ)
    refine ⟨by linarith, by linarith, by linarith⟩
  · show b ^ (0.35 : ℝ) ≤ b ^ (0.84 : ℝ) ∧ b ^ (0.9 : ℝ) ≤ 0.9 * b ∧
      (1 / k : ℝ) * b ^ (0.35 : ℝ) ≤ b ^ (0.9 : ℝ) - b ^ (0.84 : ℝ)
    refine ⟨by linarith, by linarith, by linarith⟩

variable {D : Datum}

theorem exists_regularityConstant (hsup : Arith.SupportMoments) (hS : D.S ⊆ enlargedSet D)
    (Ks : List (IntermediateField D.F D.L))
    (hKs : ∀ K ∈ Ks, FiniteDimensional D.F K ∧ IsGalois D.F K) (Is : List (ℝ → ℝ × ℝ)) (δ : ℝ)
    (hδ : 0 < δ) (hIs : ∀ I ∈ Is, ∀ᶠ b : ℝ in atTop, b ^ (0.35 : ℝ) ≤ (I b).1 ∧
      (I b).2 ≤ 0.9 * b ∧ δ * b ^ (0.35 : ℝ) ≤ (I b).2 - (I b).1) :
    ∃ c, IsRegularityConstant D Ks Is c := by
  obtain ⟨C₀, w, hC₀, hw, hm, -⟩ := hsup D.F D.L (enlargedSet D)
    (fun p hp => hS (D.dyadic p hp)) Ks hKs Is δ hδ hIs
  exact ⟨(C₀, w), hC₀, hw, hm⟩

theorem referenceFields'_spec :
    ∀ K ∈ referenceFields' D, FiniteDimensional D.F K ∧ IsGalois D.F K := by
  classical
  intro K hK
  unfold referenceFields' at hK
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hK
  have hd' : HasReferencePair d := (Finset.mem_filter.1 (Finset.mem_toList.1 hd)).2
  exact ⟨finiteDimensional_referenceField d hd', isGalois_referenceField d hd'⟩

theorem levelFields'_spec (j : ℕ) :
    ∀ K ∈ levelFields' D j, FiniteDimensional D.F K ∧ IsGalois D.F K := by
  classical
  intro K hK
  unfold levelFields' at hK
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hK
  have hd' : HasReferencePair d := (Finset.mem_filter.1 (Finset.mem_toList.1 hd)).2
  exact ⟨finiteDimensional_levelField d hd' j, isGalois_levelField d hd' j⟩

theorem regConst'_spec (hsup : Arith.SupportMoments) (hS : D.S ⊆ enlargedSet D) :
    IsRegularityConstant D (referenceFields' D) lowIntervals (regConst' D) :=
  Classical.epsilon_spec (exists_regularityConstant hsup hS _ referenceFields'_spec _ _
    (by norm_num) lowIntervals_spec)

theorem regConstK'_spec (hsup : Arith.SupportMoments) (hS : D.S ⊆ enlargedSet D) {k : ℕ}
    (hk : 1 ≤ k) :
    IsRegularityConstant D (levelFields' D (k + 1)) (intervalList k) (regConstK' D k) := by
  have hδ : (0 : ℝ) < 1 / k := by
    have : (0 : ℝ) < k := by exact_mod_cast hk
    positivity
  exact Classical.epsilon_spec (exists_regularityConstant hsup hS _ (levelFields'_spec _) _ _
    hδ (intervalList_spec hk))

theorem mass_le_four {F : Type} [Field F] [NumberField F]
    (hfin : B0198.Arithmetic.Statements.FiniteDiscriminantSublevels.{0})
    {P P₁ P₂ P₃ P₄ : SquareClass F → Prop} (X : ℕ)
    (h : ∀ a, P a → P₁ a ∨ P₂ a ∨ P₃ a ∨ P₄ a) :
    mass Set.univ P X ≤ mass Set.univ P₁ X + mass Set.univ P₂ X + mass Set.univ P₃ X +
      mass Set.univ P₄ X := by
  have key : ∀ a, B0198.Sums.indicator (P a) ≤ B0198.Sums.indicator (P₁ a) +
      B0198.Sums.indicator (P₂ a) + B0198.Sums.indicator (P₃ a) +
        B0198.Sums.indicator (P₄ a) := by
    intro a
    have n1 := indicator_nonneg (P₁ a)
    have n2 := indicator_nonneg (P₂ a)
    have n3 := indicator_nonneg (P₃ a)
    have n4 := indicator_nonneg (P₄ a)
    by_cases hp : P a
    · rw [indicator_of_true hp]
      rcases h a hp with q | q | q | q
      · rw [indicator_of_true q]
        linarith
      · rw [indicator_of_true q]
        linarith
      · rw [indicator_of_true q]
        linarith
      · rw [indicator_of_true q]
        linarith
    · rw [indicator_of_false hp]
      linarith
  unfold mass
  rw [← average_add' hfin, ← average_add' hfin, ← average_add' hfin]
  exact average_le_average hfin X fun a _ => key a

theorem firstMomentBoundsPaired_of
    (hfin : B0198.Arithmetic.Statements.FiniteDiscriminantSublevels.{0})
    (hbig : ∀ D : Datum, IsEnlargedSet D (enlargedSet D)) (hsup : Arith.SupportMoments)
    (hmean : FullCountMeans) (hdet : DetectionMass) (hrank : SmallRankOfDetection)
    (hreq : RequiredChoicesMass) : Main.FirstMomentBoundsPaired := by
  refine ⟨fun D d => ?_, fun D => ?_⟩
  · have hS : D.S ⊆ enlargedSet D := (hbig D).1
    obtain ⟨h1, h2, h4, h5⟩ := liftSet'_bounds hfin D hS d
    refine ⟨h1, h2, ?_, h4, h5⟩
    obtain ⟨C₀, hC₀⟩ := hmean D d
    refine ⟨(1 + 2 ^ (D.n * (D.n + 1))) * max C₀ 0, fun R hR j hj ε hε => ?_⟩
    filter_upwards [hC₀] with X hX
    have hle := liftableGenerating'_mass_le hfin hS d hR (by omega : 3 ≤ j) X
    have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
    have hK : (0 : ℝ) ≤ (1 + 2 ^ (D.n * (D.n + 1))) / R := by positivity
    have hm := mul_le_mul_of_nonneg_left (hX.trans (le_max_left C₀ 0)) hK
    calc _ ≤ _ := hle
      _ ≤ (1 + 2 ^ (D.n * (D.n + 1))) / R * max C₀ 0 := hm
      _ = (1 + 2 ^ (D.n * (D.n + 1))) * max C₀ 0 / R := by ring
      _ ≤ _ := le_add_of_nonneg_right hε.le
  · have hS : D.S ⊆ enlargedSet D := (hbig D).1
    refine ⟨fun k hk M => ?_, ?_, fun X a hX ha hg => liftableGenerating'_of_lowGood' hS hX ha hg⟩
    · obtain ⟨C₁, e₁⟩ := (regConst'_spec hsup hS).2.2 M
      obtain ⟨C₂, e₂⟩ := hdet D M
      obtain ⟨C₃, e₃⟩ := (regConstK'_spec hsup hS (k := k) (by omega)).2.2 M
      obtain ⟨C₄, e₄⟩ := hreq D k hk M
      refine ⟨C₁ + C₂ + C₃ + C₄, ?_⟩
      filter_upwards [e₁, e₂, e₃, e₄, eventually_ge_atTop 3] with X f₁ f₂ f₃ f₄ hX
      have hb : 0 ≤ bOf X ^ M := pow_nonneg (bOf_pos hX).le M
      have hmass := mass_le_four hfin X (P := fun a => a ∉ Good' D k X)
        (P₁ := fun a => ¬ Arith.Regular (enlargedSet D) (referenceFields' D) lowIntervals
          (regConst' D).1 (regConst' D).2 X a)
        (P₂ := fun a => Arith.Regular (enlargedSet D) (referenceFields' D) lowIntervals
          (regConst' D).1 (regConst' D).2 X a ∧ ¬ DetGood' D X a)
        (P₃ := fun a => ¬ Arith.Regular (enlargedSet D) (levelFields' D (k + 1)) (intervalList k)
          (regConstK' D k).1 (regConstK' D k).2 X a)
        (P₄ := fun a => a ∈ LowGood' D X ∧
          Arith.Regular (enlargedSet D) (levelFields' D (k + 1)) (intervalList k)
            (regConstK' D k).1 (regConstK' D k).2 X a ∧ ¬ Req D k X a) (fun a ha => by
          by_cases r₁ : Arith.Regular (enlargedSet D) (referenceFields' D) lowIntervals
              (regConst' D).1 (regConst' D).2 X a
          · by_cases r₂ : DetGood' D X a
            · have hlow : a ∈ LowGood' D X := ⟨r₁, r₂, hrank D X a r₂⟩
              by_cases r₄ : Arith.Regular (enlargedSet D) (levelFields' D (k + 1))
                  (intervalList k) (regConstK' D k).1 (regConstK' D k).2 X a
              · exact Or.inr (Or.inr (Or.inr ⟨hlow, r₄, fun hq => ha ⟨hlow, r₄, hq⟩⟩))
              · exact Or.inr (Or.inr (Or.inl r₄))
            · exact Or.inr (Or.inl ⟨r₁, r₂⟩)
          · exact Or.inl r₁)
      have g₁ : mass Set.univ (fun a => ¬ Arith.Regular (enlargedSet D) (referenceFields' D)
          lowIntervals (regConst' D).1 (regConst' D).2 X a) X * bOf X ^ M ≤ C₁ := f₁
      have g₃ : mass Set.univ (fun a => ¬ Arith.Regular (enlargedSet D) (levelFields' D (k + 1))
          (intervalList k) (regConstK' D k).1 (regConstK' D k).2 X a) X * bOf X ^ M ≤ C₃ := f₃
      have := mul_le_mul_of_nonneg_right hmass hb
      rw [add_mul, add_mul, add_mul] at this
      linarith
    · obtain ⟨C, hC⟩ : ∃ C : LowDatum D → ℝ, ∀ d, ∀ᶠ X : ℕ in atTop,
          average Set.univ (fun a => (fullCount d X a : ℝ) *
            B0198.Sums.indicator (a ∈ LowGood' D X)) X ≤ C d :=
        ⟨fun d => (hmean D d).choose, fun d => (hmean D d).choose_spec⟩
      refine ⟨2 ^ (D.n * (D.n + 1)) * ∑ d, C d, ?_⟩
      filter_upwards [Filter.eventually_all.2 hC, eventually_ge_atTop 3] with X hX h3
      refine (rank_mean_le hfin hS h3).trans ?_
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d _ => hX d) (by positivity)

end B0198.Moment
