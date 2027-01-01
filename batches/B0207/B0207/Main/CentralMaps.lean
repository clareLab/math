module

public import B0207.Main.LevelData
public import B0207.Metric.DyadicPath

@[expose] public section

namespace B0207

noncomputable section

open Filter Topology Statements
open scoped RealInnerProductSpace

variable {Nk : ℕ → ℕ} {Dk : ℕ → ℝ}

namespace TailSystem

variable (S : TailSystem Nk Dk)

def referenceWeight (m : ℕ) (β : foelnerSet m × Fin (S.r m)) : ℝ :=
  ellPart (S.referenceLifts 0 m) β + ellPart (S.referenceLifts 1 m) β

def pathError (g : ℝ × ℝ × ℝ) (p : List (Fin 2 × ℝ)) (m : ℕ)
    (β : foelnerSet m × Fin (S.r m)) : ℝ :=
  (ellPart (S.pathLift g p m) - S.referenceEllSum p m) β

theorem sqrt_sum_pathError_sq (g : ℝ × ℝ × ℝ) (p : List (Fin 2 × ℝ)) (m : ℕ) :
    Real.sqrt (∑ β, S.pathError g p m β ^ 2) =
      ‖ellPart (S.pathLift g p m) - S.referenceEllSum p m‖ := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Real.norm_eq_abs, sq_abs]
  rfl

theorem tendsto_norm_liftValue_pathLift_sub {g h : ℝ × ℝ × ℝ} {p q r : List (Fin 2 × ℝ)}
    (hp : heisenbergMul 0 (pathProduct p) = h) (hq : heisenbergMul 0 (pathProduct q) = g)
    (hr : heisenbergMul g (pathProduct r) = h) :
    Tendsto (fun m => ‖liftValue (S.weight m) (S.pathLift 0 p m) -
      liftValue (S.weight m) (S.pathLift 0 q m) - liftValue (S.weight m) (S.pathLift g r m)‖)
      (hyperfilterNat : Filter ℕ) (𝓝 0) := by
  have hb1 := S.isBoundedLiftSequence_pathLift 0 p
  have hb2 := S.isBoundedLiftSequence_pathLift 0 q
  have hb3 := S.isBoundedLiftSequence_pathLift g r
  have hf := ((hb1.liftValue S.weight).sub (hb2.liftValue S.weight)).sub (hb3.liftValue S.weight)
  have h0 : ultraOf _ hf = 0 := by
    rw [ultraOf_sub _ _ ((hb1.liftValue S.weight).sub (hb2.liftValue S.weight))
      (hb3.liftValue S.weight), ultraOf_sub _ _ (hb1.liftValue S.weight) (hb2.liftValue S.weight)]
    have e1 := S.liftSequenceValue_pathLift 0 p hb1
    have e2 := S.liftSequenceValue_pathLift 0 q hb2
    have e3 := S.liftSequenceValue_pathLift g r hb3
    rw [hp] at e1
    rw [hq] at e2
    rw [hr] at e3
    simp only [liftSequenceValue] at e1 e2 e3
    rw [e1, e2, e3]
    abel
  have t := tendsto_norm_ultraOf _ hf
  rw [h0, norm_zero] at t
  exact t

theorem tendsto_norm_hPart_pathLift_sub {g h : ℝ × ℝ × ℝ} (hg : g ∈ dyadicPoints)
    {p q r : List (Fin 2 × ℝ)} (hpd : ∀ s ∈ p, s.2 ∈ dyadicRationals)
    (hqd : ∀ s ∈ q, s.2 ∈ dyadicRationals) (hrd : ∀ s ∈ r, s.2 ∈ dyadicRationals)
    (hp : heisenbergMul 0 (pathProduct p) = h) (hq : heisenbergMul 0 (pathProduct q) = g)
    (hr : heisenbergMul g (pathProduct r) = h) :
    Tendsto (fun m => ‖hPart (S.pathLift 0 p m) - hPart (S.pathLift 0 q m) -
      hPart (S.pathLift g r m)‖) (hyperfilterNat : Filter ℕ) (𝓝 0) := by
  have t1 := (S.tendsto_pathLift zero_mem_dyadicPoints hpd).1
  have t2 := (S.tendsto_pathLift zero_mem_dyadicPoints hqd).1
  have t3 := (S.tendsto_pathLift hg hrd).1
  have hzero : ∀ m, S.referenceHSum p m - S.referenceHSum q m - S.referenceHSum r m = 0 := by
    intro m
    rw [S.referenceHSum_eq, S.referenceHSum_eq, S.referenceHSum_eq,
      fst_pathProduct_of_mul_eq hp, fst_pathProduct_of_mul_eq hq, fst_pathProduct_of_mul_eq hr,
      snd_fst_pathProduct_of_mul_eq hp, snd_fst_pathProduct_of_mul_eq hq,
      snd_fst_pathProduct_of_mul_eq hr]
    simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, sub_smul]
    abel
  refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) (by simpa using (t1.add t2).add t3)
  set X₁ := hPart (S.pathLift 0 p m)
  set X₂ := hPart (S.pathLift 0 q m)
  set X₃ := hPart (S.pathLift g r m)
  set R₁ := S.referenceHSum p m
  set R₂ := S.referenceHSum q m
  set R₃ := S.referenceHSum r m
  have e : X₁ - X₂ - X₃ = (X₁ - R₁) - (X₂ - R₂) - (X₃ - R₃) := by
    calc X₁ - X₂ - X₃ = (X₁ - R₁) - (X₂ - R₂) - (X₃ - R₃) + (R₁ - R₂ - R₃) := by abel
      _ = _ := by rw [hzero m, add_zero]
  rw [e]
  exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)

include S in
theorem exists_centralLOneMaps (hD : Tendsto Dk atTop atTop) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ K : Finset (ℝ × ℝ × ℝ), (∀ g ∈ K, g ∈ dyadicPoints) →
      CentralLOneMaps C c K := by
  set T : ℝ := ‖S.equivariantData.increment 0 0 1‖ + ‖S.equivariantData.increment 0 1 1‖ + 1
    with hTdef
  have hT : 1 ≤ T := by
    have := norm_nonneg (S.equivariantData.increment 0 0 1)
    have := norm_nonneg (S.equivariantData.increment 0 1 1)
    linarith
  obtain ⟨C, c, θ, hC, hc, hθ, hK⟩ := exists_centralLOneMaps_of_levels S.c_pos hT
  refine ⟨C, c, hC, hc, fun K hKd => ?_⟩
  classical
  obtain ⟨A, hA0, hA⟩ := hK K
  have hpath : ∀ g h : ℝ × ℝ × ℝ, ∃ p : List (Fin 2 × ℝ), g ∈ dyadicPoints →
      h ∈ dyadicPoints → (∀ s ∈ p, s.2 ∈ dyadicRationals) ∧
        heisenbergMul g (pathProduct p) = h ∧ pathLength p ≤ 14 * heisenbergDist g h := by
    intro g h
    by_cases hgh : g ∈ dyadicPoints ∧ h ∈ dyadicPoints
    · obtain ⟨p, hp⟩ := exists_dyadic_path hgh.1 hgh.2
      exact ⟨p, fun _ _ => hp⟩
    · exact ⟨[], fun h1 h2 => absurd ⟨h1, h2⟩ hgh⟩
  choose path hpath using hpath
  have hbd : ∀ g h : ℝ × ℝ × ℝ, ∃ B : ℝ, ∀ m, ‖liftPair (S.pathLift g (path g h) m)‖ ≤ B :=
    fun g h => S.isBoundedLiftSequence_pathLift g (path g h)
  choose B hB using hbd
  have hB0 : ∀ g h, 0 ≤ B g h := fun g h => (norm_nonneg _).trans (hB g h 0)
  have hdpos : ∀ g h : ℝ × ℝ × ℝ, g ≠ h → 0 < heisenbergDist g h := fun g h hne =>
    lt_of_le_of_ne (heisenbergDist_nonneg _ _) fun h0 => hne (heisenbergDist_eq_zero h0.symm)
  obtain ⟨F, hF⟩ : ∃ F : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ, ∀ q, F q =
      (2 * A * T * (B 0 q.2 + B 0 q.1 + B q.1 q.2) + 1) / (θ * heisenbergDist q.1 q.2) :=
    ⟨_, fun q => rfl⟩
  have hF0 : ∀ q, 0 ≤ F q := by
    intro q
    rw [hF]
    have := hB0 0 q.2
    have := hB0 0 q.1
    have := hB0 q.1 q.2
    have := heisenbergDist_nonneg q.1 q.2
    have : 0 ≤ A * T := mul_nonneg hA0 (by linarith)
    positivity
  set Dmin : ℝ := 1 + ∑ q ∈ K ×ˢ K, F q with hDmin
  have hD1 : 1 ≤ Dmin := by
    have := Finset.sum_nonneg fun q (_ : q ∈ K ×ˢ K) => hF0 q
    linarith
  have hE1 : ∀ᶠ m in (hyperfilterNat : Filter ℕ),
      Real.sqrt (∑ β, S.referenceWeight m β ^ 2) ≤ T := by
    have t0 := tendsto_norm_liftPair_minimalLifts S.weight (S.equivariantData.increment 0 0 1)
    have t1 := tendsto_norm_liftPair_minimalLifts S.weight (S.equivariantData.increment 0 1 1)
    filter_upwards [(tendsto_order.1 t0).2 (‖S.equivariantData.increment 0 0 1‖ + 1 / 2)
      (by linarith), (tendsto_order.1 t1).2 (‖S.equivariantData.increment 0 1 1‖ + 1 / 2)
      (by linarith)] with m h0 h1
    have hs := sqrt_sum_add_sq_le (ellPart (S.referenceLifts 0 m)) (ellPart (S.referenceLifts 1 m))
    have a0 : ‖ellPart (S.referenceLifts 0 m)‖ ≤
        ‖liftPair (minimalLifts S.weight (S.equivariantData.increment 0 0 1) m)‖ :=
      norm_ellPart_le _
    have a1 : ‖ellPart (S.referenceLifts 1 m)‖ ≤
        ‖liftPair (minimalLifts S.weight (S.equivariantData.increment 0 1 1) m)‖ :=
      norm_ellPart_le _
    have hs' : Real.sqrt (∑ β, S.referenceWeight m β ^ 2) ≤
        ‖ellPart (S.referenceLifts 0 m)‖ + ‖ellPart (S.referenceLifts 1 m)‖ := hs
    linarith
  have hE2 : ∀ᶠ m in (hyperfilterNat : Filter ℕ),
      ∀ β : foelnerSet m × Fin (S.r m), Dmin ≤ S.weight m β.2 := by
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (tendsto_atTop.mp hD Dmin)
    exact eventually_hyperfilterNat (eventually_atTop.mpr ⟨k₀, fun m hm β =>
      hk₀ (m + (β.2 : ℕ)) (by omega)⟩)
  have hE3 : ∀ q ∈ K ×ˢ K, ∀ᶠ m in (hyperfilterNat : Filter ℕ), q.1 ≠ q.2 →
      Real.sqrt (∑ β, S.pathError q.1 (path q.1 q.2) m β ^ 2) ≤
        θ * heisenbergDist q.1 q.2 := by
    intro q hq
    obtain ⟨hg, hh⟩ := Finset.mem_product.mp hq
    by_cases hne : q.1 = q.2
    · exact Eventually.of_forall fun m h => absurd hne h
    have hd := hdpos _ _ hne
    obtain ⟨hpd, -, -⟩ := hpath q.1 q.2 (hKd _ hg) (hKd _ hh)
    have t := (S.tendsto_pathLift (hKd _ hg) hpd).2
    filter_upwards [(tendsto_order.1 t).2 (θ * heisenbergDist q.1 q.2) (by positivity)]
      with m hm _
    rw [S.sqrt_sum_pathError_sq]
    exact hm.le
  have hE4 : ∀ q ∈ K ×ˢ K, ∀ᶠ m in (hyperfilterNat : Filter ℕ), q.1 ≠ q.2 →
      A * T * yNorm (fun β : foelnerSet m × Fin (S.r m) => S.scaleCount m β.2)
        (fun β => S.weight m β.2)
        (diffPoints (diffPoints (fun β => (S.pathLift 0 (path 0 q.2) m β).2)
          (fun β => (S.pathLift 0 (path 0 q.1) m β).2))
            fun β => (S.pathLift q.1 (path q.1 q.2) m β).2) ≤
        θ * heisenbergDist q.1 q.2 / 2 := by
    intro q hq
    obtain ⟨hg, hh⟩ := Finset.mem_product.mp hq
    by_cases hne : q.1 = q.2
    · exact Eventually.of_forall fun m h => absurd hne h
    have hd := hdpos _ _ hne
    obtain ⟨hpd1, hp1, -⟩ := hpath 0 q.2 zero_mem_dyadicPoints (hKd _ hh)
    obtain ⟨hpd2, hp2, -⟩ := hpath 0 q.1 zero_mem_dyadicPoints (hKd _ hg)
    obtain ⟨hpd3, hp3, -⟩ := hpath q.1 q.2 (hKd _ hg) (hKd _ hh)
    have t1 := S.tendsto_norm_liftValue_pathLift_sub hp1 hp2 hp3
    have t2 := S.tendsto_norm_hPart_pathLift_sub (hKd _ hg) hpd1 hpd2 hpd3 hp1 hp2 hp3
    have t3 := (t1.add t2).const_mul (A * T)
    rw [add_zero, mul_zero] at t3
    have hAT : 0 ≤ A * T := mul_nonneg hA0 (by linarith)
    filter_upwards [(tendsto_order.1 t3).2 (θ * heisenbergDist q.1 q.2 / 2) (by positivity)]
      with m hm _
    refine le_trans ?_ hm.le
    exact mul_le_mul_of_nonneg_left (yNorm_diffPoints_le (S.weight m) _ _ _) hAT
  have hE5 : ∀ q ∈ K ×ˢ K, ∀ᶠ m in (hyperfilterNat : Filter ℕ), q.1 ≠ q.2 →
      q.1.1 = q.2.1 → q.1.2.1 = q.2.2.1 →
      7 / 8 * S.c * heisenbergDist q.1 q.2 ≤
        yNorm (fun β : foelnerSet m × Fin (S.r m) => S.scaleCount m β.2)
          (fun β => S.weight m β.2) (fun β => (S.pathLift q.1 (path q.1 q.2) m β).2) := by
    intro q hq
    obtain ⟨hg, hh⟩ := Finset.mem_product.mp hq
    by_cases hcen : q.1 ≠ q.2 ∧ q.1.1 = q.2.1 ∧ q.1.2.1 = q.2.2.1
    swap
    · exact Eventually.of_forall fun m h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hcen
    obtain ⟨hne, h1, h2⟩ := hcen
    have hd := hdpos _ _ hne
    obtain ⟨hpd, hp, -⟩ := hpath q.1 q.2 (hKd _ hg) (hKd _ hh)
    have hb := S.isBoundedLiftSequence_pathLift q.1 (path q.1 q.2)
    have tv := tendsto_norm_ultraOf _ (hb.liftValue S.weight)
    have ev : ultraOf _ (hb.liftValue S.weight) = S.averaging.map q.2 - S.averaging.map q.1 := by
      have e := S.liftSequenceValue_pathLift q.1 (path q.1 q.2) hb
      rw [hp] at e
      exact e
    rw [ev] at tv
    have th : Tendsto (fun m => ‖hPart (S.pathLift q.1 (path q.1 q.2) m)‖)
        (hyperfilterNat : Filter ℕ) (𝓝 0) := by
      have t := (S.tendsto_pathLift (hKd _ hg) hpd).1
      have hz : ∀ m, S.referenceHSum (path q.1 q.2) m = 0 := by
        intro m
        rw [S.referenceHSum_eq, fst_pathProduct_of_mul_eq hp, snd_fst_pathProduct_of_mul_eq hp,
          h1, h2, sub_self, sub_self, zero_smul, zero_smul, add_zero]
      simpa [hz] using t
    have hlow := S.le_norm_map_sub (hKd _ hg) (hKd _ hh) h1 h2
    rw [norm_sub_rev] at hlow
    have tt := tv.sub th
    rw [sub_zero] at tt
    have hcd := mul_pos S.c_pos hd
    filter_upwards [(tendsto_order.1 tt).1 (7 / 8 * S.c * heisenbergDist q.1 q.2)
      (by linarith)] with m hm _ _ _
    exact hm.le.trans (norm_liftValue_sub_le_yNorm (S.weight m) _)
  have hall := hE1.and (hE2.and ((eventually_all_finset _).mpr hE3 |>.and
    (((eventually_all_finset _).mpr hE4).and ((eventually_all_finset _).mpr hE5))))
  obtain ⟨m, h1, h2, h3, h4, h5⟩ := hall.exists
  have H1 : ∀ g ∈ K, ∀ h ∈ K, ∀ β : foelnerSet m × Fin (S.r m),
      listLOneNorm (S.pathLift g (path g h) m β).2 ≤
        14 * heisenbergDist g h * S.referenceWeight m β + |S.pathError g (path g h) m β| := by
    intro g hg h hh β
    obtain ⟨-, -, hlen⟩ := hpath g h (hKd g hg) (hKd h hh)
    have r1 : S.referenceEllSum (path g h) m β ≤ pathLength (path g h) * S.referenceWeight m β :=
      S.referenceEllSum_apply_le (path g h) m β
    have hw : 0 ≤ S.referenceWeight m β :=
      add_nonneg (listLOneNorm_nonneg _) (listLOneNorm_nonneg _)
    have r2 : pathLength (path g h) * S.referenceWeight m β ≤
        14 * heisenbergDist g h * S.referenceWeight m β := mul_le_mul_of_nonneg_right hlen hw
    have e : listLOneNorm (S.pathLift g (path g h) m β).2 =
        S.referenceEllSum (path g h) m β + S.pathError g (path g h) m β := by
      simp only [pathError, PiLp.sub_apply, ellPart]
      ring
    rw [e]
    have := le_abs_self (S.pathError g (path g h) m β)
    linarith
  have H3 : ∀ g ∈ K, ∀ h ∈ K, g ≠ h →
      A * (T * yNorm (fun β : foelnerSet m × Fin (S.r m) => S.scaleCount m β.2)
        (fun β => S.weight m β.2)
        (diffPoints (diffPoints (fun β => (S.pathLift 0 (path 0 h) m β).2)
          (fun β => (S.pathLift 0 (path 0 g) m β).2))
            fun β => (S.pathLift g (path g h) m β).2) +
        weightedEll (S.referenceWeight m)
          (diffPoints (diffPoints (fun β => (S.pathLift 0 (path 0 h) m β).2)
            (fun β => (S.pathLift 0 (path 0 g) m β).2))
              fun β => (S.pathLift g (path g h) m β).2) / Dmin) ≤
        θ * heisenbergDist g h := by
    intro g hg h hh hne
    have hd := hdpos _ _ hne
    have hgh : (g, h) ∈ K ×ˢ K := Finset.mem_product.mpr ⟨hg, hh⟩
    have hA4 := h4 (g, h) hgh hne
    have b1 := weightedEll_lift_le (t := S.referenceWeight m) (S.pathLift 0 (path 0 h) m)
    have b2 := weightedEll_lift_le (t := S.referenceWeight m) (S.pathLift 0 (path 0 g) m)
    have b3 := weightedEll_lift_le (t := S.referenceWeight m) (S.pathLift g (path g h) m)
    have hs0 : 0 ≤ Real.sqrt (∑ β, S.referenceWeight m β ^ 2) := Real.sqrt_nonneg _
    have c1 := mul_le_mul_of_nonneg_left (hB 0 h m) hs0
    have c2 := mul_le_mul_of_nonneg_left (hB 0 g m) hs0
    have c3 := mul_le_mul_of_nonneg_left (hB g h m) hs0
    have c4 := mul_le_mul_of_nonneg_right h1 (add_nonneg (add_nonneg (hB0 0 h) (hB0 0 g))
      (hB0 g h))
    have hwE : weightedEll (S.referenceWeight m)
        (diffPoints (diffPoints (fun β => (S.pathLift 0 (path 0 h) m β).2)
          (fun β => (S.pathLift 0 (path 0 g) m β).2))
            fun β => (S.pathLift g (path g h) m β).2) ≤ T * (B 0 h + B 0 g + B g h) := by
      rw [weightedEll_diffPoints, weightedEll_diffPoints]
      nlinarith
    have hFgh : F (g, h) = (2 * A * T * (B 0 h + B 0 g + B g h) + 1) /
        (θ * heisenbergDist g h) := hF (g, h)
    have hterm : F (g, h) ≤ Dmin - 1 := by
      have := Finset.single_le_sum (f := F) (fun q _ => hF0 q) hgh
      linarith
    rw [hFgh, div_le_iff₀ (by positivity)] at hterm
    have hDpos : 0 < Dmin := by linarith
    have hAw : A * (weightedEll (S.referenceWeight m)
        (diffPoints (diffPoints (fun β => (S.pathLift 0 (path 0 h) m β).2)
          (fun β => (S.pathLift 0 (path 0 g) m β).2))
            fun β => (S.pathLift g (path g h) m β).2) / Dmin) ≤
        θ * heisenbergDist g h / 2 := by
      rw [mul_div_assoc', div_le_iff₀ hDpos]
      have := mul_le_mul_of_nonneg_left hwE hA0
      have hθd : 0 < θ * heisenbergDist g h := by positivity
      nlinarith
    nlinarith
  exact hA (fun β : foelnerSet m × Fin (S.r m) => S.scaleCount m β.2) (fun β => S.weight m β.2)
    hD1 h2 (S.referenceWeight m)
    (fun β => add_nonneg (listLOneNorm_nonneg _) (listLOneNorm_nonneg _)) h1
    (fun g β => (S.pathLift 0 (path 0 g) m β).2) (fun g h β => (S.pathLift g (path g h) m β).2)
    (fun g h β => S.pathError g (path g h) m β) H1
    (fun g hg h hh hne => h3 (g, h) (Finset.mem_product.mpr ⟨hg, hh⟩) hne) H3
    (fun g hg h hh hne hc1 hc2 => h5 (g, h) (Finset.mem_product.mpr ⟨hg, hh⟩) hne hc1 hc2)

end TailSystem

end

end B0207
