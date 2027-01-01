module

public import B0198.Moment.Means.WeightedCounts

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment B0198.Moment.Cube Finset Filter Topology

variable {D : Datum}

def LabelTuple (d : LowDatum D) (k X : ℕ) (x : FrameData D k) (t : ActiveTuple k D.F) : Prop :=
  (mkFrame d k X x).IsAdmissible t ∧ ∃ t₁, (mkFrame d k X x).IsAdmissible t₁ ∧
    (mkFrame d k X x).twistAt t₁ ∈ Good' D k X ∧
    tableOf (mkFrame d k X x) t = tableOf (mkFrame d k X x) t₁

def LabelBound (d : LowDatum D) (k m : ℕ) (C : ℝ) (X : ℕ) (x : FrameData D k) : Prop :=
  ∃ S : Finset ((mkFrame d k X x).StrictLabel m),
    (∀ t, LabelTuple d k X x t → ∀ θ ∈ representatives d m ((mkFrame d k X x).twistAt t),
      (mkFrame d k X x).strictLabel m t θ ∈ S) ∧
    (S.card : ℝ) ≤ Real.exp (C * (1 + bOf X) ^ 2)

theorem labelTuple_of_good {d : LowDatum D} {k X : ℕ} {x : FrameData D k}
    {t : ActiveTuple k D.F} (ht : t ∈ goodTuples d k X x) : LabelTuple d k X x t := by
  obtain ⟨p, hp, hch⟩ := ht
  have hc := chosenData_isChosen hch
  have had : (mkFrame d k X x).IsAdmissible t := hc.1
  have htw : (mkFrame d k X x).twistAt t = p.1 := hc.2.1
  exact ⟨had, t, had, htw ▸ hp.1.2.1, rfl⟩

theorem labelTuple_of_relevant {d : LowDatum D} {k X R : ℕ} {x : FrameData D k}
    {t : ActiveTuple k D.F} (ht : t ∈ relevantTuples d k X R x) : LabelTuple d k X x t := by
  classical
  have h := (Finset.mem_filter.mp ht).2
  exact ⟨h.1, table_mem_tableSet h.2⟩

theorem card_columnSet_le {d : LowDatum D} {k X : ℕ} {C : ℝ}
    (hfin : B0198.Arithmetic.Statements.FiniteDiscriminantSublevels.{0}) {x : FrameData D k}
    (hS : LabelBound d k 2 C X x) :
    ((columnSet_finite d k X hfin x).toFinset.card : ℝ) ≤ Real.exp (C * (1 + bOf X) ^ 2) := by
  obtain ⟨S, hS, hc⟩ := hS
  refine le_trans ?_ hc
  refine Nat.cast_le.mpr (Finset.card_le_card fun ℓ hℓ => ?_)
  rw [Set.Finite.mem_toFinset] at hℓ
  obtain ⟨p, hp, t, hch, rfl⟩ := hℓ
  have hc' := chosenData_isChosen hch
  have htw : (mkFrame d k X x).twistAt t = p.1 := hc'.2.1
  refine hS t (labelTuple_of_good ⟨p, hp, hch⟩) p.2 ?_
  rw [htw]
  exact hp.2.1

theorem card_labelSet_le {d : LowDatum D} {k X : ℕ} {C : ℝ}
    (hfin : B0198.Arithmetic.Statements.FiniteDiscriminantSublevels.{0}) {x : FrameData D k}
    (hS : LabelBound d k 3 C X x) :
    ((labelSet_finite d k X hfin x).toFinset.card : ℝ) ≤ Real.exp (C * (1 + bOf X) ^ 2) := by
  classical
  obtain ⟨S, hS, hc⟩ := hS
  refine le_trans ?_ hc
  refine Nat.cast_le.mpr (Finset.card_le_card fun ℓ hℓ => ?_)
  rw [Set.Finite.mem_toFinset] at hℓ
  obtain ⟨t, ht, c, hcm, rfl⟩ := hℓ
  have hc3 : c ∈ representatives d 3 ((mkFrame d k X x).twistAt t) := by
    have := hcm
    simp only [fullThree, Finset.mem_filter, Set.Finite.mem_toFinset] at this
    exact this.1
  exact hS t (labelTuple_of_good ht) c hc3

theorem card_liftSetOf_le {d : LowDatum D} {k X R : ℕ} {C : ℝ} {x : FrameData D k}
    (hS : LabelBound d k (k + 1) C X x) :
    ((liftSetOf d k X R x).card : ℝ) ≤ Real.exp (C * (1 + bOf X) ^ 2) := by
  classical
  obtain ⟨S, hS, hc⟩ := hS
  refine le_trans ?_ hc
  refine Nat.cast_le.mpr (Finset.card_le_card fun ℓ hℓ => ?_)
  unfold liftSetOf at hℓ
  obtain ⟨t, ht, hℓ⟩ := Finset.mem_biUnion.mp hℓ
  obtain ⟨c, -, hℓ⟩ := Finset.mem_biUnion.mp hℓ
  obtain ⟨θ, hθ, rfl, -⟩ := (mem_liftLabels (mkFrame d k X x) t c ℓ).mp hℓ
  exact hS t (labelTuple_of_relevant ht) θ hθ

theorem liftExponent_le (hbig : Arith.IsEnlargedAll) (hsec : Local.SectionFamilies)
    (hsup : Arith.SupportMoments) (hcount : StrictLabelCount) (d : LowDatum D) (R k : ℕ)
    (hk : 7 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℕ in atTop, ∀ x ∈ frameSet d k X,
      (liftExponent d k X R x : ℝ) ≤ C * (1 + bOf X) := by
  classical
  obtain ⟨hC₀, -⟩ := regConstK'_pos (D := D) hsup hbig (k := k) (by omega)
  obtain ⟨C, hC⟩ := hcount D d (k + 1) k ((regConstK' D k).1) hC₀
  refine ⟨|C|, abs_nonneg C, ?_⟩
  filter_upwards [tendsto_loglog_atTop.eventually_ge_atTop 0] with X hb0 x hx
  have hb : 0 ≤ 1 + bOf X := by
    change 0 ≤ 1 + Real.log (Real.log X)
    linarith
  have hina : ((mkFrame d k X x).inactive.card : ℝ) ≤ (regConstK' D k).1 * (1 + bOf X) := by
    obtain ⟨a, ha, hsub⟩ := inactive_card_le hbig hsec hx
    have h1 : ((oddSupport (enlargedSet D) a).ncard : ℝ) ≤ (regConstK' D k).1 * bOf X :=
      ha.2.1.1
    have h2 : ((mkFrame d k X x).inactive.card : ℝ) ≤ (oddSupport (enlargedSet D) a).ncard := by
      rw [← Set.ncard_coe_finset]
      exact_mod_cast Set.ncard_le_ncard hsub (B0198.Moment.Cube.oddSupport_finite _ a)
    nlinarith
  have hall : ∀ t ∈ relevantTuples d k X R x, ∀ c ∈ fullThree (mkFrame d k X x) t,
      ((liftLabels (mkFrame d k X x) t c).card : ℝ) ≤ 2 ^ (C * (1 + bOf X)) := by
    intro t ht c _
    have hadm : (mkFrame d k X x).IsAdmissible t := (Finset.mem_filter.mp ht).2.1
    obtain ⟨hfin', hle⟩ := hC (mkFrame d k X x) t rfl rfl hina hadm
    refine le_trans ?_ hle
    rw [← Set.ncard_coe_finset]
    refine Nat.cast_le.mpr (Set.ncard_le_ncard (fun ℓ hℓ => ?_) hfin')
    obtain ⟨θ, hθ, rfl, -⟩ := (mem_liftLabels (mkFrame d k X x) t c ℓ).mp hℓ
    exact ⟨θ, hθ, rfl⟩
  set N := (relevantTuples d k X R x).sup fun t =>
    (fullThree (mkFrame d k X x) t).sup fun c => (liftLabels (mkFrame d k X x) t c).card
  have hN : (N : ℝ) ≤ 2 ^ (C * (1 + bOf X)) := by
    obtain ⟨t, ht, e⟩ | h0 : (∃ t ∈ relevantTuples d k X R x, N =
        (fullThree (mkFrame d k X x) t).sup fun c => (liftLabels (mkFrame d k X x) t c).card) ∨
          N = 0 := by
      rcases (relevantTuples d k X R x).eq_empty_or_nonempty with h | h
      · right
        simp [N, h]
      · left
        obtain ⟨t, ht, e⟩ := Finset.exists_mem_eq_sup _ h fun t =>
          (fullThree (mkFrame d k X x) t).sup fun c => (liftLabels (mkFrame d k X x) t c).card
        exact ⟨t, ht, e⟩
    · rw [e]
      rcases (fullThree (mkFrame d k X x) t).eq_empty_or_nonempty with h | h
      · simp only [h, Finset.sup_empty, Nat.bot_eq_zero, Nat.cast_zero]
        positivity
      · obtain ⟨c, hc, e'⟩ := Finset.exists_mem_eq_sup _ h fun c =>
          (liftLabels (mkFrame d k X x) t c).card
        rw [e']
        exact hall t ht c hc
    · rw [h0, Nat.cast_zero]
      positivity
  have hN' : (N : ℝ) ≤ 2 ^ (|C| * (1 + bOf X)) :=
    hN.trans (Real.rpow_le_rpow_of_exponent_le one_le_two
      (mul_le_mul_of_nonneg_right (le_abs_self C) hb))
  unfold liftExponent
  change (Nat.log 2 N : ℝ) ≤ _
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · rw [h0, Nat.log_zero_right, Nat.cast_zero]
    exact mul_nonneg (abs_nonneg C) hb
  · have h2 : ((2 ^ Nat.log 2 N : ℕ) : ℝ) ≤ N := by
      exact_mod_cast Nat.pow_log_le_self 2 hpos.ne'
    have h3 : (2 : ℝ) ^ (Nat.log 2 N : ℝ) ≤ 2 ^ (|C| * (1 + bOf X)) := by
      rw [Real.rpow_natCast]
      push_cast at h2
      exact h2.trans hN'
    exact (Real.rpow_le_rpow_left_iff one_lt_two).mp h3

theorem specificationCount_of (hfin : B0198.Arithmetic.Statements.FiniteDiscriminantSublevels.{0})
    (d : LowDatum D) (R k : ℕ)
    (htab : ∃ C : ℝ, ∀ᶠ X : ℕ in atTop, ∀ x ∈ frameSet d k X,
      ((tableSet_finite d k X hfin R x).toFinset.card : ℝ) ≤ Real.exp (C * (1 + bOf X) ^ 3))
    (h2 : ∃ C : ℝ, ∀ᶠ X : ℕ in atTop, ∀ x ∈ frameSet d k X, LabelBound d k 2 C X x)
    (h3 : ∃ C : ℝ, ∀ᶠ X : ℕ in atTop, ∀ x ∈ frameSet d k X, LabelBound d k 3 C X x) :
    ∃ C : ℝ, ∀ᶠ X : ℕ in atTop, ∀ x ∈ frameSet d k X,
      ((tableSet_finite d k X hfin R x).toFinset.card : ℝ) *
        (columnSet_finite d k X hfin x).toFinset.card *
          (labelSet_finite d k X hfin x).toFinset.card ≤ Real.exp (C * (1 + bOf X) ^ 3) := by
  obtain ⟨C₁, hC₁⟩ := htab
  obtain ⟨C₂, hC₂⟩ := h2
  obtain ⟨C₃, hC₃⟩ := h3
  refine ⟨|C₁| + |C₂| + |C₃|, ?_⟩
  filter_upwards [hC₁, hC₂, hC₃, tendsto_loglog_atTop.eventually_ge_atTop 0] with X e1 e2 e3 hb0
    x hx
  have hb : 0 ≤ bOf X := hb0
  have hu : 1 ≤ 1 + bOf X := by linarith
  have hsq : (1 + bOf X) ^ 2 ≤ (1 + bOf X) ^ 3 := pow_le_pow_right₀ hu (by norm_num)
  have hc2 := card_columnSet_le hfin (e2 x hx)
  have hc3 := card_labelSet_le hfin (e3 x hx)
  have ht := e1 x hx
  calc _ ≤ Real.exp (C₁ * (1 + bOf X) ^ 3) * Real.exp (C₂ * (1 + bOf X) ^ 2) *
        Real.exp (C₃ * (1 + bOf X) ^ 2) := by gcongr
    _ = Real.exp (C₁ * (1 + bOf X) ^ 3 + C₂ * (1 + bOf X) ^ 2 + C₃ * (1 + bOf X) ^ 2) := by
        rw [Real.exp_add, Real.exp_add]
    _ ≤ _ := by
        gcongr
        have hp3 : 0 ≤ (1 + bOf X) ^ 3 := by positivity
        have hp2 : 0 ≤ (1 + bOf X) ^ 2 := by positivity
        have a1 := mul_le_mul_of_nonneg_right (le_abs_self C₁) hp3
        have a2 := (mul_le_mul_of_nonneg_right (le_abs_self C₂) hp2).trans
          (mul_le_mul_of_nonneg_left hsq (abs_nonneg C₂))
        have a3 := (mul_le_mul_of_nonneg_right (le_abs_self C₃) hp2).trans
          (mul_le_mul_of_nonneg_left hsq (abs_nonneg C₃))
        nlinarith

theorem liftPowerBound_of (hbig : Arith.IsEnlargedAll) (hsec : Local.SectionFamilies)
    (hsup : Arith.SupportMoments) (hcount : StrictLabelCount) (d : LowDatum D) (R k : ℕ)
    (hk : 7 ≤ k)
    (h : ∃ C : ℝ, ∀ᶠ X : ℕ in atTop, ∀ x ∈ frameSet d k X, LabelBound d k (k + 1) C X x) :
    ∃ C : ℝ, ∀ᶠ X : ℕ in atTop, ∀ x ∈ frameSet d k X,
      (1 + ((liftSetOf d k X R x).card : ℝ)) ^ (liftExponent d k X R x + 1) ≤
        Real.exp (C * (1 + bOf X) ^ 3) := by
  obtain ⟨C₁, hC₁⟩ := h
  obtain ⟨C₂, hC₂0, hC₂⟩ := liftExponent_le hbig hsec hsup hcount d R k hk
  refine ⟨(|C₁| + 1) * (C₂ + 1), ?_⟩
  filter_upwards [hC₁, hC₂, tendsto_loglog_atTop.eventually_ge_atTop 0] with X e1 e2 hb0 x hx
  have hb : 0 ≤ bOf X := hb0
  set u := 1 + bOf X with hudef
  have hu : 1 ≤ u := by linarith
  set N := ((liftSetOf d k X R x).card : ℝ)
  have hN := card_liftSetOf_le (R := R) (e1 x hx)
  have he := e2 x hx
  have h1N : 1 ≤ 1 + N := by
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    linarith
  have hbase : 1 + N ≤ Real.exp (|C₁| * u ^ 2 + 1) := by
    have hy : Real.exp (C₁ * u ^ 2) ≤ Real.exp (|C₁| * u ^ 2) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self C₁) (by positivity))
    have h1 : 1 ≤ Real.exp (|C₁| * u ^ 2) := Real.one_le_exp (by positivity)
    have h2 : 2 ≤ Real.exp 1 := by
      have := Real.add_one_le_exp 1
      linarith
    rw [Real.exp_add]
    nlinarith
  have hexp : ((liftExponent d k X R x + 1 : ℕ) : ℝ) ≤ C₂ * u + 1 := by
    push_cast
    linarith
  calc (1 + N) ^ (liftExponent d k X R x + 1)
      = (1 + N) ^ (((liftExponent d k X R x + 1 : ℕ)) : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (1 + N) ^ (C₂ * u + 1) := Real.rpow_le_rpow_of_exponent_le h1N hexp
    _ ≤ Real.exp (|C₁| * u ^ 2 + 1) ^ (C₂ * u + 1) :=
        Real.rpow_le_rpow (by linarith) hbase (by positivity)
    _ = Real.exp ((|C₁| * u ^ 2 + 1) * (C₂ * u + 1)) := (Real.exp_mul _ _).symm
    _ ≤ _ := by
        refine Real.exp_le_exp.mpr ?_
        have hu2 : u ≤ u ^ 3 := by nlinarith
        have hu1 : 1 ≤ u ^ 3 := by nlinarith
        have hu3 : u ^ 2 ≤ u ^ 3 := by nlinarith
        have hA := abs_nonneg C₁
        show (|C₁| * u ^ 2 + 1) * (C₂ * u + 1) ≤ (|C₁| + 1) * (C₂ + 1) * u ^ 3
        have l1 : (|C₁| * u ^ 2 + 1) * (C₂ * u + 1) =
            |C₁| * C₂ * u ^ 3 + |C₁| * u ^ 2 + C₂ * u + 1 := by ring
        have l2 : (|C₁| + 1) * (C₂ + 1) * u ^ 3 =
            |C₁| * C₂ * u ^ 3 + |C₁| * u ^ 3 + C₂ * u ^ 3 + u ^ 3 := by ring
        rw [l1, l2]
        linarith [mul_le_mul_of_nonneg_left hu2 hC₂0, mul_le_mul_of_nonneg_left hu3 hA]

end B0198.Moment.Means
