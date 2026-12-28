module

public import B0175.Chains.TwistedChain
public import B0175.Entropy.Digits
public import B0175.Entropy.MarkerEntropy
public import B0175.Entropy.EveryValue

@[expose] public section

namespace B0175

open Filter Topology MeasureTheory Lueck

section Transfer

variable {D Γ : Type*} [Group D] [Group Γ] {θ : D →* Γ}

theorem eventually_notMem_map_sup {c : ℕ → Subgroup Γ} [∀ j, (c j).Normal]
    (hθsep : ∀ g ∉ θ.range, ∀ᶠ j in atTop, g ∉ θ.range ⊔ c j) {H : Subgroup D}
    (hH : ∀ d ∉ H, ∀ᶠ j in atTop, d ∉ H ⊔ (c j).comap θ) {g : Γ} (hg : g ∉ H.map θ) :
    ∀ᶠ j in atTop, g ∉ H.map θ ⊔ c j := by
  by_cases hgθ : g ∈ θ.range
  · obtain ⟨d, rfl⟩ := hgθ
    have hd : d ∉ H := fun h => hg (Subgroup.mem_map_of_mem θ h)
    filter_upwards [hH d hd] with j hj hmem
    obtain ⟨x, hx, r, hr, e⟩ := exists_mul_of_mem_sup hmem
    obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.1 hx
    apply hj
    have hr' : a⁻¹ * d ∈ (c j).comap θ := by
      rw [Subgroup.mem_comap, map_mul, map_inv, e, inv_mul_cancel_left]
      exact hr
    have e' : d = a * (a⁻¹ * d) := by group
    rw [e']
    exact Subgroup.mul_mem_sup ha hr'
  · filter_upwards [hθsep g hgθ] with j hj hmem
    exact hj (sup_le_sup_right (Subgroup.map_le_range θ H) _ hmem)

theorem pow_apply_of_comm {τ : MulAut Γ} {τD : MulAut D} (h : ∀ d, τ (θ d) = θ (τD d))
    (m : ℕ) (d : D) : (τ ^ m) (θ d) = θ ((τD ^ m) d) := by
  induction m generalizing d with
  | zero => simp only [pow_zero, MulAut.one_apply]
  | succ m ih => rw [pow_succ, pow_succ, MulAut.mul_apply, MulAut.mul_apply, h, ih]

theorem eventually_notMem_range_sup_comap {G : ℕ → Subgroup Γ} [∀ j, (G j).Normal]
    (hG : Antitone G) (hsup : ⨅ j, (θ.range ⊔ G j) = θ.range) (τ : MulAut Γ) (τD : MulAut D)
    (hτ : ∀ d, τ (θ d) = θ (τD d)) {g : Γ} (hg : g ∉ θ.range) :
    ∀ᶠ j in atTop, g ∉ θ.range ⊔ (G j).comap τ.toMonoidHom := by
  have hτg : τ g ∉ θ.range := by
    rintro ⟨d, hd⟩
    apply hg
    refine ⟨τD.symm d, τ.injective ?_⟩
    rw [hτ, MulEquiv.apply_symm_apply, hd]
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, τ g ∉ θ.range ⊔ G j₀ := by
    by_contra hc
    push Not at hc
    apply hτg
    rw [← hsup]
    exact Subgroup.mem_iInf.2 hc
  filter_upwards [eventually_ge_atTop j₀] with j hj hmem
  have hn : ((G j).comap τ.toMonoidHom).Normal := (inferInstance : (G j).Normal).comap _
  obtain ⟨x, hx, r, hr, e⟩ := exists_mul_of_mem_sup hmem
  obtain ⟨d, rfl⟩ := hx
  apply hj₀
  have hr' : τ r ∈ G j := hr
  rw [e, map_mul, hτ]
  exact sup_le_sup_left (hG hj) _ (Subgroup.mul_mem_sup ⟨τD d, rfl⟩ hr')

theorem infinite_quotient_map (hθ : Function.Injective θ) (H : Subgroup D) [Infinite (D ⧸ H)] :
    Infinite (Γ ⧸ H.map θ) := by
  refine Infinite.of_injective (fun x : D ⧸ H => ((θ x.out : Γ) : Γ ⧸ H.map θ))
    fun x y h => ?_
  have h' : (θ x.out)⁻¹ * θ y.out ∈ H.map θ := QuotientGroup.eq.1 h
  rw [← map_inv, ← map_mul] at h'
  obtain ⟨a, ha, e⟩ := Subgroup.mem_map.1 h'
  rw [← QuotientGroup.out_eq' x, ← QuotientGroup.out_eq' y, QuotientGroup.eq, ← hθ e]
  exact ha

end Transfer

section Sequence

variable (S : Lueck.Setting) {Γ : Type*} [Group Γ] {θ : ExtendedGroup S →* Γ}
  (hθ : Function.Injective θ)

variable (θ) in
noncomputable abbrev markerSubgroup : Subgroup Γ := (cyclicPreimage S).map θ

noncomputable def markerPhase : markerSubgroup S θ →* Multiplicative ℤ :=
  (phaseHom S).comp ((cyclicPreimage S).subtype.comp
    (Subgroup.equivMapOfInjective (cyclicPreimage S) θ hθ).symm.toMonoidHom)

theorem markerPhase_apply {d : ExtendedGroup S} (hd : d ∈ cyclicPreimage S) :
    markerPhase S hθ ⟨θ d, Subgroup.mem_map_of_mem θ hd⟩ = phaseHom S d := by
  have e : (⟨θ d, Subgroup.mem_map_of_mem θ hd⟩ : markerSubgroup S θ) =
      Subgroup.equivMapOfInjective (cyclicPreimage S) θ hθ ⟨d, hd⟩ := Subtype.ext rfl
  rw [markerPhase, e]
  simp

theorem exists_markerPhase (m : markerSubgroup S θ) :
    ∃ d ∈ cyclicPreimage S, θ d = m ∧ markerPhase S hθ m = phaseHom S d := by
  obtain ⟨d, hd, e⟩ := Subgroup.mem_map.1 m.2
  refine ⟨d, hd, e, ?_⟩
  have h : m = ⟨θ d, Subgroup.mem_map_of_mem θ hd⟩ := Subtype.ext e.symm
  rw [h, markerPhase_apply S hθ hd]

theorem inr_mem_cyclicPreimage :
    (Monoid.Coprod.inr (FreeGroup.of 0) : ExtendedGroup S) ∈ cyclicPreimage S := by
  show Monoid.Coprod.snd (Monoid.Coprod.inr (FreeGroup.of (0 : Fin 2)) : ExtendedGroup S) ∈
    Subgroup.zpowers (FreeGroup.of 0)
  rw [Monoid.Coprod.snd_apply_inr]
  exact Subgroup.mem_zpowers _

theorem baseInclusion_mem_cyclicPreimage (g : S.G) : baseInclusion S g ∈ cyclicPreimage S := by
  rw [← positionEmbedding_one]
  exact positionEmbedding_mem_cyclicPreimage S 1 g

noncomputable def markerGenerator : markerSubgroup S θ :=
  ⟨θ (Monoid.Coprod.inr (FreeGroup.of 0)), Subgroup.mem_map_of_mem θ (inr_mem_cyclicPreimage S)⟩

noncomputable def markerOrderElement : markerSubgroup S θ :=
  ⟨θ (baseInclusion S (freeEmbedding S (FreeGroup.of 0))),
    Subgroup.mem_map_of_mem θ (baseInclusion_mem_cyclicPreimage S _)⟩

theorem markerPhase_markerGenerator :
    markerPhase S hθ (markerGenerator S) = Multiplicative.ofAdd 1 := by
  rw [markerGenerator, markerPhase_apply S hθ (inr_mem_cyclicPreimage S), phaseHom_inr_of_zero]

theorem markerPhase_markerOrderElement : markerPhase S hθ (markerOrderElement S) = 1 := by
  rw [markerOrderElement, markerPhase_apply S hθ (baseInclusion_mem_cyclicPreimage S _),
    ← positionEmbedding_one, phaseHom_positionEmbedding]

noncomputable def positionNumber (s : ℕ) : Fin s × MarkerClass S.p → ℕ :=
  (Countable.exists_injective_nat (Fin s × MarkerClass S.p)).choose

theorem positionNumber_injective (s : ℕ) : Function.Injective (positionNumber S s) :=
  (Countable.exists_injective_nat (Fin s × MarkerClass S.p)).choose_spec

noncomputable abbrev positionExponent (s : ℕ) (i : Fin s) (κ : MarkerClass S.p) : ℕ :=
  S.p ^ positionNumber S s (i, κ)

variable (θ) in
noncomputable abbrev sequencePosition (s : ℕ) (i : Fin s) (κ : MarkerClass S.p) : Subgroup Γ :=
  positionSubgroup S θ (positionExponent S s i κ)

noncomputable abbrev sequenceFactor (s : ℕ) (i : Fin s) (κ : MarkerClass S.p) :
    AddSubgroup (sequencePosition S θ s i κ → Fin (Module.finrank (ZMod S.p) S.F) → ZMod S.p) :=
  transport (sequencePosition S θ s i κ)
    (MonoidHom.ofInjective (comp_positionEmbedding_injective S hθ (positionExponent S s i κ)))
    (fieldCoordinates S) (limitSubspace S 0)

theorem isClosed_sequenceFactor (s : ℕ) (i : Fin s) (κ : MarkerClass S.p) :
    IsClosed (sequenceFactor S hθ s i κ : Set (sequencePosition S θ s i κ →
      Fin (Module.finrank (ZMod S.p) S.F) → ZMod S.p)) :=
  isClosed_transport_limitSubspace _

theorem shift_mem_sequenceFactor (s : ℕ) (i : Fin s) (κ : MarkerClass S.p)
    (l₀ : sequencePosition S θ s i κ)
    {y : sequencePosition S θ s i κ → Fin (Module.finrank (ZMod S.p) S.F) → ZMod S.p}
    (hy : y ∈ sequenceFactor S hθ s i κ) :
    (fun l => y (l₀ * l)) ∈ sequenceFactor S hθ s i κ := by
  unfold sequenceFactor at hy ⊢
  refine shift_mem_transport ?_ l₀ hy
  intro g₀ f hf
  exact shift_mem_limitSubspace _ hf g₀

theorem sequenceFactor_subset_finiteTypeSubshift (s : ℕ) (i : Fin s) (κ : MarkerClass S.p) :
    (sequenceFactor S hθ s i κ : Set (sequencePosition S θ s i κ →
      Fin (Module.finrank (ZMod S.p) S.F) → ZMod S.p)) ⊆
      finiteTypeSubshift (sequencePosition S θ s i κ)
        (transportWindow S (MonoidHom.ofInjective
          (comp_positionEmbedding_injective S hθ (positionExponent S s i κ))))
        (transportPattern S (MonoidHom.ofInjective
          (comp_positionEmbedding_injective S hθ (positionExponent S s i κ)))
          (fieldCoordinates S)) := by
  intro y hy
  rw [finiteTypeSubshift_transportPattern]
  exact limitSubspace_le_gridPolynomials _ hy

theorem sequencePosition_le (s : ℕ) (i : Fin s) (κ : MarkerClass S.p) :
    sequencePosition S θ s i κ ≤ markerSubgroup S θ := by
  rintro _ ⟨a, rfl⟩
  exact Subgroup.mem_map_of_mem θ (positionEmbedding_mem_cyclicPreimage S _ a)

theorem markerPhase_eq_one_of_mem (s : ℕ) (i : Fin s) (κ : MarkerClass S.p)
    (m : markerSubgroup S θ) (hm : (m : Γ) ∈ sequencePosition S θ s i κ) :
    markerPhase S hθ m = 1 := by
  obtain ⟨a, ha⟩ := hm
  obtain ⟨d, -, e, h⟩ := exists_markerPhase S hθ m
  rw [h]
  have h1 : θ d = θ (positionEmbedding S (FreeGroup.of 0 ^ positionExponent S s i κ) a) :=
    e.trans ha.symm
  rw [hθ h1, phaseHom_positionEmbedding]

noncomputable def sequenceWeight : ℝ :=
  Real.log S.q * solutionDensity S 0 / (S.q : ℝ) ^ 2

theorem sequenceWeight_pos : 0 < sequenceWeight S := by
  refine div_pos (mul_pos (log_q_pos S) ?_) (q_sq_pos S)
  exact lt_of_lt_of_le (div_pos one_pos (index_K_pos S 0)) (inv_index_le_solutionDensity S 0)

open Classical in
include hθ in
theorem tendsto_sequence_limits (T : ℕ → Set ℕ) (n b : ℕ) {c : ℕ → Subgroup Γ}
    [∀ j, (c j).Normal]
    (hcomap : ∀ j, (c j).comap (θ.comp (positionEmbedding S (FreeGroup.of 0 ^ S.p ^ n))) =
      S.N (j + 2) ⊓ S.K (chainDepth (freeChain S) (sequenceDepth S.p T) j
        (FreeGroup.of 0 ^ S.p ^ n * FreeGroup.of 1 ^ S.p ^ b))) :
    Tendsto (fun j => Real.log (Nat.card (lowerApproximant
      (β := fun j => chainDepth (freeChain S) (sequenceDepth S.p T) j
        (FreeGroup.of 0 ^ S.p ^ n * FreeGroup.of 1 ^ S.p ^ b))
      (comp_positionEmbedding_injective S hθ (S.p ^ n)) (fieldCoordinates S) 0 j)) /
        ((c j).subgroupOf (positionSubgroup S θ (S.p ^ n))).index) atTop
      (𝓝 (if n ∈ T b then sequenceWeight S else 0)) ∧
    Tendsto (fun j => Real.log (Nat.card (periodicPoints (positionSubgroup S θ (S.p ^ n)) (c j)
      (finiteTypeSubshift (positionSubgroup S θ (S.p ^ n))
        (transportWindow S (MonoidHom.ofInjective (comp_positionEmbedding_injective S hθ _)))
        (transportPattern S (MonoidHom.ofInjective (comp_positionEmbedding_injective S hθ _))
          (fieldCoordinates S))))) /
        ((c j).subgroupOf (positionSubgroup S θ (S.p ^ n))).index) atTop
      (𝓝 (if n ∈ T b then sequenceWeight S else 0)) := by
  have hp : 2 ≤ S.p := S.prime.out.two_le
  have hθk := comp_positionEmbedding_injective S hθ (S.p ^ n)
  by_cases hn : n ∈ T b
  · rw [ite_eq_left hn]
    have hβ : ∀ᶠ j in atTop, chainDepth (freeChain S) (sequenceDepth S.p T) j
        (FreeGroup.of 0 ^ S.p ^ n * FreeGroup.of 1 ^ S.p ^ b) = 0 := by
      refine Eventually.of_forall fun j => ?_
      have h := chainDepth_le (freeChain S) (sequenceDepth S.p T) j
        (FreeGroup.of 0 ^ S.p ^ n * FreeGroup.of 1 ^ S.p ^ b)
      rw [sequenceDepth_of_mem hp hn, nonpos_iff_eq_zero, Nat.cast_eq_zero] at h
      exact h
    exact ⟨tendsto_lower_of_eventually_eq hθk (fieldCoordinates S) hcomap hβ
      (tendsto_solutionDensity S 0),
      tendsto_upper_of_eventually_eq hθk (fieldCoordinates S) hcomap hβ
        (tendsto_solutionDensity S 0)⟩
  · rw [ite_eq_right hn]
    have hβ := tendsto_chainDepth (freeChain S) (sequenceDepth S.p T) (freeChain_antitone S)
      (isDepthFunction_sequenceDepth S T) (sequenceDepth_of_notMem hp hn)
    exact ⟨tendsto_lower_of_tendsto_atTop hθk (fieldCoordinates S) hcomap 0 hβ,
      tendsto_upper_of_tendsto_atTop hθk (fieldCoordinates S) hcomap hβ⟩

include hθ in
theorem finite_lowerApproximant_zero (n : ℕ) (β : ℕ → ℕ) (j : ℕ) :
    Finite (lowerApproximant (β := β) (comp_positionEmbedding_injective S hθ n)
      (fieldCoordinates S) 0 j) := by
  refine Nat.finite_of_card_ne_zero ?_
  unfold lowerApproximant
  rw [ite_eq_left (Nat.zero_le _), natCard_transport]
  exact (natCard_fixedGridPolynomials_pos (S.N (j + 2) ⊓ S.K 0)).ne'

def digitSet (s : ℕ) (x : ℕ → Fin s → ℝ) (b : ℕ) : Set ℕ :=
  {n | ∃ i κ, n = positionNumber S s (i, κ) ∧
    (κ : ℕ × ℕ).2 ≤ digit (S.p ^ 2) (x b i) (κ : ℕ × ℕ).1}

theorem positionNumber_mem_digitSet_iff (s : ℕ) (x : ℕ → Fin s → ℝ) (b : ℕ) (i : Fin s)
    (κ : MarkerClass S.p) :
    positionNumber S s (i, κ) ∈ digitSet S s x b ↔
      (κ : ℕ × ℕ).2 ≤ digit (S.p ^ 2) (x b i) (κ : ℕ × ℕ).1 := by
  constructor
  · rintro ⟨i', κ', e, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (positionNumber_injective S s e)
    exact h
  · intro h
    exact ⟨i, κ, rfl, h⟩

end Sequence

end B0175
