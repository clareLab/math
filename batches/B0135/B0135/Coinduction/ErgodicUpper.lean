module

public import B0135.Coinduction.ConvexAverages
public import B0135.Coinduction.MeasureProduct
public import B0135.Coinduction.SubgroupChain
public import B0135.Entropy.Comparison
public import B0135.Entropy.CylinderFunctions
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

namespace B0135

open MulAction Filter MeasureTheory Finset

theorem sum_orbitEquiv {G : Type*} [Group G] (H : Subgroup G) (N : Subgroup G) [N.Normal]
    [Fintype (G ⧸ N)] [Fintype (orbitRel.Quotient H (G ⧸ N))]
    [Fintype (H ⧸ N.subgroupOf H)] {A : Type*} (ψ : G ⧸ N → A) (F : (H → A) → ℝ) :
    ∑ v, F (nameOn (Γ := H) ψ v) =
      ∑ O, ∑ x, F (nameOn (orbitCurry H N ψ O) x) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (orbitEquiv H N) _ _ fun p => by
    rw [nameOn_orbitEquiv]).symm

variable {G : Type*} [Group G] {H : Subgroup G} {A : Type*} [MeasurableSpace A]

open Classical in
theorem card_bad_orbits_mul_sq_le [Fintype A] [Nonempty A] [MeasurableSingletonClass A]
    (N : Subgroup G) [N.Normal] [N.FiniteIndex] [Fintype (G ⧸ N)]
    [Fintype (orbitRel.Quotient H (G ⧸ N))] [Fintype (H ⧸ N.subgroupOf H)]
    (μ : Measure (H → A)) [IsProbabilityMeasure μ] (W W'' : Finset H) {ε ε'' δ₀ : ℝ}
    (hε : 0 < ε) (g : (W → A) → (H → A) → ℝ)
    (hgdep : ∀ a x y, (∀ w ∈ W'', x w = y w) → g a x = g a y)
    (hgbd : ∀ a x, |g a x - (μ (cylinder W a)).toReal| ≤ 1)
    (hgavg : ∀ a (φ : H ⧸ N.subgroupOf H → A),
      ∑ x, g a (nameOn φ x) = ∑ x, cylinderIndicator W a (nameOn φ x))
    (hgint : ∀ a, ∫ x, (g a x - (μ (cylinder W a)).toReal) ^ 2 ∂μ ≤ δ₀)
    {ψ : G ⧸ N → A} (hψ : ψ ∈ measureMicrostatesOn (Γ := H) (G ⧸ N) μ W'' ε'') :
    ((univ.filter fun O => orbitCurry H N ψ O ∉
        measureMicrostatesOn (H ⧸ N.subgroupOf H) μ W ε).card : ℝ) * ε ^ 2 ≤
      Fintype.card (W → A) * Fintype.card (orbitRel.Quotient H (G ⧸ N)) *
        (δ₀ + Fintype.card (W'' → A) * ε'') := by
  classical
  set o : ℝ := (((Fintype.card (orbitRel.Quotient H (G ⧸ N)) : ℕ)) : ℝ) with ho_def
  set n : ℝ := (((Fintype.card (H ⧸ N.subgroupOf H) : ℕ)) : ℝ) with hn_def
  have hn : 0 < n := by
    have : Nonempty (H ⧸ N.subgroupOf H) := ⟨(1 : H)⟩
    exact Nat.cast_pos.2 (Fintype.card_pos (α := H ⧸ N.subgroupOf H))
  have ho : 0 < o := by
    have : Nonempty (orbitRel.Quotient H (G ⧸ N)) := ⟨Quotient.mk _ ((1 : G) : G ⧸ N)⟩
    exact Nat.cast_pos.2 (Fintype.card_pos (α := orbitRel.Quotient H (G ⧸ N)))
  have hV : (Fintype.card (G ⧸ N) : ℝ) = o * n := by
    have := card_quotient_eq_mul H N
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at this
    rw [ho_def, hn_def]
    exact_mod_cast this
  have hVne : Nonempty (G ⧸ N) := ⟨((1 : G) : G ⧸ N)⟩
  set y : (W → A) → orbitRel.Quotient H (G ⧸ N) → ℝ := fun a O =>
    frequencyOn (orbitCurry H N ψ O) W a - (μ (cylinder W a)).toReal with hy_def
  have hsumsq : ∀ a, ∑ O, y a O ^ 2 ≤ o * (δ₀ + Fintype.card (W'' → A) * ε'') := by
    intro a
    set m := (μ (cylinder W a)).toReal
    set Gf : (H → A) → ℝ := fun x => (g a x - m) ^ 2 with hGf
    have hyO : ∀ O, y a O = (∑ x, (g a (nameOn (orbitCurry H N ψ O) x) - m)) / n := by
      intro O
      have hf := frequencyOn_eq_sum_div (orbitCurry H N ψ O) W a
      rw [← hgavg a] at hf
      simp only [hy_def, hf, Finset.sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
      rw [← hn_def, sub_div, mul_div_cancel_left₀ _ hn.ne']
    have hcs : ∀ O, y a O ^ 2 ≤ (∑ x, Gf (nameOn (orbitCurry H N ψ O) x)) / n := by
      intro O
      rw [hyO, div_pow, div_le_div_iff₀ (by positivity) hn]
      have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (H ⧸ N.subgroupOf H)))
        (f := fun x => g a (nameOn (orbitCurry H N ψ O) x) - m)
      rw [card_univ, ← hn_def] at h
      calc (∑ x, (g a (nameOn (orbitCurry H N ψ O) x) - m)) ^ 2 * n
          ≤ (n * ∑ x, (g a (nameOn (orbitCurry H N ψ O) x) - m) ^ 2) * n :=
            mul_le_mul_of_nonneg_right h hn.le
        _ = (∑ x, Gf (nameOn (orbitCurry H N ψ O) x)) * n ^ 2 := by
            simp only [hGf]
            ring
    have hGdep : ∀ x z, (∀ w ∈ W'', x w = z w) → Gf x = Gf z := fun x z h => by
      simp only [hGf, hgdep a x z h]
    have hGbd : ∀ x, |Gf x| ≤ 1 := fun x => by
      simp only [hGf]
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (hgbd a x)
    have hav := abs_average_sub_integral_le μ W'' hψ hGdep hGbd
    have hint : ∫ x, Gf x ∂μ ≤ δ₀ := hgint a
    have hsplit := sum_orbitEquiv H N ψ Gf
    calc ∑ O, y a O ^ 2 ≤ ∑ O, (∑ x, Gf (nameOn (orbitCurry H N ψ O) x)) / n :=
          sum_le_sum fun O _ => hcs O
      _ = (∑ v, Gf (nameOn (Γ := H) ψ v)) / Fintype.card (G ⧸ N) * o := by
          rw [← sum_div, ← hsplit, hV, mul_comm o n, ← div_div, div_mul_cancel₀ _ ho.ne']
      _ ≤ (δ₀ + Fintype.card (W'' → A) * ε'') * o := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have := (abs_le.1 hav).2
          linarith
      _ = o * (δ₀ + Fintype.card (W'' → A) * ε'') := mul_comm _ _
  have hcheb : ∀ a, ((univ.filter fun O => ε ≤ |y a O|).card : ℝ) * ε ^ 2 ≤
      o * (δ₀ + Fintype.card (W'' → A) * ε'') := by
    intro a
    refine le_trans ?_ (hsumsq a)
    calc ((univ.filter fun O => ε ≤ |y a O|).card : ℝ) * ε ^ 2
        = ∑ O ∈ univ.filter (fun O => ε ≤ |y a O|), ε ^ 2 := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ O ∈ univ.filter (fun O => ε ≤ |y a O|), y a O ^ 2 := by
          refine sum_le_sum fun O hO => ?_
          have h := (mem_filter.1 hO).2
          rw [← sq_abs (y a O)]
          exact pow_le_pow_left₀ hε.le h 2
      _ ≤ ∑ O, y a O ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
  have hsub : univ.filter (fun O => orbitCurry H N ψ O ∉
      measureMicrostatesOn (H ⧸ N.subgroupOf H) μ W ε) ⊆
      univ.biUnion fun a => univ.filter fun O => ε ≤ |y a O| := by
    intro O hO
    simp only [mem_filter, mem_univ, true_and, measureMicrostatesOn, Set.mem_ofPred_eq,
      not_forall, not_lt] at hO
    obtain ⟨a, ha⟩ := hO
    exact mem_biUnion.2 ⟨a, mem_univ _, mem_filter.2 ⟨mem_univ _, ha⟩⟩
  calc ((univ.filter fun O => orbitCurry H N ψ O ∉
        measureMicrostatesOn (H ⧸ N.subgroupOf H) μ W ε).card : ℝ) * ε ^ 2
      ≤ ((univ.biUnion fun a => univ.filter fun O => ε ≤ |y a O|).card : ℝ) * ε ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact_mod_cast card_le_card hsub
    _ ≤ (∑ a : W → A, ((univ.filter fun O => ε ≤ |y a O|).card : ℝ)) * ε ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact_mod_cast card_biUnion_le
    _ = ∑ a : W → A, ((univ.filter fun O => ε ≤ |y a O|).card : ℝ) * ε ^ 2 := by
        rw [sum_mul]
    _ ≤ ∑ _a : W → A, o * (δ₀ + Fintype.card (W'' → A) * ε'') := sum_le_sum fun a _ => hcheb a
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

theorem measurable_cylinderIndicator [MeasurableSingletonClass A] (W : Finset H) (a : W → A) :
    Measurable (cylinderIndicator W a) :=
  measurable_const.indicator (measurableSet_cylinder W a)

omit [MeasurableSpace A] in
theorem abs_cylinderIndicator_le (W : Finset H) (a : W → A) (x : H → A) :
    |cylinderIndicator W a x| ≤ 1 := by
  rw [cylinderIndicator_apply]
  split_ifs <;> norm_num

theorem integral_cylinderIndicator [MeasurableSingletonClass A] (μ : Measure (H → A))
    [IsProbabilityMeasure μ] (W : Finset H) (a : W → A) :
    ∫ x, cylinderIndicator W a x ∂μ = (μ (cylinder W a)).toReal := by
  unfold cylinderIndicator
  rw [integral_indicator_const _ (measurableSet_cylinder W a), smul_eq_mul, mul_one]
  rfl

theorem relMeasureEntropyOn_le_subgroupOf_of_ergodic [Countable G] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] {c : ℕ → Subgroup G} (hc : IsResidualChain c)
    (μ : Measure (H → A)) [IsProbabilityMeasure μ] (hμ : IsShiftInvariant μ)
    (herg : IsShiftErgodic μ) {A' : Type*} (q : A → A') :
    relMeasureEntropyOn (Γ := H) (fun j => G ⧸ c j) μ q ≤
      relMeasureEntropyOn (fun j => H ⧸ (c j).subgroupOf H) μ q := by
  classical
  apply relMeasureEntropyOn_le_relMeasureEntropyOn_of_add
  intro W ε hε η hη
  obtain ⟨κ, hκ0, -, hκ2, hκη⟩ :=
    exists_small_parameter (Real.log (Fintype.card A)) 1 η one_pos hη
  set K : ℝ := (((Fintype.card (W → A) : ℕ)) : ℝ) with hK
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  set δ₀ : ℝ := κ * ε ^ 2 / (2 * (K + 1)) with hδ₀_def
  have hδ₀ : 0 < δ₀ := by positivity
  have hdata : ∀ a : W → A, ∃ (ι : Type) (s : Finset ι) (t : ι → ℝ) (k : ι → H),
      (∀ i ∈ s, 0 ≤ t i) ∧ ∑ i ∈ s, t i = 1 ∧
      ∫ x, (∑ i ∈ s, t i * cylinderIndicator W a (shift (k i) x) -
        ∫ y, cylinderIndicator W a y ∂μ) ^ 2 ∂μ < δ₀ := fun a =>
    exists_convex_average_close μ hμ herg (measurable_cylinderIndicator W a)
      (abs_cylinderIndicator_le W a) hδ₀
  choose ι s t k ht0 ht1 hint using hdata
  set W'' : Finset H := W ∪ univ.biUnion fun a : W → A =>
    (s a).biUnion fun i => W.image fun w => (k a i)⁻¹ * w with hW''
  have hmemW : ∀ (a : W → A), ∀ i ∈ s a, ∀ w : W, (k a i)⁻¹ * (w : H) ∈ W'' := by
    intro a i hi w
    exact mem_union_right _ (mem_biUnion.2 ⟨a, mem_univ _, mem_biUnion.2 ⟨i, hi,
      mem_image_of_mem _ w.2⟩⟩)
  set M : ℝ := (((Fintype.card (W'' → A) : ℕ)) : ℝ) with hM
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  set ε'' : ℝ := κ * ε ^ 2 / (2 * (K + 1) * (M + 1)) with hε''_def
  have hε'' : 0 < ε'' := by positivity
  refine ⟨W'', ε'', hε'', Eventually.of_forall fun j => ?_⟩
  have := hc.1 j
  have := hc.2.1 j
  have := finite_orbits H (c j)
  have := finite_quotient_subgroupOf H (c j)
  let : Fintype (G ⧸ c j) := Fintype.ofFinite _
  let : Fintype (orbitRel.Quotient H (G ⧸ c j)) := Fintype.ofFinite _
  let : Fintype (H ⧸ (c j).subgroupOf H) := Fintype.ofFinite _
  set g : (W → A) → (H → A) → ℝ := fun a x =>
    ∑ i ∈ s a, t a i * cylinderIndicator W a (shift (k a i) x) with hg
  have hgdep : ∀ a x y, (∀ w ∈ W'', x w = y w) → g a x = g a y := by
    intro a x y hxy
    simp only [hg]
    refine sum_congr rfl fun i hi => ?_
    congr 1
    rw [cylinderIndicator_apply, cylinderIndicator_apply]
    have hiff : shift (k a i) x ∈ cylinder W a ↔ shift (k a i) y ∈ cylinder W a := by
      simp only [cylinder, Set.mem_ofPred_eq, shift]
      constructor
      · intro h w
        rw [← hxy _ (hmemW a i hi w)]
        exact h w
      · intro h w
        rw [hxy _ (hmemW a i hi w)]
        exact h w
    by_cases hx : shift (k a i) x ∈ cylinder W a
    · rw [ite_eq_left hx, ite_eq_left (hiff.1 hx)]
    · rw [ite_eq_right hx, ite_eq_right (fun h => hx (hiff.2 h))]
  have hg01 : ∀ a x, 0 ≤ g a x ∧ g a x ≤ 1 := by
    intro a x
    have hind : ∀ y, 0 ≤ cylinderIndicator W a y ∧ cylinderIndicator W a y ≤ 1 := fun y => by
      rw [cylinderIndicator_apply]
      split_ifs <;> norm_num
    constructor
    · exact sum_nonneg fun i hi => mul_nonneg (ht0 a i hi) (hind _).1
    · calc g a x ≤ ∑ i ∈ s a, t a i * 1 :=
            sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hind _).2 (ht0 a i hi)
        _ = 1 := by simp [ht1 a]
  have hgbd : ∀ a x, |g a x - (μ (cylinder W a)).toReal| ≤ 1 := by
    intro a x
    have h1 := hg01 a x
    have h2 : 0 ≤ (μ (cylinder W a)).toReal := ENNReal.toReal_nonneg
    have h3 : (μ (cylinder W a)).toReal ≤ 1 := by
      have := ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := μ) (s := cylinder W a))
      rwa [ENNReal.toReal_one] at this
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2]
  have hgavg : ∀ a (φ : H ⧸ (c j).subgroupOf H → A),
      ∑ x, g a (nameOn φ x) = ∑ x, cylinderIndicator W a (nameOn φ x) := by
    intro a φ
    simp only [hg]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, sum_shift_nameOn]
    rw [← Finset.sum_mul, ht1 a, one_mul]
  have hgint : ∀ a, ∫ x, (g a x - (μ (cylinder W a)).toReal) ^ 2 ∂μ ≤ δ₀ := by
    intro a
    have := (hint a).le
    rwa [integral_cylinderIndicator] at this
  show logCard ((fun φ : G ⧸ c j → A => q ∘ φ) ''
      measureMicrostatesOn (Γ := H) (G ⧸ c j) μ W'' ε'').ncard /
      (Nat.card (G ⧸ c j) : EReal) ≤ (η : EReal) +
    logCard ((fun φ : H ⧸ (c j).subgroupOf H → A => q ∘ φ) ''
      measureMicrostatesOn (H ⧸ (c j).subgroupOf H) μ W ε).ncard /
      (Nat.card (H ⧸ (c j).subgroupOf H) : EReal)
  set good := measureMicrostatesOn (H ⧸ (c j).subgroupOf H) μ W ε with hgood
  set T := orbitCurry H (c j) '' measureMicrostatesOn (Γ := H) (G ⧸ c j) μ W'' ε'' with hT_def
  have hm : 0 < Fintype.card (orbitRel.Quotient H (G ⧸ c j)) :=
    Fintype.card_pos_iff.2 ⟨Quotient.mk _ ((1 : G) : G ⧸ c j)⟩
  have hT : ∀ Ψ ∈ T, ((univ.filter fun o => Ψ o ∉ good).card : ℝ) ≤
      κ * Fintype.card (orbitRel.Quotient H (G ⧸ c j)) := by
    rintro _ ⟨ψ, hψ, rfl⟩
    have hb := card_bad_orbits_mul_sq_le (c j) μ W W'' hε g hgdep hgbd hgavg hgint hψ
    rw [← hK, ← hM] at hb
    have hε2 : 0 < ε ^ 2 := by positivity
    have ho0 : (0 : ℝ) ≤ Fintype.card (orbitRel.Quotient H (G ⧸ c j)) := Nat.cast_nonneg _
    have hsum : δ₀ + M * ε'' ≤ κ * ε ^ 2 / (K + 1) := by
      have h1 : M * ε'' ≤ κ * ε ^ 2 / (2 * (K + 1)) := by
        rw [hε''_def, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_pos hκ0 hε2]
      rw [hδ₀_def]
      have : κ * ε ^ 2 / (2 * (K + 1)) + κ * ε ^ 2 / (2 * (K + 1)) = κ * ε ^ 2 / (K + 1) := by
        field_simp
        ring
      linarith
    have hKfrac : K * (κ * ε ^ 2 / (K + 1)) ≤ κ * ε ^ 2 := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [mul_pos hκ0 hε2]
    have hfinal : ((univ.filter fun o => orbitCurry H (c j) ψ o ∉ good).card : ℝ) * ε ^ 2 ≤
        κ * Fintype.card (orbitRel.Quotient H (G ⧸ c j)) * ε ^ 2 := by
      calc _ ≤ K * Fintype.card (orbitRel.Quotient H (G ⧸ c j)) * (δ₀ + M * ε'') := hb
        _ ≤ K * Fintype.card (orbitRel.Quotient H (G ⧸ c j)) * (κ * ε ^ 2 / (K + 1)) :=
            mul_le_mul_of_nonneg_left hsum (mul_nonneg hK0 ho0)
        _ = Fintype.card (orbitRel.Quotient H (G ⧸ c j)) * (K * (κ * ε ^ 2 / (K + 1))) := by
            ring
        _ ≤ Fintype.card (orbitRel.Quotient H (G ⧸ c j)) * (κ * ε ^ 2) :=
            mul_le_mul_of_nonneg_left hKfrac ho0
        _ = κ * Fintype.card (orbitRel.Quotient H (G ⧸ c j)) * ε ^ 2 := by ring
    exact le_of_mul_le_mul_right hfinal hε2
  have hbound := ncard_image_le_of_few_bad (fun f : H ⧸ (c j).subgroupOf H → A => q ∘ f)
    good hκ0 hκ2 T hT
  have himg : (fun Ψ => (fun f : H ⧸ (c j).subgroupOf H → A => q ∘ f) ∘ Ψ) '' T =
      orbitCurry H (c j) '' ((fun φ : G ⧸ c j → A => q ∘ φ) ''
        measureMicrostatesOn (Γ := H) (G ⧸ c j) μ W'' ε'') := by
    rw [hT_def, Set.image_image, Set.image_image]
    rfl
  rw [himg, Set.ncard_image_of_injective _ (orbitCurry_injective H (c j)), Nat.card_fun,
    Nat.card_eq_fintype_card (α := A)] at hbound
  have hV : Nat.card (G ⧸ c j) = Fintype.card (orbitRel.Quotient H (G ⧸ c j)) *
      Nat.card (H ⧸ (c j).subgroupOf H) := by
    rw [card_quotient_eq_mul H (c j), Nat.card_eq_fintype_card (α := orbitRel.Quotient H _)]
  have hn : 0 < Nat.card (H ⧸ (c j).subgroupOf H) := Nat.card_pos
  have hA : 0 < Fintype.card A := Fintype.card_pos
  rw [hV]
  generalize ((fun φ : G ⧸ c j → A => q ∘ φ) ''
    measureMicrostatesOn (Γ := H) (G ⧸ c j) μ W'' ε'').ncard = NV at hbound ⊢
  generalize ((fun f : H ⧸ (c j).subgroupOf H → A => q ∘ f) '' good).ncard = N0 at hbound ⊢
  generalize Fintype.card (orbitRel.Quotient H (G ⧸ c j)) = m at hm hbound ⊢
  generalize Nat.card (H ⧸ (c j).subgroupOf H) = n at hn hbound ⊢
  rcases Nat.eq_zero_or_pos NV with h0 | h0
  · rw [h0, logCard_zero_div _ (Nat.mul_pos hm hn).ne']
    exact bot_le
  have hN0 : 0 < N0 := by
    rcases Nat.eq_zero_or_pos N0 with hg | hg
    · rw [hg, Nat.cast_zero, zero_pow hm.ne', mul_zero, zero_mul] at hbound
      exact absurd hbound (not_le.2 (by exact_mod_cast h0))
    · exact hg
  rw [logCard_div_eq h0.ne', logCard_div_eq hN0.ne', ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hH : 0 ≤ Real.binEntropy κ := Real.binEntropy_nonneg hκ0.le (by linarith)
  have hpos1 : 0 < Real.exp (m * Real.binEntropy κ) := Real.exp_pos _
  have hpos2 : (0 : ℝ) < (N0 : ℝ) ^ m := by
    have : (0 : ℝ) < N0 := by exact_mod_cast hN0
    positivity
  have hCpos : (0 : ℝ) < ((Fintype.card A ^ n : ℕ) : ℝ) := by
    have : 0 < Fintype.card A ^ n := pow_pos hA n
    exact_mod_cast this
  have hpos3 : (0 : ℝ) < ((Fintype.card A ^ n : ℕ) : ℝ) ^ (κ * m) :=
    Real.rpow_pos_of_pos hCpos _
  have hlog : Real.log NV ≤ m * Real.binEntropy κ + m * Real.log N0 +
      κ * m * (n * Real.log (Fintype.card A)) := by
    calc Real.log NV
        ≤ Real.log (Real.exp (m * Real.binEntropy κ) * (N0 : ℝ) ^ m *
            ((Fintype.card A ^ n : ℕ) : ℝ) ^ (κ * m)) :=
          Real.log_le_log (by exact_mod_cast h0) hbound
      _ = m * Real.binEntropy κ + m * Real.log N0 +
            κ * m * (n * Real.log (Fintype.card A)) := by
          rw [Real.log_mul (mul_pos hpos1 hpos2).ne' hpos3.ne', Real.log_mul hpos1.ne' hpos2.ne',
            Real.log_exp, Real.log_pow, Real.log_rpow hCpos, Nat.cast_pow, Real.log_pow]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hm1 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [div_le_iff₀ (by exact_mod_cast Nat.mul_pos hm hn)]
  have key0 := mul_le_mul_of_nonneg_left hn1 (mul_nonneg hm1.le hH)
  have key2 : (m : ℝ) * n * (Real.binEntropy κ + κ * Real.log (Fintype.card A)) ≤
      m * n * η := mul_le_mul_of_nonneg_left hκη (by positivity)
  have hdiv : Real.log N0 / n * (m * n) = m * Real.log N0 := by
    field_simp
  push_cast
  rw [add_mul, hdiv]
  nlinarith

end B0135
