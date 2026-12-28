module

public import B0175.Entropy.MeasureLowerBound

@[expose] public section

namespace B0175

open MeasureTheory

section Counting

variable {E Q : Type*} [AddCommGroup E] [Fintype E] [DecidableEq E] [AddCommGroup Q]
  [DecidableEq Q]

theorem card_filter_add_mem_mul_card_image (ρ : E →+ Q) {b : Q}
    (hb : b ∈ Finset.univ.image ρ) (S : Finset Q) :
    ((Finset.univ.filter fun e => ρ e + b ∈ S).card : ℝ) * (Finset.univ.image ρ).card =
      Fintype.card E * (S ∩ Finset.univ.image ρ).card := by
  obtain ⟨e₀, -, he₀⟩ := Finset.mem_image.mp hb
  have h1 : (Finset.univ.filter fun e => ρ e + b ∈ S) =
      (Finset.univ.filter fun e => ρ e ∈ S).image fun e => e - e₀ := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      exact ⟨e + e₀, by rwa [map_add, he₀], add_sub_cancel_right e e₀⟩
    · rintro ⟨e', he', rfl⟩
      rwa [map_sub, he₀, sub_add_cancel]
  rw [h1, Finset.card_image_of_injective _ (sub_left_injective)]
  rw [Finset.card_eq_sum_card_fiberwise (f := ρ) (t := S ∩ Finset.univ.image ρ)
    fun e he => Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp he).2,
      Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩]
  push_cast
  rw [Finset.sum_mul]
  calc ∑ q ∈ S ∩ Finset.univ.image ρ, (((Finset.univ.filter fun e => ρ e ∈ S).filter
        fun e => ρ e = q).card : ℝ) * (Finset.univ.image ρ).card
      = ∑ _q ∈ S ∩ Finset.univ.image ρ, (Fintype.card E : ℝ) := by
        refine Finset.sum_congr rfl fun q hq => ?_
        have hq' := Finset.mem_inter.mp hq
        have e : ((Finset.univ.filter fun e => ρ e ∈ S).filter fun e => ρ e = q) =
            Finset.univ.filter fun e => ρ e = q := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · exact fun h => h.2
          · intro h
            exact ⟨h ▸ hq'.1, h⟩
        rw [e]
        exact card_fibre_mul_card_range ρ hq'.2
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]


theorem card_filter_pair_mul_card (ρ₁ : E →+ Q) (ρ₂ : E →+ Q) {b₁ b₂ : Q}
    (hb₁ : b₁ ∈ Finset.univ.image ρ₁) (hb₂ : b₂ ∈ Finset.univ.image ρ₂)
    (himage : Finset.univ.image (ρ₁.prod ρ₂) =
      Finset.univ.image ρ₁ ×ˢ Finset.univ.image ρ₂) (S₁ S₂ : Finset Q) :
    ((Finset.univ.filter fun e => ρ₁ e + b₁ ∈ S₁ ∧ ρ₂ e + b₂ ∈ S₂).card : ℝ) *
        Fintype.card E =
      (Finset.univ.filter fun e => ρ₁ e + b₁ ∈ S₁).card *
        (Finset.univ.filter fun e => ρ₂ e + b₂ ∈ S₂).card := by
  have hb : (b₁, b₂) ∈ Finset.univ.image (ρ₁.prod ρ₂) := by
    rw [himage]
    exact Finset.mem_product.mpr ⟨hb₁, hb₂⟩
  have h := card_filter_add_mem_mul_card_image (ρ₁.prod ρ₂) hb (S₁ ×ˢ S₂)
  have h1 := card_filter_add_mem_mul_card_image ρ₁ hb₁ S₁
  have h2 := card_filter_add_mem_mul_card_image ρ₂ hb₂ S₂
  have e : (Finset.univ.filter fun e => (ρ₁.prod ρ₂) e + (b₁, b₂) ∈ S₁ ×ˢ S₂) =
      Finset.univ.filter fun e => ρ₁ e + b₁ ∈ S₁ ∧ ρ₂ e + b₂ ∈ S₂ := by
    ext e
    simp [Finset.mem_product]
  rw [e, himage] at h
  have e2 : (S₁ ×ˢ S₂) ∩ (Finset.univ.image ρ₁ ×ˢ Finset.univ.image ρ₂) =
      (S₁ ∩ Finset.univ.image ρ₁) ×ˢ (S₂ ∩ Finset.univ.image ρ₂) := Finset.product_inter_product
  rw [e2, Finset.card_product, Finset.card_product] at h
  have hR₁ : (0 : ℝ) < (Finset.univ.image ρ₁).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_, hb₁⟩)
  have hR₂ : (0 : ℝ) < (Finset.univ.image ρ₂).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_, hb₂⟩)
  push_cast at h
  have key : ((Finset.univ.filter fun e => ρ₁ e + b₁ ∈ S₁ ∧ ρ₂ e + b₂ ∈ S₂).card : ℝ) *
      Fintype.card E * ((Finset.univ.image ρ₁).card * (Finset.univ.image ρ₂).card) =
      (Finset.univ.filter fun e => ρ₁ e + b₁ ∈ S₁).card *
        (Finset.univ.filter fun e => ρ₂ e + b₂ ∈ S₂).card *
          ((Finset.univ.image ρ₁).card * (Finset.univ.image ρ₂).card) := by
    calc _ = (((Finset.univ.filter fun e => ρ₁ e + b₁ ∈ S₁ ∧ ρ₂ e + b₂ ∈ S₂).card : ℝ) *
          ((Finset.univ.image ρ₁).card * (Finset.univ.image ρ₂).card)) * Fintype.card E := by ring
      _ = (Fintype.card E * ((S₁ ∩ Finset.univ.image ρ₁).card *
            (S₂ ∩ Finset.univ.image ρ₂).card)) * Fintype.card E := by rw [h]
      _ = (((Finset.univ.filter fun e => ρ₁ e + b₁ ∈ S₁).card : ℝ) *
            (Finset.univ.image ρ₁).card) *
          (((Finset.univ.filter fun e => ρ₂ e + b₂ ∈ S₂).card : ℝ) *
            (Finset.univ.image ρ₂).card) := by rw [h1, h2]; ring
      _ = _ := by ring
  exact mul_right_cancel₀ (mul_pos hR₁ hR₂).ne' key

end Counting

section Moments

variable {V E P : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq P]

theorem sum_sq_count_sub_le_of_indep (pat : V → E → P) (π : P) (D : Finset (V × V))
    (hind : ∀ v v', (v, v') ∉ D →
      ((Finset.univ.filter fun e => pat v e = π ∧ pat v' e = π).card : ℝ) * Fintype.card E =
        (Finset.univ.filter fun e => pat v e = π).card *
          (Finset.univ.filter fun e => pat v' e = π).card) :
    ∑ e : E, (((Finset.univ.filter fun v => pat v e = π).card : ℝ) -
        ∑ v, ((Finset.univ.filter fun e => pat v e = π).card : ℝ) / Fintype.card E) ^ 2 ≤
      Fintype.card E * D.card := by
  classical
  rcases isEmpty_or_nonempty E with hE | hE
  · simp
  have hN : (0 : ℝ) < Fintype.card E := Nat.cast_pos.mpr Fintype.card_pos
  set N : ℝ := (Fintype.card E : ℝ) with hN_def
  let a : V → ℝ := fun v => ((Finset.univ.filter fun e => pat v e = π).card : ℝ)
  let b : V × V → ℝ := fun q =>
    ((Finset.univ.filter fun e => pat q.1 e = π ∧ pat q.2 e = π).card : ℝ)
  let S : E → ℝ := fun e => ((Finset.univ.filter fun v => pat v e = π).card : ℝ)
  have ha : ∀ v, a v ≤ N := fun v => by
    show ((Finset.univ.filter fun e => pat v e = π).card : ℝ) ≤ (Fintype.card E : ℝ)
    exact_mod_cast Finset.card_le_univ _
  have hb : ∀ q, b q ≤ N := fun q => by
    show ((Finset.univ.filter fun e => pat q.1 e = π ∧ pat q.2 e = π).card : ℝ) ≤
      (Fintype.card E : ℝ)
    exact_mod_cast Finset.card_le_univ _
  have ha0 : ∀ v, 0 ≤ a v := fun v => Nat.cast_nonneg _
  have hS : ∀ e, S e = ∑ v : V, if pat v e = π then (1 : ℝ) else 0 := by
    intro e
    simp [S, Finset.sum_boole]
  have hsum1 : ∑ e : E, S e = ∑ v, a v := by
    simp_rw [hS]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_boole]
    rfl
  have hsum2 : ∑ e : E, S e ^ 2 = ∑ q : V × V, b q := by
    have h1 : ∀ e, S e ^ 2 = ∑ q : V × V,
        (if pat q.1 e = π ∧ pat q.2 e = π then (1 : ℝ) else 0) := by
      intro e
      rw [hS, sq, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases h1 : pat q.1 e = π <;> by_cases h2 : pat q.2 e = π <;> simp [h1, h2]
    rw [Finset.sum_congr rfl fun e _ => h1 e, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_boole]
  have hpairs : ∑ q : V × V, b q ≤ ∑ q : V × V, a q.1 * a q.2 / N + D.card * N := by
    rw [← Finset.sum_compl_add_sum D,
      ← Finset.sum_compl_add_sum D (f := fun q => a q.1 * a q.2 / N)]
    have h1 : ∑ q ∈ Dᶜ, b q = ∑ q ∈ Dᶜ, a q.1 * a q.2 / N := by
      refine Finset.sum_congr rfl fun q hq => ?_
      have := hind q.1 q.2 (Finset.mem_compl.mp hq)
      rw [eq_div_iff hN.ne']
      exact this
    have h2 : ∑ q ∈ D, b q ≤ D.card * N := by
      calc ∑ q ∈ D, b q ≤ ∑ _q ∈ D, N := Finset.sum_le_sum fun q _ => hb q
        _ = D.card * N := by rw [Finset.sum_const, nsmul_eq_mul]
    have h3 : 0 ≤ ∑ q ∈ D, a q.1 * a q.2 / N :=
      Finset.sum_nonneg fun q _ => div_nonneg (mul_nonneg (ha0 _) (ha0 _)) hN.le
    linarith
  have hsq : ∑ q : V × V, a q.1 * a q.2 / N = (∑ v, a v) ^ 2 / N := by
    rw [← Finset.sum_div, sq, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  have hexpand : ∑ e : E, (S e - (∑ v, a v) / N) ^ 2 =
      ∑ e : E, S e ^ 2 - 2 * ((∑ v, a v) / N) * ∑ e : E, S e +
        N * ((∑ v, a v) / N) ^ 2 := by
    rw [Finset.sum_congr rfl fun e _ => (by ring : (S e - (∑ v, a v) / N) ^ 2 =
      S e ^ 2 - 2 * ((∑ v, a v) / N) * S e + ((∑ v, a v) / N) ^ 2),
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  have hgoal : ∑ e : E, (S e - (∑ v, a v) / N) ^ 2 ≤ N * D.card := by
    rw [hexpand, hsum1, hsum2]
    have : N * ((∑ v, a v) / N) ^ 2 = (∑ v, a v) ^ 2 / N := by
      field_simp
    rw [this]
    have : 2 * ((∑ v, a v) / N) * ∑ v, a v = 2 * ((∑ v, a v) ^ 2 / N) := by ring
    rw [this]
    linarith
  have e : (∑ v, ((Finset.univ.filter fun e => pat v e = π).card : ℝ) / Fintype.card E) =
      (∑ v, a v) / N := by rw [Finset.sum_div]
  rw [e]
  exact hgoal

end Moments

section Haar

variable {Ω : Type*} [AddCommGroup Ω] [MeasurableSpace Ω] [MeasurableAdd Ω]
  {X : AddSubgroup Ω} {μ : Measure Ω}

omit [MeasurableAdd Ω] in
theorem measure_preimage_singleton_eq_zero [IsProbabilityMeasure μ] (hμX : μ X = 1)
    {Q : Type*} [AddCommGroup Q] (ρ : Ω →+ Q) (hρ : ∀ q, MeasurableSet (ρ ⁻¹' {q})) {q : Q}
    (hq : q ∉ ρ '' (X : Set Ω)) : μ (ρ ⁻¹' {q}) = 0 := by
  have hdisj : Disjoint (X : Set Ω) (ρ ⁻¹' {q}) :=
    Set.disjoint_left.mpr fun z hzX hz => hq ⟨z, hzX, hz⟩
  have hle : μ ((X : Set Ω) ∪ ρ ⁻¹' {q}) ≤ 1 := prob_le_one
  rw [measure_union hdisj (hρ q), hμX] at hle
  have h2 : 1 + μ (ρ ⁻¹' {q}) ≤ 1 + 0 := by
    rw [add_zero]
    exact hle
  exact nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp h2)

open Classical in
theorem measure_preimage_add_mem [IsProbabilityMeasure μ] (hμX : μ X = 1)
    (hinv : ∀ y ∈ X, μ.map (· + y) = μ) {Q : Type*} [AddCommGroup Q] [Finite Q]
    [DecidableEq Q] (ρ : Ω →+ Q) (hρ : ∀ q, MeasurableSet (ρ ⁻¹' {q})) {b : Q}
    (hb : b ∈ ρ '' (X : Set Ω)) (S : Finset Q) :
    μ {q | ρ q + b ∈ S} = ((S.filter fun s => s ∈ ρ '' (X : Set Ω)).card : ENNReal) *
      (Nat.card (ρ '' (X : Set Ω)) : ENNReal)⁻¹ := by
  classical
  obtain ⟨x₀, hx₀, rfl⟩ := hb
  have e2 : ρ ⁻¹' (S : Set Q) = ⋃ s ∈ S, ρ ⁻¹' {s} := by
    ext z
    simp
  have hS : MeasurableSet (ρ ⁻¹' (S : Set Q)) := by
    rw [e2]
    exact Finset.measurableSet_biUnion _ fun s _ => hρ s
  have e1 : {q | ρ q + ρ x₀ ∈ S} = (· + x₀) ⁻¹' (ρ ⁻¹' (S : Set Q)) := by
    ext q
    simp [map_add]
  rw [e1, measure_preimage_add_eq hinv hx₀ hS, e2, measure_biUnion_finset (f := fun s => ρ ⁻¹' {s})
    (fun a _ b _ hab => Set.disjoint_left.mpr fun z ha hb => hab
      ((Set.mem_singleton_iff.mp ha).symm.trans (Set.mem_singleton_iff.mp hb))) fun s _ => hρ s,
    ← Finset.sum_filter_add_sum_filter_not S (fun s => s ∈ ρ '' (X : Set Ω))]
  have h0 : ∑ s ∈ S.filter (fun s => s ∉ ρ '' (X : Set Ω)), μ (ρ ⁻¹' {s}) = 0 :=
    Finset.sum_eq_zero fun s hs =>
      measure_preimage_singleton_eq_zero hμX ρ hρ (Finset.mem_filter.mp hs).2
  rw [h0, add_zero, Finset.sum_congr rfl fun s hs =>
    measure_fibre_eq_inv_card hμX hinv ρ hρ (Finset.mem_filter.mp hs).2, Finset.sum_const,
    nsmul_eq_mul]

end Haar

end B0175
