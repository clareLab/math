module

public import B0135.Coinduction.MeasureUpper

@[expose] public section

namespace B0135

open MeasureTheory Filter Set

variable {H A : Type*} [Group H] [MeasurableSpace A]

omit [MeasurableSpace A] in
theorem shift_shift (k h : H) (x : H → A) : shift k (shift h x) = shift (k * h) x := by
  funext g
  simp [shift, mul_inv_rev, mul_assoc]

theorem measure_eq_zero_or_one_of_ae_invariant [Countable H] (μ : Measure (H → A))
    (herg : IsShiftErgodic μ) {E : Set (H → A)} (hE : MeasurableSet E)
    (hinv : ∀ h : H, ∀ᵐ x ∂μ, (shift h x ∈ E ↔ x ∈ E)) : μ E = 0 ∨ μ E = 1 := by
  set E' := ⋂ h : H, shift h ⁻¹' E with hE'
  have hE'm : MeasurableSet E' := MeasurableSet.iInter fun h => measurable_shift h hE
  have hE'inv : ∀ g : H, shift g ⁻¹' E' = E' := by
    intro g
    ext x
    simp only [hE', mem_preimage, mem_iInter]
    constructor
    · intro hx h
      have := hx (h * g⁻¹)
      rwa [shift_shift, inv_mul_cancel_right] at this
    · intro hx h
      rw [shift_shift]
      exact hx (h * g)
  have hae : E' =ᵐ[μ] E := by
    have hall : ∀ᵐ x ∂μ, ∀ h : H, (shift h x ∈ E ↔ x ∈ E) := ae_all_iff.2 hinv
    refine Eventually.set_eq ?_
    filter_upwards [hall] with x hx
    simp only [hE', mem_iInter, mem_preimage]
    exact ⟨fun h => (hx 1).1 (h 1), fun h g => (hx g).2 h⟩
  rw [← measure_congr hae]
  exact herg E' hE'm hE'inv

theorem exists_ae_eq_const_of_invariant [Countable H] (μ : Measure (H → A))
    [IsProbabilityMeasure μ] (herg : IsShiftErgodic μ) {M : (H → A) → ℝ} (hM : Measurable M)
    (hinv : ∀ h : H, M ∘ shift h =ᵐ[μ] M) : ∃ c : ℝ, M =ᵐ[μ] fun _ => c := by
  have hmeas : ∀ t : ℝ, MeasurableSet {x | M x ≤ t} := fun t =>
    measurableSet_le hM measurable_const
  have h01 : ∀ t : ℝ, μ {x | M x ≤ t} = 0 ∨ μ {x | M x ≤ t} = 1 := by
    intro t
    refine measure_eq_zero_or_one_of_ae_invariant μ herg (hmeas t) fun h => ?_
    filter_upwards [hinv h] with x hx
    have hx' : M (shift h x) = M x := hx
    show M (shift h x) ≤ t ↔ M x ≤ t
    rw [hx']
  have hne : ∃ n : ℕ, μ {x | M x ≤ n} = 1 := by
    by_contra hcon
    push Not at hcon
    have h0 : ∀ n : ℕ, μ {x | M x ≤ n} = 0 := fun n => (h01 n).resolve_right (hcon n)
    have hnull : μ (⋃ n : ℕ, {x | M x ≤ n}) = 0 := measure_iUnion_null h0
    have hU : (⋃ n : ℕ, {x | M x ≤ (n : ℝ)}) = univ := by
      ext x
      simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_ge (M x)
      exact ⟨n, hn⟩
    rw [hU, measure_univ] at hnull
    exact one_ne_zero hnull
  have hlow : ∃ n : ℕ, μ {x | M x ≤ -(n : ℝ)} = 0 := by
    by_contra hcon
    push Not at hcon
    have h0 : ∀ n : ℕ, μ {x | M x ≤ -(n : ℝ)}ᶜ = 0 := fun n =>
      (prob_compl_eq_zero_iff (hmeas _)).2 ((h01 _).resolve_left (hcon n))
    have hnull : μ (⋃ n : ℕ, {x | M x ≤ -(n : ℝ)}ᶜ) = 0 := measure_iUnion_null h0
    have hU : (⋃ n : ℕ, {x | M x ≤ -(n : ℝ)}ᶜ) = univ := by
      ext x
      simp only [mem_iUnion, mem_compl_iff, mem_ofPred_eq, not_le, mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_gt (-M x)
      exact ⟨n, by linarith⟩
    rw [hU, measure_univ] at hnull
    exact one_ne_zero hnull
  obtain ⟨n₁, hn₁⟩ := hne
  obtain ⟨n₀, hn₀⟩ := hlow
  set S := {t : ℝ | μ {x | M x ≤ t} = 1} with hS
  have hSne : S.Nonempty := ⟨n₁, hn₁⟩
  have hSbdd : BddBelow S := ⟨-(n₀ : ℝ), fun t ht => by
    by_contra hlt
    push Not at hlt
    have hle : μ {x | M x ≤ t} ≤ μ {x | M x ≤ -(n₀ : ℝ)} :=
      measure_mono fun x hx => le_trans hx hlt.le
    rw [show μ {x | M x ≤ t} = 1 from ht, hn₀] at hle
    exact one_ne_zero (le_zero_iff.1 hle)⟩
  refine ⟨sInf S, ?_⟩
  have hlt : μ {x | M x < sInf S} = 0 := by
    have hsub : {x | M x < sInf S} ⊆ ⋃ n : ℕ, {x | M x ≤ sInf S - 1 / (n + 1)} := by
      intro x hx
      simp only [mem_ofPred_eq] at hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
      exact mem_iUnion.2 ⟨n, by simp only [mem_ofPred_eq]; linarith⟩
    refine measure_mono_null hsub (measure_iUnion_null fun n => ?_)
    refine (h01 _).resolve_right fun h1 => ?_
    have hle := csInf_le hSbdd (show sInf S - 1 / ((n : ℝ) + 1) ∈ S from h1)
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hgt : μ {x | sInf S < M x} = 0 := by
    have hsub : {x | sInf S < M x} ⊆ ⋃ n : ℕ, {x | M x ≤ sInf S + 1 / (n + 1)}ᶜ := by
      intro x hx
      simp only [mem_ofPred_eq] at hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
      exact mem_iUnion.2 ⟨n, by simp only [mem_compl_iff, mem_ofPred_eq, not_le]; linarith⟩
    refine measure_mono_null hsub (measure_iUnion_null fun n => ?_)
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨s, hs, hslt⟩ := exists_lt_of_csInf_lt hSne
      (show sInf S < sInf S + 1 / ((n : ℝ) + 1) by linarith)
    refine measure_mono_null (show {x | M x ≤ sInf S + 1 / ((n : ℝ) + 1)}ᶜ ⊆ {x | M x ≤ s}ᶜ from
      compl_subset_compl.2 fun x hx => le_trans hx hslt.le) ?_
    exact (prob_compl_eq_zero_iff (hmeas s)).2 hs
  have h1 : ∀ᵐ x ∂μ, sInf S ≤ M x := ae_iff.2 (by simpa only [not_le] using hlt)
  have h2 : ∀ᵐ x ∂μ, M x ≤ sInf S := ae_iff.2 (by simpa only [not_le] using hgt)
  filter_upwards [h1, h2] with x hx1 hx2
  exact le_antisymm hx2 hx1

end B0135
