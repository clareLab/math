module

public import B0198.Arithmetic.Defs

public section

namespace B0198.Arithmetic

open Filter Finset
open scoped Classical Topology

variable {K : Type*} [Field K] [NumberField K] (S : Finset (PrimeIdeal K))

theorem primeNorm_pos (p : PrimeIdeal K) : 0 < primeNorm p := by
  exact Nat.cast_pos.mpr (Ideal.absNorm_pos_iff_mem_nonZeroDivisors.mpr
    (mem_nonZeroDivisors_of_ne_zero p.ne_bot))

theorem localWeight_pos (ξ : LocalClasses S) : 0 < localWeight S ξ :=
  inv_pos.mpr (prod_pos fun p _ => pow_pos (primeNorm_pos p.val) _)

theorem twistCount_filter (Ω : Set (LocalClasses S)) (X : ℕ)
    (hX : {a : SquareClass K | discriminantNorm a ≤ X}.Finite) :
    twistCount S Ω X = ((hX.toFinset.filter fun a => localize S a ∈ Ω).card : ℝ) := by
  have he : {a : SquareClass K | discriminantNorm a ≤ X ∧ localize S a ∈ Ω} =
      ↑(hX.toFinset.filter fun a => localize S a ∈ Ω) := by
    ext a
    simp
  have e := congrArg Set.ncard he
  rw [Set.ncard_coe_finset, ← Nat.card_coe_set_eq] at e
  exact congrArg Nat.cast e

theorem twistCount_sum [Fintype (LocalClasses S)] (Ω : Set (LocalClasses S)) (X : ℕ)
    (hX : {a : SquareClass K | discriminantNorm a ≤ X}.Finite) :
    twistCount S Ω X = ∑ ξ, Ω.indicator (fun η => twistCount S {η} X) ξ := by
  rw [twistCount_filter S Ω X hX, card_eq_sum_card_fiberwise
    (f := localize S) (t := univ) (fun _ _ => mem_univ _), Nat.cast_sum]
  apply sum_congr rfl
  intro ξ _
  by_cases h : ξ ∈ Ω
  · rw [Set.indicator_of_mem h, twistCount_filter S _ X hX]
    suffices he : ((hX.toFinset.filter fun a => localize S a ∈ Ω).filter
        fun a => localize S a = ξ) = hX.toFinset.filter fun a => localize S a ∈ ({ξ} : Set _) by
      rw [he]
      congr 3
    ext a
    simp only [mem_filter, Set.mem_singleton_iff]
    grind
  · rw [Set.indicator_of_notMem h]
    have he : ((hX.toFinset.filter fun a => localize S a ∈ Ω).filter
        fun a => localize S a = ξ) = ∅ := by
      ext a
      simp only [mem_filter, notMem_empty, iff_false]
      grind
    rw [he, card_empty, Nat.cast_zero]

theorem twistCount_limit [Fintype (LocalClasses S)]
    (hf : ∀ X : ℕ, {a : SquareClass K | discriminantNorm a ≤ X}.Finite)
    {c : ℝ} (h : ∀ ξ : LocalClasses S,
      Tendsto (fun X => twistCount S {ξ} X / X) atTop (𝓝 (c * localWeight S ξ)))
    (Ω : Set (LocalClasses S)) :
    Tendsto (fun X => twistCount S Ω X / X) atTop
      (𝓝 (c * ∑ ξ, Ω.indicator (localWeight S) ξ)) := by
  simp_rw [fun X => twistCount_sum S Ω X (hf X), sum_div, mul_sum]
  apply tendsto_finsetSum
  intro ξ _
  by_cases hx : ξ ∈ Ω
  · simpa only [Set.indicator_of_mem hx] using h ξ
  · simp only [Set.indicator_of_notMem hx, zero_div, mul_zero]
    exact tendsto_const_nhds

theorem twistCount_ratio [Fintype (LocalClasses S)]
    (hf : ∀ X : ℕ, {a : SquareClass K | discriminantNorm a ≤ X}.Finite)
    {c : ℝ} (hc : 0 < c) (h : ∀ ξ : LocalClasses S,
      Tendsto (fun X => twistCount S {ξ} X / X) atTop (𝓝 (c * localWeight S ξ)))
    (Ω : Set (LocalClasses S)) (hΩ : Ω.Nonempty) (A : Set (LocalClasses S)) :
    Tendsto (fun X => twistCount S A X / twistCount S Ω X) atTop
      (𝓝 ((∑ ξ, A.indicator (localWeight S) ξ) / ∑ ξ, Ω.indicator (localWeight S) ξ)) := by
  obtain ⟨η, hη⟩ := hΩ
  have hp : 0 < ∑ ξ, Ω.indicator (localWeight S) ξ := by
    refine sum_pos' (fun ξ _ => Set.indicator_nonneg (fun x _ => (localWeight_pos S x).le) ξ)
      ⟨η, mem_univ _, ?_⟩
    rw [Set.indicator_of_mem hη]
    exact localWeight_pos S η
  have he := (twistCount_limit S hf h A).div (twistCount_limit S hf h Ω) (mul_pos hc hp).ne'
  rw [mul_div_mul_left _ _ hc.ne'] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop 0] with X hX
  exact div_div_div_cancel_right₀ (show (X : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hX.ne') _ _

theorem localMass_of_twistCount [Finite (LocalClasses S)]
    (hf : ∀ X : ℕ, {a : SquareClass K | discriminantNorm a ≤ X}.Finite)
    {c : ℝ} (hc : 0 < c) (h : ∀ ξ : LocalClasses S,
      Tendsto (fun X => twistCount S {ξ} X / X) atTop (𝓝 (c * localWeight S ξ)))
    (Ω : Set (LocalClasses S)) (hΩ : Ω.Nonempty) :
    (∃ d : ℝ, 0 < d ∧
      Tendsto (fun X => twistCount S Ω X / twistCount S Set.univ X) atTop (𝓝 d)) ∧
    ∀ ξ : LocalClasses S,
    Tendsto (fun X => twistCount S (Ω ∩ {ξ}) X / twistCount S Ω X) atTop
      (𝓝 (Ω.indicator (localWeight S) ξ / ∑ᶠ η, Ω.indicator (localWeight S) η)) := by
  let := Fintype.ofFinite (LocalClasses S)
  have pos (A : Set (LocalClasses S)) (ha : A.Nonempty) :
      0 < ∑ ξ, A.indicator (localWeight S) ξ := by
    obtain ⟨η, hη⟩ := ha
    refine sum_pos' (fun ξ _ => Set.indicator_nonneg (fun x _ => (localWeight_pos S x).le) ξ)
      ⟨η, mem_univ _, ?_⟩
    rw [Set.indicator_of_mem hη]
    exact localWeight_pos S η
  have hu : (Set.univ : Set (LocalClasses S)).Nonempty := hΩ.mono (Set.subset_univ _)
  refine ⟨⟨_, div_pos (pos Ω hΩ) (pos _ hu), twistCount_ratio S hf hc h _ hu Ω⟩, ?_⟩
  intro ξ
  have he : (∑ η, (Ω ∩ {ξ}).indicator (localWeight S) η) = Ω.indicator (localWeight S) ξ := by
    rw [sum_eq_single ξ]
    · simp [Set.indicator]
    · intro η _ hη
      simp [Set.indicator, hη]
    · simp
  rw [finsum_eq_sum_of_fintype, ← he]
  exact twistCount_ratio S hf hc h Ω hΩ _

end B0198.Arithmetic
