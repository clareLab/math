module

public import B0198.Arithmetic.NormCharacterSupport

public section

namespace B0198.Arithmetic

open NumberField Finset Filter
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]
variable {a b : Kˣ} {S : Finset (PrimeIdeal K)}

theorem nonsplit_mul_iff (hs : containsRamification a S) (ht : containsRamification b S)
    (p : PrimeIdeal K) (hp : p ∉ S) :
    nonsplit (a * b) (.inl p) ↔ ¬ (nonsplit a (.inl p) ↔ nonsplit b (.inl p)) := by
  obtain ⟨x, hx⟩ := odd_valuation_exists p
  have he (z : Kˣ) (hz : containsRamification z S) :
      hilbertSymbol z x (.inl p) = if nonsplit z (.inl p) then 1 else 0 := by
    rw [hilbertSymbol_outside hz _ _ hp]
    have hn : (ord p x : ZMod 2) ≠ 0 := by
      rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ofNat, ← even_iff_two_dvd]
    rw [((show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) _).resolve_left hn]
  have hm : containsRamification (a * b) S := by
    intro q h
    by_contra hn
    have h₁ := mt (hs q) hn
    have h₂ := mt (ht q) hn
    push Not at h₁ h₂
    exact (h.resolve_left h₁.1) (by
      rw [show ord q (a * b) = ord q a + ord q b by simp [ord, add_comm]]
      exact h₁.2.add h₂.2)
  have e := hilbertSymbol_mul_left a b x (.inl p)
  rw [he _ hs, he _ ht, he _ hm] at e
  split_ifs at e <;> simp [show (1 : ZMod 2) + 1 = 0 by decide] at e <;> tauto

theorem common_negative_bound (hs : containsRamification a S) (ht : containsRamification b S)
    (χ : RayCharacter K) (T : Finset (PrimeIdeal K)) (hT : S ⊆ T)
    (h : ∀ p : PrimeIdeal K, p ∉ T → χ.value p.asIdeal = -1 →
      nonsplit a (.inl p) ∧ nonsplit b (.inl p)) (Y : ℝ) :
    2 * reciprocalSum (fun p : PrimeIdeal K => χ.value p.asIdeal = -1) Y +
      reciprocalSum (fun p => nonsplit (a * b) (.inl p)) Y ≤
      reciprocalSum (fun p => nonsplit a (.inl p)) Y +
      reciprocalSum (fun p => nonsplit b (.inl p)) Y + 3 * ∑ p ∈ T, (primeNorm p)⁻¹ := by
  have hl : ∑ p ∈ primesUpTo K Y with p ∈ T, (primeNorm p)⁻¹ ≤
      ∑ p ∈ T, (primeNorm p)⁻¹ := sum_le_sum_of_subset_of_nonneg
    (fun p hp => (mem_filter.mp hp).2) (fun p _ _ => (inv_pos.mpr (primeNorm_pos p)).le)
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 3)))
  simp only [reciprocalSum, sum_filter, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro p _
  have hn := inv_pos.mpr (primeNorm_pos p)
  by_cases hp : p ∈ T
  · rw [ite_eq_left hp]
    split_ifs <;> linarith
  rw [ite_eq_right hp]
  simp only [nonsplit_mul_iff hs ht p (fun e => hp (hT e))]
  have hh := h p hp
  split_ifs <;> first | linarith | tauto

theorem normCharacter_distinct (hs : containsRamification a S) (ht : containsRamification b S)
    (hc : outsidePrincipal S) {f : Kˣ →* Multiplicative (ZMod 2)}
    (hf : isNormCharacter a S f) (hg : isNormCharacter b S f) :
    IsSquare (a * b).val := by
  by_contra hn
  by_cases h : f = 1
  · exact hn (((hf.eq_one_iff.mp h).mul (hg.eq_one_iff.mp h)))
  have ha := mt hf.eq_one_iff.mpr h
  have hb := mt hg.eq_one_iff.mpr h
  obtain ⟨⟨V, hV, he⟩, T, hT, h₁⟩ := hf.resolve_left fun hh => h hh.2
  obtain ⟨_, U, hU, h₂⟩ := hg.resolve_left fun hh => h hh.2
  obtain ⟨χ, hχ, hq, hp⟩ := exists_relation_ray hc hV
  let D := T ∪ U
  have hh (p : PrimeIdeal K) (hd : p ∉ D) (hx : χ.value p.asIdeal = -1) :
      nonsplit a (.inl p) ∧ nonsplit b (.inl p) := by
    obtain ⟨hp', hu⟩ := hp p hx
    obtain ⟨x, hxx⟩ := hc p hp'
    have hfx : f x ≠ 1 := he.symm ▸ hu x hxx
    exact ⟨Classical.byContradiction fun e =>
      hfx (h₁ p (fun ht => hd (mem_union_left _ ht)) e x hxx),
      Classical.byContradiction fun e =>
      hfx (h₂ p (fun ht => hd (mem_union_right _ ht)) e x hxx)⟩
  obtain ⟨A, _, eA⟩ := nonsplitReciprocals a ha
  obtain ⟨B, _, eB⟩ := nonsplitReciprocals b hb
  obtain ⟨C, _, eC⟩ := nonsplitReciprocals (a * b) hn
  let E := ∑ p ∈ D, (primeNorm p)⁻¹
  obtain ⟨Y, hy, hv, hw⟩ := ((eventually_ge_atTop (3 : ℝ)).and
    ((nonsplit_threshold a ha χ hχ hq).and
      ((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually
        (eventually_gt_atTop (20 * (A + B + C + E)))))).exists
  change 20 * (A + B + C + E) < Real.log (Real.log Y) at hw
  have hD := common_negative_bound hs ht χ D (hT.trans subset_union_left) hh Y
  have hE : 0 ≤ E := sum_nonneg fun p _ => (inv_pos.mpr (primeNorm_pos p)).le
  unfold E at hw hE
  linarith only [hw, hv, hD, hE, abs_le.mp (eA Y hy), abs_le.mp (eB Y hy),
    abs_le.mp (eC Y hy)]

end B0198.Arithmetic
