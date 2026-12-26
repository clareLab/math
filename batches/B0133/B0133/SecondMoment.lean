module

public import B0057.Equidistribution

@[expose] public section

namespace B0133

open Finset B0057 B0057.AffineInvariantFamily
open scoped BigOperators Classical

variable {q : ℕ} [NeZero q] {E : Type} [AddCommGroup E] [Fintype E]
  (R : B0057.AffineInvariantFamily q E)

theorem sum_cubeLaw {M s : ℕ} (ρ : (Fin M → ZMod q) → E) :
    ∑ π : Finset (Fin s) → (Fin M → ZMod q) → E, R.cubeLaw ρ π = 1 := by
  simp only [B0057.AffineInvariantFamily.cubeLaw]
  rw [← Finset.expect_sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact Fintype.expect_const _

theorem sum_centeredIndicator_mul_le_two {M s : ℕ} (ρ : (Fin M → ZMod q) → E)
    (κ κ' : CubeParameter (R.filtration M) s) :
    ∑ π : Finset (Fin s) → (Fin M → ZMod q) → E,
      R.centeredIndicator π ρ κ * R.centeredIndicator π ρ κ' ≤ 2 := by
  have hpt : ∀ π, R.centeredIndicator π ρ κ * R.centeredIndicator π ρ κ' ≤
      (if R.cubePattern ρ κ = π then (1 : ℝ) else 0) + R.cubeLaw ρ π := by
    intro π
    have h0 := R.cubeLaw_nonneg ρ π
    have h1 := R.cubeLaw_le_one ρ π
    simp only [centeredIndicator]
    split_ifs <;> nlinarith
  calc _ ≤ ∑ π : Finset (Fin s) → (Fin M → ZMod q) → E,
        ((if R.cubePattern ρ κ = π then (1 : ℝ) else 0) + R.cubeLaw ρ π) :=
        sum_le_sum fun π _ => hpt π
    _ = 2 := by
        rw [sum_add_distrib, sum_ite_eq]
        simp only [mem_univ, ↓reduceIte]
        rw [sum_cubeLaw]
        norm_num

theorem expect_sum_sq_le {M n s : ℕ} (h : Fin M → Fin n → ZMod q) :
    𝔼 V : R.carrier n, ∑ π : Finset (Fin s) → (Fin M → ZMod q) → E,
      (patternLaw h (V : (Fin n → ZMod q) → E) π -
        R.cubeLaw (restriction h (V : (Fin n → ZMod q) → E) 0) π) ^ 2 ≤
      2 * 𝔼 c : Fin (s + 1) → Fin n → ZMod q, 𝔼 c' : Fin (s + 1) → Fin n → ZMod q,
        if HasLeftInverse (Fin.append h (Fin.append c c')) then (0 : ℝ) else 1 := by
  have hsq : ∀ V : R.carrier n, ∑ π : Finset (Fin s) → (Fin M → ZMod q) → E,
      (patternLaw h (V : (Fin n → ZMod q) → E) π -
        R.cubeLaw (restriction h (V : (Fin n → ZMod q) → E) 0) π) ^ 2 =
      𝔼 c : Fin (s + 1) → Fin n → ZMod q, 𝔼 c' : Fin (s + 1) → Fin n → ZMod q,
        ∑ π : Finset (Fin s) → (Fin M → ZMod q) → E,
          R.centeredIndicator π (R.restrictionHom h V) (R.mobiusHom h c V) *
          R.centeredIndicator π (R.restrictionHom h V) (R.mobiusHom h c' V) := by
    intro V
    have e : ∀ π : Finset (Fin s) → (Fin M → ZMod q) → E,
        patternLaw h (V : (Fin n → ZMod q) → E) π -
          R.cubeLaw (restriction h (V : (Fin n → ZMod q) → E) 0) π =
        𝔼 c : Fin (s + 1) → Fin n → ZMod q,
          R.centeredIndicator π (R.restrictionHom h V) (R.mobiusHom h c V) := by
      intro π
      simp only [← R.indicator_pattern_sub_eq]
      rw [Finset.expect_sub_distrib, Fintype.expect_const, patternLaw]
    simp only [e, sq, Finset.expect_mul_expect]
    symm
    simp only [Finset.expect_sum_comm]
  simp only [hsq]
  rw [Finset.expect_comm, Finset.mul_expect]
  refine Finset.expect_le_expect fun c _ => ?_
  rw [Finset.expect_comm, Finset.mul_expect]
  refine Finset.expect_le_expect fun c' _ => ?_
  by_cases hL : HasLeftInverse (Fin.append h (Fin.append c c'))
  · simp only [hL, ↓reduceIte, mul_zero]
    rw [Finset.expect_sum_comm]
    exact (sum_eq_zero fun π _ => R.expect_mul_indicator_eq_zero h c c' π hL).le
  · simp only [hL, ↓reduceIte, mul_one]
    exact (Finset.expect_le_expect fun V _ => sum_centeredIndicator_mul_le_two R _ _ _).trans
      (Fintype.expect_const (2 : ℝ)).le

theorem exists_card_filter_ge {p e : ℕ} [Fact p.Prime] (hq : q = p ^ e) (he : 1 ≤ e)
    (M n s : ℕ) {τ : ℝ} (hτ : 0 < τ) : ∃ V : R.carrier n,
      (1 - 2 * (Fintype.card (CubeParameter (R.filtration M) s) : ℝ) *
        ((M + (s + 1 + (s + 1)) : ℕ) * (p : ℝ) ^ (M + (s + 1 + (s + 1))) / p ^ n) / τ ^ 2) *
        Fintype.card (Fin M → Fin n → ZMod q) ≤
      (univ.filter fun h : Fin M → Fin n → ZMod q =>
        ∑ π : Finset (Fin s) → (Fin M → ZMod q) → E, |patternLaw h (V : _ → E) π -
        R.cubeLaw (restriction h (V : (Fin n → ZMod q) → E) 0) π| ≤ τ).card := by
  set L : ℝ := (Fintype.card (CubeParameter (R.filtration M) s) : ℝ) with hL
  set r := M + (s + 1 + (s + 1)) with hr
  set β : ℝ := (r : ℕ) * (p : ℝ) ^ r / p ^ n with hβ
  have hL0 : 0 ≤ L := Nat.cast_nonneg _
  set Z : R.carrier n → (Fin M → Fin n → ZMod q) → ℝ := fun V h =>
    ∑ π : Finset (Fin s) → (Fin M → ZMod q) → E,
    (patternLaw h (V : _ → E) π - R.cubeLaw (restriction h (V : (Fin n → ZMod q) → E) 0) π) ^ 2
    with hZ
  have hB : 𝔼 h : Fin M → Fin n → ZMod q, 𝔼 c : Fin (s + 1) → Fin n → ZMod q,
      𝔼 c' : Fin (s + 1) → Fin n → ZMod q,
        (if HasLeftInverse (Fin.append h (Fin.append c c')) then (0 : ℝ) else 1) ≤ β := by
    have e1 : ∀ h : Fin M → Fin n → ZMod q, 𝔼 c : Fin (s + 1) → Fin n → ZMod q,
        𝔼 c' : Fin (s + 1) → Fin n → ZMod q,
          (if HasLeftInverse (Fin.append h (Fin.append c c')) then (0 : ℝ) else 1) =
        𝔼 u : Fin (s + 1 + (s + 1)) → Fin n → ZMod q,
          (if HasLeftInverse (Fin.append h u) then (0 : ℝ) else 1) := fun h =>
      expect_append_eq (fun u => if HasLeftInverse (Fin.append h u) then (0 : ℝ) else 1)
    simp only [e1]
    rw [expect_append_eq (fun u => if HasLeftInverse u then (0 : ℝ) else 1)]
    exact expect_not_hasLeftInverse_le hq he
  have hC : 𝔼 V, 𝔼 h, Z V h ≤ 2 * β := by
    rw [Finset.expect_comm]
    calc 𝔼 h, 𝔼 V, Z V h ≤ 𝔼 h : Fin M → Fin n → ZMod q, 2 *
          𝔼 c : Fin (s + 1) → Fin n → ZMod q, 𝔼 c' : Fin (s + 1) → Fin n → ZMod q,
            (if HasLeftInverse (Fin.append h (Fin.append c c')) then (0 : ℝ) else 1) :=
          Finset.expect_le_expect fun h _ => expect_sum_sq_le R h
      _ ≤ 2 * β := by
          rw [← Finset.mul_expect]
          exact mul_le_mul_of_nonneg_left hB (by norm_num)
  obtain ⟨V, -, hV⟩ := Finset.exists_le_of_expect_le_expect (s := univ)
    (f := fun _ => 2 * β) (g := fun V => 𝔼 h, Z V h) univ_nonempty
    (by rw [Finset.expect_const univ_nonempty]; exact hC)
  refine ⟨V, ?_⟩
  set D : (Fin M → Fin n → ZMod q) → ℝ := fun h =>
    ∑ π : Finset (Fin s) → (Fin M → ZMod q) → E, |patternLaw h (V : _ → E) π -
    R.cubeLaw (restriction h (V : (Fin n → ZMod q) → E) 0) π| with hD
  have hDZ : ∀ h, D h ^ 2 ≤ L * Z V h := by
    intro h
    set ρ := restriction h (V : (Fin n → ZMod q) → E) 0 with hρ
    set Sg := (univ : Finset (CubeParameter (R.filtration M) s)).image (R.cubePattern ρ)
      with hSg
    have hzero : ∀ π, π ∉ Sg → patternLaw h (V : _ → E) π - R.cubeLaw ρ π = 0 := by
      intro π hπ
      have h1 : patternLaw h (V : _ → E) π = 0 := by
        refine Finset.expect_eq_zero fun c _ => ite_eq_right_iff.2 fun hc => ?_
        exfalso
        apply hπ
        rw [← hc, pattern_eq_cubePattern]
        exact mem_image_of_mem _ (mem_univ _)
      have h2 : R.cubeLaw ρ π = 0 := by
        refine Finset.expect_eq_zero fun κ _ => ite_eq_right_iff.2 fun hκ => ?_
        exfalso
        apply hπ
        rw [← hκ]
        exact mem_image_of_mem _ (mem_univ _)
      rw [h1, h2, sub_zero]
    have hDS : D h = ∑ π ∈ Sg, |patternLaw h (V : _ → E) π - R.cubeLaw ρ π| :=
      (sum_subset (subset_univ Sg) fun π _ hπ => by rw [hzero π hπ, abs_zero]).symm
    have hZS : ∑ π ∈ Sg, (patternLaw h (V : _ → E) π - R.cubeLaw ρ π) ^ 2 ≤ Z V h :=
      sum_le_sum_of_subset_of_nonneg (subset_univ Sg) fun _ _ _ => sq_nonneg _
    have hcard : (Sg.card : ℝ) ≤ L := by
      rw [hL]
      exact_mod_cast card_image_le.trans (le_of_eq card_univ)
    have hcs := sq_sum_le_card_mul_sum_sq (s := Sg)
      (f := fun π => |patternLaw h (V : _ → E) π - R.cubeLaw ρ π|)
    simp only [sq_abs] at hcs
    rw [hDS]
    calc _ ≤ Sg.card * ∑ π ∈ Sg, (patternLaw h (V : _ → E) π - R.cubeLaw ρ π) ^ 2 := hcs
      _ ≤ L * Z V h := mul_le_mul hcard hZS (sum_nonneg fun _ _ => sq_nonneg _) hL0
  have hZ0 : ∀ h, 0 ≤ Z V h := fun h => sum_nonneg fun π _ => sq_nonneg _
  set H := Fintype.card (Fin M → Fin n → ZMod q) with hH
  have hH0 : (0 : ℝ) < H := by exact_mod_cast Fintype.card_pos
  have hsumZ : ∑ h, Z V h ≤ H * (2 * β) := by
    have := hV
    rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ hH0] at this
    linarith
  have hbad : τ ^ 2 * (univ.filter fun h => ¬ D h ≤ τ).card ≤ L * (H * (2 * β)) := by
    calc τ ^ 2 * (univ.filter fun h => ¬ D h ≤ τ).card
        = ∑ h ∈ univ.filter (fun h => ¬ D h ≤ τ), τ ^ 2 := by
          rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ h ∈ univ.filter (fun h => ¬ D h ≤ τ), L * Z V h := by
          refine sum_le_sum fun h hh => ?_
          have h1 : τ < D h := lt_of_not_ge (mem_filter.1 hh).2
          have h2 : τ ^ 2 ≤ D h ^ 2 := by nlinarith
          exact h2.trans (hDZ h)
      _ ≤ ∑ h, L * Z V h :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun h _ _ => mul_nonneg hL0 (hZ0 h))
      _ = L * ∑ h, Z V h := (mul_sum _ _ _).symm
      _ ≤ L * (H * (2 * β)) := mul_le_mul_of_nonneg_left hsumZ hL0
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Fin M → Fin n → ZMod q)))
    (fun h => D h ≤ τ)
  rw [card_univ] at hsplit
  have hsplit' : ((univ.filter fun h => D h ≤ τ).card : ℝ) =
      H - (univ.filter fun h => ¬ D h ≤ τ).card := by
    have h2 : ((univ.filter fun h => D h ≤ τ).card : ℝ) +
        (univ.filter fun h => ¬ D h ≤ τ).card = H := by
      rw [hH]
      exact_mod_cast hsplit
    linarith
  rw [hsplit']
  have hτ2 : 0 < τ ^ 2 := by positivity
  have hb : ((univ.filter fun h => ¬ D h ≤ τ).card : ℝ) ≤ L * (H * (2 * β)) / τ ^ 2 := by
    rw [le_div_iff₀ hτ2]
    linarith
  calc (1 - 2 * L * β / τ ^ 2) * H = H - L * (H * (2 * β)) / τ ^ 2 := by ring
    _ ≤ _ := by linarith

end B0133
