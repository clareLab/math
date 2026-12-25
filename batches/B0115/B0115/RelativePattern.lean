module

public import B0057.Failure

@[expose] public section

namespace B0115

open B0057 B0057.Statements Finset Statements
open scoped BigOperators Classical

theorem expect_indicator_nonneg {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    0 ≤ 𝔼 a, if P a then (1 : ℝ) else 0 :=
  Finset.expect_nonneg fun _ _ => by split_ifs <;> norm_num

theorem expect_indicator_le_one {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    (𝔼 a, if P a then (1 : ℝ) else 0) ≤ 1 := by
  rcases isEmpty_or_nonempty α with hα | hα
  · simp [Finset.univ_eq_empty]
  · calc (𝔼 a, if P a then (1 : ℝ) else 0) ≤ 𝔼 _a : α, (1 : ℝ) :=
          Finset.expect_le_expect fun _ _ => by split_ifs <;> norm_num
      _ = 1 := Fintype.expect_const _

namespace AffineInvariantFamily

open B0057.AffineInvariantFamily

variable {q : ℕ} [NeZero q] {E : Type} [AddCommGroup E] [Fintype E]
  (R : AffineInvariantFamily q E)

def vertexMap {M s : ℕ} (κ : CubeParameter (R.filtration M) s) :
    Finset (Fin s) → R.derivSubgroup M 1 :=
  fun S => cubeVertex (fun I => (κ I : R.derivSubgroup M 1)) S

noncomputable def relativeLaw {M n s : ℕ} (h : Fin M → Fin n → ZMod q) (V : R.carrier n)
    (τ : Finset (Fin s) → R.derivSubgroup M 1) : ℝ :=
  𝔼 c : Fin (s + 1) → Fin n → ZMod q, if (vertexMap R) (R.mobiusHom h c V) = τ then 1 else 0

noncomputable def relativeCubeLaw {M s : ℕ} (τ : Finset (Fin s) → R.derivSubgroup M 1) : ℝ :=
  𝔼 κ : CubeParameter (R.filtration M) s, if (vertexMap R) κ = τ then 1 else 0

noncomputable def relativeDistance {M n : ℕ} (s : ℕ) (h : Fin M → Fin n → ZMod q)
    (V : R.carrier n) : ℝ :=
  ∑ τ : Finset (Fin s) → R.derivSubgroup M 1, |(relativeLaw R) h V τ - (relativeCubeLaw R) τ|

def vertexEmbedding {M s : ℕ} (ρ : (Fin M → ZMod q) → E) :
    (Finset (Fin s) → R.derivSubgroup M 1) ↪ (Finset (Fin s) → (Fin M → ZMod q) → E) where
  toFun τ S := ρ + ((τ S : R.derivSubgroup M 1) : (Fin M → ZMod q) → E)
  inj' τ τ' hτ := by
    funext S
    have := congrFun hτ S
    exact Subtype.ext (add_left_cancel this)

omit [NeZero q] [Fintype E] in
theorem pattern_eq_vertexEmbedding {M n s : ℕ} (h : Fin M → Fin n → ZMod q)
    (c : Fin (s + 1) → Fin n → ZMod q) (V : R.carrier n) :
    pattern h (V : (Fin n → ZMod q) → E) c =
      (vertexEmbedding R) (restriction h (V : (Fin n → ZMod q) → E) 0)
        ((vertexMap R) (R.mobiusHom h c V)) := by
  rw [pattern_eq_cubePattern]
  rfl

omit [NeZero q] [Fintype E] in
theorem cubePattern_eq_vertexEmbedding {M s : ℕ} (ρ : (Fin M → ZMod q) → E)
    (κ : CubeParameter (R.filtration M) s) :
    R.cubePattern ρ κ = (vertexEmbedding R) ρ ((vertexMap R) κ) := rfl

theorem lawDistance_eq_relativeDistance {M n s : ℕ} (h : Fin M → Fin n → ZMod q)
    (V : R.carrier n) :
    ∑ π : Finset (Fin s) → (Fin M → ZMod q) → E, |patternLaw h (V : (Fin n → ZMod q) → E) π -
        R.cubeLaw (restriction h (V : (Fin n → ZMod q) → E) 0) π| =
      (relativeDistance R) s h V := by
  set ρ := restriction h (V : (Fin n → ZMod q) → E) 0 with hρ
  set ι := vertexEmbedding R (s := s) ρ with hι
  have hP : ∀ π, patternLaw h (V : (Fin n → ZMod q) → E) π =
      𝔼 c : Fin (s + 1) → Fin n → ZMod q, if ι ((vertexMap R) (R.mobiusHom h c V)) = π then 1
        else 0 := by
    intro π
    rw [patternLaw]
    exact Finset.expect_congr rfl fun c _ =>
      if_congr (by rw [pattern_eq_vertexEmbedding]) rfl rfl
  have hM : ∀ π, R.cubeLaw ρ π =
      𝔼 κ : CubeParameter (R.filtration M) s, if ι ((vertexMap R) κ) = π then 1 else 0 := by
    intro π
    rw [cubeLaw]
    exact Finset.expect_congr rfl fun κ _ => if_congr Iff.rfl rfl rfl
  have hzero : ∀ π, π ∉ univ.map ι → |patternLaw h (V : (Fin n → ZMod q) → E) π -
      R.cubeLaw ρ π| = 0 := by
    intro π hπ
    have hne : ∀ τ, ι τ ≠ π := fun τ hτ => hπ (mem_map.2 ⟨τ, mem_univ _, hτ⟩)
    rw [hP, hM]
    simp [hne]
  rw [← sum_subset (subset_univ (univ.map ι)) (fun π _ hπ => hzero π hπ), sum_map,
    relativeDistance]
  refine sum_congr rfl fun τ _ => ?_
  rw [hP, hM, relativeLaw, relativeCubeLaw]
  congr 2 <;> exact Finset.expect_congr rfl fun _ _ => if_congr ι.injective.eq_iff rfl rfl

set_option maxHeartbeats 2000000 in
theorem expect_sq_relativeLaw_sub_le {M n s : ℕ} (h : Fin M → Fin n → ZMod q)
    (τ : Finset (Fin s) → R.derivSubgroup M 1) :
    𝔼 V : R.carrier n, ((relativeLaw R) h V τ - (relativeCubeLaw R) τ) ^ 2 ≤
      𝔼 c : Fin (s + 1) → Fin n → ZMod q, 𝔼 c' : Fin (s + 1) → Fin n → ZMod q,
        if HasLeftInverse (Fin.append h (Fin.append c c')) then (0 : ℝ) else 1 := by
  set μ := (relativeCubeLaw R) τ with hμ
  set a : CubeParameter (R.filtration M) s → ℝ := fun κ =>
    (if (vertexMap R) κ = τ then 1 else 0) - μ with ha
  have hμ0 : 0 ≤ μ := expect_indicator_nonneg _
  have hμ1 : μ ≤ 1 := expect_indicator_le_one _
  have hab : ∀ κ, |a κ| ≤ 1 := by
    intro κ
    simp only [ha, abs_le]
    split_ifs <;> constructor <;> linarith
  have hsq : ∀ V : R.carrier n, ((relativeLaw R) h V τ - μ) ^ 2 =
      𝔼 c, 𝔼 c', a (R.mobiusHom h c V) * a (R.mobiusHom h c' V) := by
    intro V
    have e : (relativeLaw R) h V τ - μ = 𝔼 c : Fin (s + 1) → Fin n → ZMod q,
        a (R.mobiusHom h c V) := by
      rw [ha, Finset.expect_sub_distrib, Fintype.expect_const, relativeLaw]
    rw [e, sq, Finset.expect_mul_expect]
  simp only [hsq]
  rw [Finset.expect_comm]
  refine Finset.expect_le_expect fun c _ => ?_
  rw [Finset.expect_comm]
  refine Finset.expect_le_expect fun c' _ => ?_
  by_cases hL : HasLeftInverse (Fin.append h (Fin.append c c'))
  · simp only [hL, ↓reduceIte]
    let G : R.carrier M × CubeParameter (R.filtration M) s ×
        CubeParameter (R.filtration M) s → ℝ := fun T => a T.2.1 * a T.2.2
    have hG : ∀ V, a (R.mobiusHom h c V) * a (R.mobiusHom h c' V) =
        G (R.cubeMap h c c' V) := fun V => rfl
    have hz : 𝔼 κ : CubeParameter (R.filtration M) s, a κ = 0 := by
      simp only [ha]
      rw [Finset.expect_sub_distrib, Fintype.expect_const, hμ, relativeCubeLaw, sub_self]
    have hsurj_avg : 𝔼 V : R.carrier n, G (R.cubeMap h c c' V) = 𝔼 T, G T :=
      expect_comp_surjective (R.cubeMap h c c') (R.cubeMap_surjective h c c' hL) G
    have hcenter : 𝔼 T, G T = 0 := by
      rw [expect_prod_type]
      refine (Finset.expect_congr rfl fun ρ _ => ?_).trans (Finset.expect_const_zero _)
      rw [expect_prod_type]
      change 𝔼 κ, 𝔼 κ', a κ * a κ' = 0
      rw [← Finset.expect_mul_expect, hz, zero_mul]
    rw [Finset.expect_congr rfl fun V _ => hG V, hsurj_avg, hcenter]
  · simp only [hL, ↓reduceIte]
    calc 𝔼 V : R.carrier n, a (R.mobiusHom h c V) * a (R.mobiusHom h c' V)
        ≤ 𝔼 _V : R.carrier n, (1 : ℝ) :=
          Finset.expect_le_expect fun V _ => by
            have h1 := hab (R.mobiusHom h c V)
            have h2 := hab (R.mobiusHom h c' V)
            calc a (R.mobiusHom h c V) * a (R.mobiusHom h c' V)
                ≤ |a (R.mobiusHom h c V) * a (R.mobiusHom h c' V)| := le_abs_self _
              _ = |a (R.mobiusHom h c V)| * |a (R.mobiusHom h c' V)| := abs_mul _ _
              _ ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
              _ = 1 := one_mul 1
      _ = 1 := Fintype.expect_const _

theorem expect_expect_relativeSq_le {p e : ℕ} [Fact p.Prime] (hq : q = p ^ e) (he : 1 ≤ e)
    (M n s : ℕ) :
    𝔼 V : R.carrier n, 𝔼 h : Fin M → Fin n → ZMod q, ∑ τ : Finset (Fin s) → R.derivSubgroup M 1,
        ((relativeLaw R) h V τ - (relativeCubeLaw R) τ) ^ 2 ≤
      (Fintype.card (Finset (Fin s) → R.derivSubgroup M 1) : ℝ) *
        ((M + (s + 1 + (s + 1)) : ℕ) * (p : ℝ) ^ (M + (s + 1 + (s + 1))) / p ^ n) := by
  set N : ℝ := (Fintype.card (Finset (Fin s) → R.derivSubgroup M 1) : ℝ) with hN
  set r := M + (s + 1 + (s + 1)) with hr
  set β : ℝ := (r : ℕ) * (p : ℝ) ^ r / p ^ n with hβ
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hA : ∀ h : Fin M → Fin n → ZMod q, 𝔼 V : R.carrier n,
      ∑ τ : Finset (Fin s) → R.derivSubgroup M 1,
        ((relativeLaw R) h V τ - (relativeCubeLaw R) τ) ^ 2 ≤
      N * 𝔼 c : Fin (s + 1) → Fin n → ZMod q, 𝔼 c' : Fin (s + 1) → Fin n → ZMod q,
        if HasLeftInverse (Fin.append h (Fin.append c c')) then (0 : ℝ) else 1 := by
    intro h
    rw [Finset.expect_sum_comm]
    calc ∑ τ : Finset (Fin s) → R.derivSubgroup M 1, 𝔼 V : R.carrier n,
          ((relativeLaw R) h V τ - (relativeCubeLaw R) τ) ^ 2
        ≤ ∑ _τ : Finset (Fin s) → R.derivSubgroup M 1,
          𝔼 c : Fin (s + 1) → Fin n → ZMod q, 𝔼 c' : Fin (s + 1) → Fin n → ZMod q,
            if HasLeftInverse (Fin.append h (Fin.append c c')) then (0 : ℝ) else 1 :=
          sum_le_sum fun τ _ => (expect_sq_relativeLaw_sub_le R) h τ
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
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
  rw [Finset.expect_comm]
  calc _ ≤ 𝔼 h : Fin M → Fin n → ZMod q, N *
        𝔼 c : Fin (s + 1) → Fin n → ZMod q, 𝔼 c' : Fin (s + 1) → Fin n → ZMod q,
          (if HasLeftInverse (Fin.append h (Fin.append c c')) then (0 : ℝ) else 1) :=
        Finset.expect_le_expect fun h _ => hA h
    _ ≤ N * β := by
        rw [← Finset.mul_expect]
        exact mul_le_mul_of_nonneg_left hB hN0

theorem sq_relativeDistance_le {M n s : ℕ} (h : Fin M → Fin n → ZMod q) (V : R.carrier n) :
    (relativeDistance R) s h V ^ 2 ≤ (Fintype.card (Finset (Fin s) → R.derivSubgroup M 1) : ℝ) *
      ∑ τ : Finset (Fin s) → R.derivSubgroup M 1,
        ((relativeLaw R) h V τ - (relativeCubeLaw R) τ) ^ 2 := by
  have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Finset (Fin s) → R.derivSubgroup M 1)))
    (f := fun τ => |(relativeLaw R) h V τ - (relativeCubeLaw R) τ|)
  simp only [sq_abs, card_univ] at this
  exact this

theorem card_relativeDistance_gt_le {p e : ℕ} [Fact p.Prime] (hq : q = p ^ e) (he : 1 ≤ e)
    (M n s : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    ((univ.filter fun Vh : R.carrier n × (Fin M → Fin n → ZMod q) =>
        ¬ (relativeDistance R) s Vh.2 Vh.1 ≤ τ).card : ℝ) ≤
      (Fintype.card (Finset (Fin s) → R.derivSubgroup M 1) : ℝ) ^ 2 *
        ((M + (s + 1 + (s + 1)) : ℕ) * (p : ℝ) ^ (M + (s + 1 + (s + 1))) / p ^ n) / τ ^ 2 *
        (Fintype.card (R.carrier n) * Fintype.card (Fin M → Fin n → ZMod q)) := by
  set N : ℝ := (Fintype.card (Finset (Fin s) → R.derivSubgroup M 1) : ℝ) with hN
  set β : ℝ := ((M + (s + 1 + (s + 1)) : ℕ) * (p : ℝ) ^ (M + (s + 1 + (s + 1))) / p ^ n)
    with hβ
  set Z : R.carrier n → (Fin M → Fin n → ZMod q) → ℝ := fun V h =>
    ∑ τ : Finset (Fin s) → R.derivSubgroup M 1, ((relativeLaw R) h V τ - (relativeCubeLaw R) τ) ^ 2
    with hZ
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hZ0 : ∀ V h, 0 ≤ Z V h := fun V h => sum_nonneg fun _ _ => sq_nonneg _
  set cV := (Fintype.card (R.carrier n) : ℝ) with hcV
  set cH := (Fintype.card (Fin M → Fin n → ZMod q) : ℝ) with hcH
  have hE := (expect_expect_relativeSq_le R) hq he M n s
  have hsum : ∑ Vh : R.carrier n × (Fin M → Fin n → ZMod q), Z Vh.1 Vh.2 ≤
      cV * cH * (N * β) := by
    have e : ∑ Vh : R.carrier n × (Fin M → Fin n → ZMod q), Z Vh.1 Vh.2 =
        cV * cH * 𝔼 V : R.carrier n, 𝔼 h : Fin M → Fin n → ZMod q, Z V h := by
      have h1 : (Fintype.card (R.carrier n) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
      have h2 : (Fintype.card (Fin M → Fin n → ZMod q) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.2 Fintype.card_ne_zero
      rw [Fintype.sum_prod_type, hcV, hcH]
      simp only [Fintype.expect_eq_sum_div_card, ← sum_div]
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left hE (by rw [hcV, hcH]; positivity)
  have hτ2 : 0 < τ ^ 2 := by positivity
  have hbad : τ ^ 2 * ((univ.filter fun Vh : R.carrier n × (Fin M → Fin n → ZMod q) =>
      ¬ (relativeDistance R) s Vh.2 Vh.1 ≤ τ).card : ℝ) ≤ N * (cV * cH * (N * β)) := by
    calc τ ^ 2 * ((univ.filter fun Vh : R.carrier n × (Fin M → Fin n → ZMod q) =>
          ¬ (relativeDistance R) s Vh.2 Vh.1 ≤ τ).card : ℝ)
        = ∑ Vh ∈ univ.filter (fun Vh : R.carrier n × (Fin M → Fin n → ZMod q) =>
            ¬ (relativeDistance R) s Vh.2 Vh.1 ≤ τ), τ ^ 2 := by
          rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ Vh ∈ univ.filter (fun Vh : R.carrier n × (Fin M → Fin n → ZMod q) =>
            ¬ (relativeDistance R) s Vh.2 Vh.1 ≤ τ), N * Z Vh.1 Vh.2 := by
          refine sum_le_sum fun Vh hVh => ?_
          have h1 : τ < (relativeDistance R) s Vh.2 Vh.1 := lt_of_not_ge (mem_filter.1 hVh).2
          have h2 : τ ^ 2 ≤ (relativeDistance R) s Vh.2 Vh.1 ^ 2 := by nlinarith
          exact h2.trans ((sq_relativeDistance_le R) Vh.2 Vh.1)
      _ ≤ ∑ Vh : R.carrier n × (Fin M → Fin n → ZMod q), N * Z Vh.1 Vh.2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun Vh _ _ => mul_nonneg hN0 (hZ0 _ _))
      _ = N * ∑ Vh : R.carrier n × (Fin M → Fin n → ZMod q), Z Vh.1 Vh.2 :=
          (mul_sum _ _ _).symm
      _ ≤ N * (cV * cH * (N * β)) := mul_le_mul_of_nonneg_left hsum hN0
  rw [div_mul_eq_mul_div, le_div_iff₀ hτ2]
  linarith

theorem exists_card_relativeDistance_le {p e : ℕ} [Fact p.Prime] (hq : q = p ^ e) (he : 1 ≤ e)
    (M n s : ℕ) {τ : ℝ} (hτ : 0 < τ) : ∃ V : R.carrier n,
      (1 - (Fintype.card (Finset (Fin s) → R.derivSubgroup M 1) : ℝ) ^ 2 *
        ((M + (s + 1 + (s + 1)) : ℕ) * (p : ℝ) ^ (M + (s + 1 + (s + 1))) / p ^ n) / τ ^ 2) *
        Fintype.card (Fin M → Fin n → ZMod q) ≤
      (univ.filter fun h : Fin M → Fin n → ZMod q => (relativeDistance R) s h V ≤ τ).card := by
  set X : ℝ := (Fintype.card (Finset (Fin s) → R.derivSubgroup M 1) : ℝ) ^ 2 *
    ((M + (s + 1 + (s + 1)) : ℕ) * (p : ℝ) ^ (M + (s + 1 + (s + 1))) / p ^ n) / τ ^ 2 with hX
  set cH := (Fintype.card (Fin M → Fin n → ZMod q) : ℝ) with hcH
  have hpairs := (card_relativeDistance_gt_le R) hq he M n s hτ
  rw [← hX, ← hcH] at hpairs
  have hsplit : ((univ.filter fun Vh : R.carrier n × (Fin M → Fin n → ZMod q) =>
      ¬ (relativeDistance R) s Vh.2 Vh.1 ≤ τ).card : ℝ) =
      ∑ V : R.carrier n, ((univ.filter fun h : Fin M → Fin n → ZMod q =>
        ¬ (relativeDistance R) s h V ≤ τ).card : ℝ) := by
    simp only [card_filter, Nat.cast_sum, Fintype.sum_prod_type]
  rw [hsplit] at hpairs
  obtain ⟨V, -, hV⟩ := Finset.exists_le_of_sum_le (s := (univ : Finset (R.carrier n)))
    (f := fun V => ((univ.filter fun h : Fin M → Fin n → ZMod q =>
        ¬ (relativeDistance R) s h V ≤ τ).card : ℝ)) (g := fun _ => X * cH) univ_nonempty
    (by
      rw [sum_const, card_univ, nsmul_eq_mul]
      linarith)
  refine ⟨V, ?_⟩
  have hc := card_filter_add_card_filter_not (s := (univ : Finset (Fin M → Fin n → ZMod q)))
    (fun h => (relativeDistance R) s h V ≤ τ)
  rw [card_univ] at hc
  have hc' : ((univ.filter fun h : Fin M → Fin n → ZMod q => (relativeDistance R) s h V ≤ τ).card
      : ℝ) + (univ.filter fun h : Fin M → Fin n → ZMod q =>
        ¬ (relativeDistance R) s h V ≤ τ).card = cH := by
    rw [hcH]
    exact_mod_cast hc
  nlinarith

end AffineInvariantFamily

end B0115
