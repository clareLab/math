module

public import B0071.OneSite.Main
public import B0071.TwoSite.MixedDifference

@[expose] public section

namespace B0071

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace

theorem single_eq_smul {d : ℕ} (l : Fin d) (r : ℝ) :
    EuclideanSpace.single l r = r • EuclideanSpace.single l (1 : ℝ) := by
  ext i
  simp [mul_ite]

theorem inner_single_single_of_ne {d : ℕ} {l l' : Fin d} (h : l ≠ l') (r r' : ℝ) :
    ⟪EuclideanSpace.single l r, EuclideanSpace.single l' r'⟫ = 0 := by
  rw [EuclideanSpace.inner_single_right]
  simp [h.symm]

theorem planeVector_zero_eq {k d : ℕ} (h : k + 3 ≤ d) (a z : ℝ) :
    planeVector h 0 a z = EuclideanSpace.single (⟨0, by omega⟩ : Fin d) a +
      z • EuclideanSpace.single (⟨k + 2, by omega⟩ : Fin d) (1 : ℝ) := by
  have hz : ∀ l : Fin d, EuclideanSpace.single l (0 : ℝ) = 0 := fun l ↦
    (PiLp.single_eq_zero_iff 2 l).2 rfl
  simp only [planeVector, Pi.zero_apply, hz, Finset.sum_const_zero, add_zero]
  rw [← single_eq_smul]

theorem voronoiAffine_single_add_smul {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {l l' : Fin d}
    (hl : l ≠ l') (a c : ℝ) :
    voronoiAffine x (EuclideanSpace.single l a + c • EuclideanSpace.single l' (1 : ℝ)) =
      a * x l + c * x l' - (a ^ 2 + c ^ 2) / 2 := by
  rw [voronoiAffine, norm_add_sq_real, inner_smul_right, inner_single_single_of_ne hl,
    inner_add_right, inner_smul_right, EuclideanSpace.inner_single_right,
    EuclideanSpace.inner_single_right, norm_smul, PiLp.norm_single, PiLp.norm_single]
  simp

theorem exists_swap_isometry {k d : ℕ} (h : k + 3 ≤ d) :
    ∃ τ : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      (∀ r : ℝ, τ (EuclideanSpace.single ⟨0, by omega⟩ r) =
        EuclideanSpace.single ⟨1, by omega⟩ r) ∧
      (∀ r : ℝ, τ (EuclideanSpace.single ⟨1, by omega⟩ r) =
        EuclideanSpace.single ⟨0, by omega⟩ r) ∧
      (∀ r : ℝ, τ (EuclideanSpace.single ⟨k + 2, by omega⟩ r) =
        EuclideanSpace.single ⟨k + 2, by omega⟩ (-r)) ∧
      ∀ (l : Fin d) (r : ℝ), (l : ℕ) ≠ 0 → (l : ℕ) ≠ 1 → (l : ℕ) ≠ k + 2 →
        τ (EuclideanSpace.single l r) = EuclideanSpace.single l r := by
  set i₀ : Fin d := ⟨0, by omega⟩
  set i₁ : Fin d := ⟨1, by omega⟩
  set i₂ : Fin d := ⟨k + 2, by omega⟩
  have h01 : i₀ ≠ i₁ := Fin.ne_of_val_ne (show (0 : ℕ) ≠ 1 by omega)
  have h02 : i₀ ≠ i₂ := Fin.ne_of_val_ne (show (0 : ℕ) ≠ k + 2 by omega)
  have h12 : i₁ ≠ i₂ := Fin.ne_of_val_ne (show (1 : ℕ) ≠ k + 2 by omega)
  obtain ⟨Q₁, hQ₁, hQ₁'⟩ := exists_reflection (v := EuclideanSpace.single i₀ (1 : ℝ))
    (w := EuclideanSpace.single i₁ (1 : ℝ)) (by rw [PiLp.norm_single, PiLp.norm_single])
  obtain ⟨Q₂, hQ₂, hQ₂'⟩ := exists_reflection (v := EuclideanSpace.single i₂ (1 : ℝ))
    (w := -EuclideanSpace.single i₂ (1 : ℝ)) (norm_neg _).symm
  have hfix₁ : ∀ l : Fin d, l ≠ i₀ → l ≠ i₁ → ∀ r : ℝ,
      Q₁ (EuclideanSpace.single l r) = EuclideanSpace.single l r := fun l hl0 hl1 r ↦
    hQ₁' _ (by
      rw [inner_sub_right, inner_single_single_of_ne hl0, inner_single_single_of_ne hl1,
        sub_zero])
  have hfix₂ : ∀ l : Fin d, l ≠ i₂ → ∀ r : ℝ,
      Q₂ (EuclideanSpace.single l r) = EuclideanSpace.single l r := fun l hl r ↦
    hQ₂' _ (by rw [sub_neg_eq_add, inner_add_right, inner_single_single_of_ne hl, add_zero])
  have hQ₁₁ : Q₁ (EuclideanSpace.single i₁ (1 : ℝ)) = EuclideanSpace.single i₀ 1 := by
    have hsum := hQ₁' (EuclideanSpace.single i₀ (1 : ℝ) + EuclideanSpace.single i₁ 1) (by
      rw [inner_add_left, inner_sub_right, inner_sub_right, inner_single_single_of_ne h01,
        inner_single_single_of_ne h01.symm, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, PiLp.norm_single, PiLp.norm_single]
      ring)
    rw [map_add, hQ₁, add_comm (EuclideanSpace.single i₀ (1 : ℝ))] at hsum
    exact add_left_cancel hsum
  refine ⟨Q₁.trans Q₂, fun r ↦ ?_, fun r ↦ ?_, fun r ↦ ?_, fun l r hl0 hl1 hl2 ↦ ?_⟩
  · rw [LinearIsometryEquiv.trans_apply, single_eq_smul i₀ r, map_smul, map_smul, hQ₁,
      hfix₂ i₁ h12, ← single_eq_smul]
  · rw [LinearIsometryEquiv.trans_apply, single_eq_smul i₁ r, map_smul, map_smul, hQ₁₁,
      hfix₂ i₀ h02, ← single_eq_smul]
  · rw [LinearIsometryEquiv.trans_apply, single_eq_smul i₂ r, map_smul, map_smul,
      hfix₁ i₂ h02.symm h12.symm, hQ₂, smul_neg, ← single_eq_smul]
    exact (PiLp.single_neg 2 i₂).symm
  · rw [LinearIsometryEquiv.trans_apply,
      hfix₁ l (fun he ↦ hl0 (congrArg Fin.val he)) (fun he ↦ hl1 (congrArg Fin.val he)),
      hfix₂ l (fun he ↦ hl2 (congrArg Fin.val he))]

theorem image_crossPolytope_eq {k d : ℕ} (h : k + 3 ≤ d) (m : ℝ)
    (τ : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (h0 : ∀ r : ℝ, τ (EuclideanSpace.single ⟨0, by omega⟩ r) =
      EuclideanSpace.single ⟨1, by omega⟩ r)
    (h1 : ∀ r : ℝ, τ (EuclideanSpace.single ⟨1, by omega⟩ r) =
      EuclideanSpace.single ⟨0, by omega⟩ r)
    (hl : ∀ (l : Fin d) (r : ℝ), (l : ℕ) ≠ 0 → (l : ℕ) ≠ 1 → (l : ℕ) ≠ k + 2 →
      τ (EuclideanSpace.single l r) = EuclideanSpace.single l r) :
    τ '' crossPolytope (k + 2) d (by omega) m = crossPolytope (k + 2) d (by omega) m := by
  have key : ∀ (i : Fin (k + 2)) (r : ℝ),
      τ (EuclideanSpace.single (Fin.castLE (by omega) i) r) =
        EuclideanSpace.single (Fin.castLE (by omega) (Equiv.swap 0 1 i)) r := by
    intro i r
    by_cases hi0 : i = 0
    · subst hi0
      rw [Equiv.swap_apply_left]
      exact h0 r
    · by_cases hi1 : i = 1
      · subst hi1
        rw [Equiv.swap_apply_right]
        exact h1 r
      · rw [Equiv.swap_apply_of_ne_of_ne hi0 hi1]
        refine hl _ r (fun he ↦ hi0 (Fin.ext he)) (fun he ↦ hi1 (Fin.ext he)) (fun he ↦ ?_)
        have := i.isLt
        have : (i : ℕ) = k + 2 := he
        omega
  ext x
  constructor
  · rintro ⟨b, ⟨i, hb⟩, rfl⟩
    refine ⟨Equiv.swap 0 1 i, ?_⟩
    rcases hb with rfl | rfl
    · exact Or.inl (key i m)
    · exact Or.inr (key i (-m))
  · rintro ⟨i, hx | hx⟩
    · refine ⟨EuclideanSpace.single (Fin.castLE (by omega) (Equiv.swap 0 1 i)) m,
        ⟨Equiv.swap 0 1 i, Or.inl rfl⟩, ?_⟩
      rw [key, Equiv.swap_apply_self, hx]
    · refine ⟨EuclideanSpace.single (Fin.castLE (by omega) (Equiv.swap 0 1 i)) (-m),
        ⟨Equiv.swap 0 1 i, Or.inr rfl⟩, ?_⟩
      rw [key, Equiv.swap_apply_self, hx]

theorem distortion_swap_sites {k d : ℕ} (h : k + 3 ≤ d) (m s : ℝ) :
    distortion ((crossPolytope (k + 2) d (by omega) m \
        {EuclideanSpace.single (⟨1, by omega⟩ : Fin d) m}) ∪
        {EuclideanSpace.single (⟨1, by omega⟩ : Fin d) m -
          s • EuclideanSpace.single (⟨k + 2, by omega⟩ : Fin d) (1 : ℝ)}) =
      distortion ((crossPolytope (k + 2) d (by omega) m \
        {EuclideanSpace.single (⟨0, by omega⟩ : Fin d) m}) ∪
        {EuclideanSpace.single (⟨0, by omega⟩ : Fin d) m +
          s • EuclideanSpace.single (⟨k + 2, by omega⟩ : Fin d) (1 : ℝ)}) := by
  obtain ⟨τ, h0, h1, h2, hl⟩ := exists_swap_isometry h
  have := distortion_image_linearIsometryEquiv τ ((crossPolytope (k + 2) d (by omega) m \
    {EuclideanSpace.single (⟨1, by omega⟩ : Fin d) m}) ∪
    {EuclideanSpace.single (⟨1, by omega⟩ : Fin d) m -
      s • EuclideanSpace.single (⟨k + 2, by omega⟩ : Fin d) (1 : ℝ)})
  have hn : EuclideanSpace.single (⟨k + 2, by omega⟩ : Fin d) (-1 : ℝ) =
      -EuclideanSpace.single (⟨k + 2, by omega⟩ : Fin d) (1 : ℝ) := PiLp.single_neg 2 _
  rw [image_union, image_sdiff τ.injective, image_crossPolytope_eq h m τ h0 h1 hl,
    image_singleton, image_singleton, h1, map_sub, map_smul, h1, h2, hn, smul_neg,
    sub_neg_eq_add] at this
  exact this.symm

theorem crossPolytope_rest_nonempty {k d : ℕ} (h : k + 3 ≤ d) {m : ℝ} (hm : 0 < m) :
    (crossPolytope (k + 2) d (by omega) m \
      {EuclideanSpace.single ⟨0, by omega⟩ m,
        EuclideanSpace.single ⟨1, by omega⟩ m}).Nonempty := by
  refine ⟨EuclideanSpace.single ⟨0, by omega⟩ (-m), ⟨⟨0, Or.inr rfl⟩, ?_⟩⟩
  simp only [mem_insert_iff, mem_singleton_iff, not_or]
  exact ⟨single_ne_single_of_value_ne _ (by linarith : -m < m).ne,
    single_ne_single_of_ne (Fin.ne_of_val_ne (show (0 : ℕ) ≠ 1 by omega))
      (by linarith : -m < 0).ne⟩

theorem maxVoronoiAffine_rest_le {k d : ℕ} (h : k + 3 ≤ d) {m : ℝ} (hm : 0 < m)
    {x : EuclideanSpace ℝ (Fin d)} (h0 : 1 < x ⟨0, by omega⟩)
    (h1 : x ⟨0, by omega⟩ < x ⟨1, by omega⟩) (hj : ∀ j : Fin k, |x ⟨j + 2, by omega⟩| < 1) :
    maxVoronoiAffine x (crossPolytope (k + 2) d (by omega) m \
      {EuclideanSpace.single ⟨0, by omega⟩ m, EuclideanSpace.single ⟨1, by omega⟩ m}) ≤
      m * x ⟨0, by omega⟩ - m ^ 2 / 2 := by
  refine maxVoronoiAffine_le (crossPolytope_rest_nonempty h hm) ?_
  rintro b ⟨⟨i, hi⟩, hb⟩
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hb
  induction i using Fin.cases with
  | zero =>
    rcases hi with rfl | rfl
    · exact absurd rfl hb.1
    · rw [voronoiAffine_single]
      have e : x (Fin.castLE (by omega) (0 : Fin (k + 2))) = x ⟨0, by omega⟩ := rfl
      rw [e]
      nlinarith [mul_pos hm (by linarith : (0 : ℝ) < x ⟨0, by omega⟩)]
  | succ i =>
    induction i using Fin.cases with
    | zero =>
      rcases hi with rfl | rfl
      · exact absurd rfl hb.2
      · rw [voronoiAffine_single]
        have e : x (Fin.castLE (by omega) (Fin.succ (0 : Fin (k + 1)))) = x ⟨1, by omega⟩ := rfl
        rw [e]
        nlinarith [mul_pos hm (by linarith : (0 : ℝ) < x ⟨0, by omega⟩ + x ⟨1, by omega⟩)]
    | succ j =>
      have e : x (Fin.castLE (by omega) j.succ.succ) = x ⟨j + 2, by omega⟩ := rfl
      have hxj := abs_lt.1 (hj j)
      have hp := mul_pos hm (by linarith : (0 : ℝ) < x ⟨0, by omega⟩ - x ⟨j + 2, by omega⟩)
      have hq := mul_pos hm (by linarith : (0 : ℝ) < x ⟨0, by omega⟩ + x ⟨j + 2, by omega⟩)
      rcases hi with rfl | rfl
      · rw [voronoiAffine_single, e]
        nlinarith
      · rw [voronoiAffine_single, e]
        nlinarith

theorem maxVoronoiAffine_mixedDifference {k d : ℕ} (h : k + 3 ≤ d) {m : ℝ} (hm : 0 < m) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    maxVoronoiAffine x ((crossPolytope (k + 2) d (by omega) m \
        {EuclideanSpace.single ⟨0, by omega⟩ m, EuclideanSpace.single ⟨1, by omega⟩ m}) ∪
        {EuclideanSpace.single ⟨0, by omega⟩ m + s • EuclideanSpace.single ⟨k + 2, by omega⟩ 1,
          EuclideanSpace.single ⟨1, by omega⟩ m - s • EuclideanSpace.single ⟨k + 2, by omega⟩ 1}) -
      maxVoronoiAffine x ((crossPolytope (k + 2) d (by omega) m \
        {EuclideanSpace.single ⟨0, by omega⟩ m}) ∪
        {EuclideanSpace.single ⟨0, by omega⟩ m + s • EuclideanSpace.single ⟨k + 2, by omega⟩ 1}) -
      maxVoronoiAffine x ((crossPolytope (k + 2) d (by omega) m \
        {EuclideanSpace.single ⟨1, by omega⟩ m}) ∪
        {EuclideanSpace.single ⟨1, by omega⟩ m - s • EuclideanSpace.single ⟨k + 2, by omega⟩ 1}) +
      maxVoronoiAffine x (crossPolytope (k + 2) d (by omega) m) =
    mixedDifference (maxVoronoiAffine x (crossPolytope (k + 2) d (by omega) m \
        {EuclideanSpace.single ⟨0, by omega⟩ m, EuclideanSpace.single ⟨1, by omega⟩ m}))
      (m * x ⟨0, by omega⟩ - m ^ 2 / 2) (m * x ⟨1, by omega⟩ - m ^ 2 / 2)
      (s * x ⟨k + 2, by omega⟩ - s ^ 2 / 2) (-(s * x ⟨k + 2, by omega⟩) - s ^ 2 / 2) := by
  set A := crossPolytope (k + 2) d (by omega) m
  set p₁ := EuclideanSpace.single (⟨0, by omega⟩ : Fin d) m
  set p₂ := EuclideanSpace.single (⟨1, by omega⟩ : Fin d) m
  set e := EuclideanSpace.single (⟨k + 2, by omega⟩ : Fin d) (1 : ℝ)
  have hp₁ : p₁ ∈ A := ⟨0, Or.inl rfl⟩
  have hp₂ : p₂ ∈ A := ⟨1, Or.inl rfl⟩
  have h01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ :=
    Fin.ne_of_val_ne (show (0 : ℕ) ≠ 1 by omega)
  have h02 : (⟨0, by omega⟩ : Fin d) ≠ ⟨k + 2, by omega⟩ :=
    Fin.ne_of_val_ne (show (0 : ℕ) ≠ k + 2 by omega)
  have h12 : (⟨1, by omega⟩ : Fin d) ≠ ⟨k + 2, by omega⟩ :=
    Fin.ne_of_val_ne (show (1 : ℕ) ≠ k + 2 by omega)
  have hne : p₁ ≠ p₂ := single_ne_single_of_ne h01 hm.ne'
  have hA : A.Finite := crossPolytope_finite _ _ _ _
  have hA₀ : (A \ {p₁, p₂}).Finite := hA.sdiff
  have hA₀ne : (A \ {p₁, p₂}).Nonempty := crossPolytope_rest_nonempty h hm
  have eA : A = (A \ {p₁, p₂}) ∪ {p₁, p₂} :=
    (sdiff_union_of_subset (insert_subset_iff.2 ⟨hp₁, singleton_subset_iff.2 hp₂⟩)).symm
  have eA₁ : A \ {p₁} = (A \ {p₁, p₂}) ∪ {p₂} := by
    ext b
    simp only [Set.mem_sdiff, mem_union, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hb, hb1⟩
      by_cases hb2 : b = p₂
      · exact Or.inr hb2
      · exact Or.inl ⟨hb, fun h ↦ h.elim hb1 hb2⟩
    · rintro (⟨hb, hb12⟩ | rfl)
      · exact ⟨hb, fun h ↦ hb12 (Or.inl h)⟩
      · exact ⟨hp₂, hne.symm⟩
  have eA₂ : A \ {p₂} = (A \ {p₁, p₂}) ∪ {p₁} := by
    ext b
    simp only [Set.mem_sdiff, mem_union, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hb, hb2⟩
      by_cases hb1 : b = p₁
      · exact Or.inr hb1
      · exact Or.inl ⟨hb, fun h ↦ h.elim hb1 hb2⟩
    · rintro (⟨hb, hb12⟩ | rfl)
      · exact ⟨hb, fun h ↦ hb12 (Or.inr h)⟩
      · exact ⟨hp₁, hne⟩
  have hne₁ : (A \ {p₁}).Nonempty := eA₁ ▸ hA₀ne.mono subset_union_left
  have hne₂ : (A \ {p₂}).Nonempty := eA₂ ▸ hA₀ne.mono subset_union_left
  have hMA : maxVoronoiAffine x A = max (maxVoronoiAffine x (A \ {p₁, p₂}))
      (max (voronoiAffine x p₁) (voronoiAffine x p₂)) := by
    conv_lhs => rw [eA]
    rw [maxVoronoiAffine_union hA₀ (toFinite _) hA₀ne (insert_nonempty _ _),
      maxVoronoiAffine_pair]
  rw [maxVoronoiAffine_union hA₀ (toFinite _) hA₀ne (insert_nonempty _ _), maxVoronoiAffine_pair,
    maxVoronoiAffine_union hA.sdiff (finite_singleton _) hne₁ (singleton_nonempty _), eA₁,
    maxVoronoiAffine_union hA₀ (finite_singleton _) hA₀ne (singleton_nonempty _),
    maxVoronoiAffine_singleton, maxVoronoiAffine_singleton,
    maxVoronoiAffine_union hA.sdiff (finite_singleton _) hne₂ (singleton_nonempty _), eA₂,
    maxVoronoiAffine_union hA₀ (finite_singleton _) hA₀ne (singleton_nonempty _),
    maxVoronoiAffine_singleton, maxVoronoiAffine_singleton, hMA]
  have hq₁ : voronoiAffine x (p₁ + s • e) = (m * x ⟨0, by omega⟩ - m ^ 2 / 2) +
      (s * x ⟨k + 2, by omega⟩ - s ^ 2 / 2) := by
    rw [voronoiAffine_single_add_smul x h02]
    ring
  have hq₂ : voronoiAffine x (p₂ - s • e) = (m * x ⟨1, by omega⟩ - m ^ 2 / 2) +
      (-(s * x ⟨k + 2, by omega⟩) - s ^ 2 / 2) := by
    rw [sub_eq_add_neg, ← neg_smul, voronoiAffine_single_add_smul x h12]
    ring
  have hs₁ : voronoiAffine x p₁ = m * x ⟨0, by omega⟩ - m ^ 2 / 2 := voronoiAffine_single x _ m
  have hs₂ : voronoiAffine x p₂ = m * x ⟨1, by omega⟩ - m ^ 2 / 2 := voronoiAffine_single x _ m
  rw [max_assoc (maxVoronoiAffine x (A \ {p₁, p₂})) (voronoiAffine x p₂),
    max_comm (voronoiAffine x p₂),
    max_assoc (maxVoronoiAffine x (A \ {p₁, p₂})) (voronoiAffine x p₁), hq₁, hq₂, hs₁, hs₂]
  rfl

end B0071
