module

public import B0011.Filtration
public import OAI.Computability.VPVNP.CubeFilling

@[expose] public section

namespace B0011

open OAI.Computability.VPVNP.SpectralGeometry
open scoped unitInterval symmDiff

section Basis

variable {K E ι : Type*} [Field K] [AddCommGroup E] [Module K E]

noncomputable def basisSpan (b : Module.Basis ι K E) (A : Finset ι) : Submodule K E :=
  Submodule.span K (b '' A)

noncomputable def weightPoint (f : RealFiltration K E) (b : Module.Basis ι K E) : ι → I :=
  fun i => Set.projIcc 0 1 zero_le_one ((f.weight (b i)).untopD 0)

private theorem basisSpan_inf [DecidableEq ι] (b : Module.Basis ι K E) (A B : Finset ι) :
    basisSpan b A ⊓ basisSpan b B = basisSpan b (A ∩ B) := by
  ext v
  simp only [basisSpan, Submodule.mem_inf, b.mem_span_image, Finset.coe_inter,
    Set.subset_inter_iff]

private theorem finrank_basisSpan (b : Module.Basis ι K E) (A : Finset ι) :
    Module.finrank K (basisSpan b A) = A.card := by
  have h := finrank_span_eq_card (R := K)
    (b.linearIndependent.comp (Subtype.val : {x // x ∈ (A : Set ι)} → ι)
      Subtype.val_injective)
  rw [Set.range_comp, Subtype.range_coe] at h
  rw [basisSpan]
  exact h.trans (by simp)

private theorem coe_untopD_weight (f : RealFiltration K E) {v : E} (hv : v ≠ 0) :
    (((f.weight v).untopD 0 : ℝ) : WithTop ℝ) = f.weight v := by
  obtain ⟨w, hw⟩ := WithTop.ne_top_iff_exists.mp (f.weight_ne_top hv)
  rw [← hw, WithTop.untopD_coe]

private theorem untopD_weight_mem {f : RealFiltration K E}
    (hf : f.WeightsInUnitInterval) {v : E} (hv : v ≠ 0) :
    (f.weight v).untopD 0 ∈ Set.Icc (0 : ℝ) 1 := by
  have h := hf v hv
  rw [← coe_untopD_weight f hv] at h
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

theorem coe_weightPoint {f : RealFiltration K E}
    (hf : f.WeightsInUnitInterval) (b : Module.Basis ι K E)
    (i : ι) : (weightPoint f b i : ℝ) = (f.weight (b i)).untopD 0 := by
  change ((Set.projIcc 0 1 zero_le_one ((f.weight (b i)).untopD 0) : I) : ℝ) = _
  rw [Set.projIcc_of_mem _ (untopD_weight_mem hf (b.ne_zero i))]

theorem basisSpan_weightPoint [Fintype ι] {f : RealFiltration K E}
    (hf : f.WeightsInUnitInterval) {b : Module.Basis ι K E}
    (hb : IsAdaptedBasis f b) (t : ℝ) :
    basisSpan b (Finset.univ.filter fun i => t ≤ (weightPoint f b i : ℝ)) = f.level t := by
  rw [level_eq_span_of_isAdaptedBasis hb t, basisSpan]
  congr 2
  ext i
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
    coe_weightPoint hf b i]
  have h := coe_untopD_weight f (b.ne_zero i)
  constructor
  · intro h'
    rw [← h]
    exact WithTop.coe_le_coe.mpr h'
  · intro h'
    rw [← h] at h'
    exact WithTop.coe_le_coe.mp h'

end Basis

theorem subspaceDistance_basisSpan {n : ℕ} {ι : Type*} [DecidableEq ι]
    (b : Module.Basis ι (ZMod 2) (Fin n → ZMod 2))
    (A B : Finset ι) : subspaceDistance (basisSpan b A) (basisSpan b B) = (A ∆ B).card := by
  have h1 := Finset.card_union_add_card_inter A B
  have h2 : (A ∩ B).card ≤ (A ∪ B).card := Finset.card_le_card Finset.inter_subset_union
  have h3 : A ∆ B = (A ∪ B) \ (A ∩ B) := symmDiff_eq_sup_sdiff_inf A B
  rw [subspaceDistance, basisSpan_inf, finrank_basisSpan, finrank_basisSpan, finrank_basisSpan, h3,
    Finset.card_sdiff_of_subset Finset.inter_subset_union]
  omega

section Chain

variable {X : Type*} [MetricSpace X] (hX : HasCATZeroSegments X)

noncomputable def chainPoint (ℓ : ℝ → X) (S : Finset ℝ) : X :=
  if h : S.Nonempty then
    catPoint hX
      (chainPoint (fun u => ℓ (S.min' h + u * (1 - S.min' h)))
        ((S.erase (S.min' h)).image fun v => (v - S.min' h) / (1 - S.min' h)))
      (ℓ (S.min' h)) (Set.projIcc 0 1 zero_le_one (S.min' h))
  else ℓ 1
termination_by S.card
decreasing_by
  exact Finset.card_image_le.trans_lt (Finset.card_erase_lt_of_mem (S.min'_mem h))

private theorem coe_cubeCorner {m : ℕ} (A : Finset (Fin m)) (i : Fin m) :
    ((cubeCorner A i : I) : ℝ) = if i ∈ A then 1 else 0 := by
  unfold cubeCorner
  split_ifs <;> rfl

theorem fillCube_eq_chainPoint {m : ℕ} {scale : ℝ} (F : Finset (Fin m) → X)
    (hF : ∀ A B, dist (F A) (F B) ^ 2 = scale ^ 2 * (A ∆ B).card) (S : Finset ℝ)
    (x : Fin m → I) (ℓ : ℝ → X) (hS : ∀ v ∈ S, v ∈ Set.Ioo (0 : ℝ) 1)
    (hx : ∀ i, (x i : ℝ) ∈ Set.Ioo (0 : ℝ) 1 → (x i : ℝ) ∈ S)
    (hℓ : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ℓ t = F (Finset.univ.filter fun i => t ≤ (x i : ℝ))) :
    fillCube hX F x = chainPoint hX ℓ S := by
  rw [chainPoint]
  split_ifs with h
  · set τ := S.min' h
    have hτS : τ ∈ S := S.min'_mem h
    have hτ0 : 0 < τ := (hS τ hτS).1
    have hτ1 : τ < 1 := (hS τ hτS).2
    have hτle : ∀ v ∈ S, τ ≤ v := fun v hv => S.min'_le v hv
    have hpos : 0 < 1 - τ := by linarith
    let y : Fin m → I := fun i => Set.projIcc 0 1 zero_le_one (((x i : ℝ) - τ) / (1 - τ))
    let A : Finset (Fin m) := Finset.univ.filter fun i => τ ≤ (x i : ℝ)
    have hy_ge : ∀ i, τ ≤ (x i : ℝ) → (y i : ℝ) = ((x i : ℝ) - τ) / (1 - τ) := by
      intro i hi
      have hmem : ((x i : ℝ) - τ) / (1 - τ) ∈ Set.Icc (0 : ℝ) 1 := by
        constructor
        · exact div_nonneg (by linarith) hpos.le
        · rw [div_le_one hpos]
          linarith [(x i).2.2]
      change ((Set.projIcc 0 1 zero_le_one (((x i : ℝ) - τ) / (1 - τ)) : I) : ℝ) = _
      rw [Set.projIcc_of_mem _ hmem]
    have hy_lt : ∀ i, (x i : ℝ) < τ → (x i : ℝ) = 0 ∧ (y i : ℝ) = 0 := by
      intro i hi
      have hx0 : (x i : ℝ) = 0 := by
        by_contra hne
        have hmem := hx i ⟨lt_of_le_of_ne (x i).2.1 (Ne.symm hne), by linarith⟩
        linarith [hτle _ hmem]
      refine ⟨hx0, ?_⟩
      have hle : ((x i : ℝ) - τ) / (1 - τ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le
      change ((Set.projIcc 0 1 zero_le_one (((x i : ℝ) - τ) / (1 - τ)) : I) : ℝ) = _
      rw [Set.projIcc_of_le_left _ hle]
    have hτc : ((Set.projIcc 0 1 zero_le_one τ : I) : ℝ) = τ := by
      rw [Set.projIcc_of_mem _ ⟨hτ0.le, hτ1.le⟩]
    have hxy : x = fun i =>
        Set.Icc.convexComb (y i) (cubeCorner A i) (Set.projIcc 0 1 zero_le_one τ) := by
      funext i
      apply Subtype.ext
      rw [Set.Icc.coe_convexComb, hτc, coe_cubeCorner]
      by_cases hi : τ ≤ (x i : ℝ)
      · have hiA : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        have hc : (1 - τ) * (((x i : ℝ) - τ) / (1 - τ)) = (x i : ℝ) - τ := by
          field_simp
        rw [ite_eq_left hiA, hy_ge i hi, hc]
        ring
      · have hiA : i ∉ A := fun h' => hi (Finset.mem_filter.mp h').2
        obtain ⟨h0, h0'⟩ := hy_lt i (lt_of_not_ge hi)
        rw [ite_eq_right hiA, h0', h0]
        ring
    have hS' : ∀ v ∈ (S.erase τ).image (fun v => (v - τ) / (1 - τ)),
        v ∈ Set.Ioo (0 : ℝ) 1 := by
      intro v hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨hwτ, hwS⟩ := Finset.mem_erase.mp hw
      have hw1 : τ < w := lt_of_le_of_ne (hτle w hwS) (Ne.symm hwτ)
      have hw2 : w < 1 := (hS w hwS).2
      constructor
      · exact div_pos (by linarith) hpos
      · rw [div_lt_one hpos]
        linarith
    have hy' : ∀ i, (y i : ℝ) ∈ Set.Ioo (0 : ℝ) 1 →
        (y i : ℝ) ∈ (S.erase τ).image (fun v => (v - τ) / (1 - τ)) := by
      intro i hi
      by_cases hxi : τ ≤ (x i : ℝ)
      · rw [hy_ge i hxi] at hi ⊢
        have hxτ : τ < (x i : ℝ) := by
          rcases hxi.lt_or_eq with h' | h'
          · exact h'
          · rw [← h', sub_self, zero_div] at hi
            exact absurd hi.1 (lt_irrefl 0)
        have hx1 : (x i : ℝ) < 1 := by
          have h' := hi.2
          rw [div_lt_one hpos] at h'
          linarith
        have hxS : (x i : ℝ) ∈ S := hx i ⟨hτ0.trans hxτ, hx1⟩
        exact Finset.mem_image.mpr ⟨x i, Finset.mem_erase.mpr ⟨hxτ.ne', hxS⟩, rfl⟩
      · obtain ⟨_, h0'⟩ := hy_lt i (lt_of_not_ge hxi)
        rw [h0'] at hi
        exact absurd hi.1 (lt_irrefl 0)
    have hℓ' : ∀ u ∈ Set.Ioc (0 : ℝ) 1, ℓ (τ + u * (1 - τ)) =
        F (Finset.univ.filter fun i => u ≤ (y i : ℝ)) := by
      intro u hu
      have hu1 : 0 < u * (1 - τ) := mul_pos hu.1 hpos
      have hu2 : u * (1 - τ) ≤ 1 * (1 - τ) := mul_le_mul_of_nonneg_right hu.2 hpos.le
      have hρ : τ + u * (1 - τ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      rw [hℓ _ hρ]
      congr 1
      apply Finset.filter_congr
      intro i _
      by_cases hxi : τ ≤ (x i : ℝ)
      · rw [hy_ge i hxi, le_div_iff₀ hpos]
        constructor <;> intro h' <;> linarith
      · obtain ⟨h0, h0'⟩ := hy_lt i (lt_of_not_ge hxi)
        rw [h0, h0']
        constructor <;> intro h' <;> linarith [hu.1]
    have hℓτ : ℓ τ = F A := hℓ τ ⟨hτ0, hτ1.le⟩
    rw [hxy, fillCube_segment hX F hF y (cubeCorner A), fillCube_corner, hℓτ,
      fillCube_eq_chainPoint F hF _ y _ hS' hy' hℓ']
  · have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have hxc : x = cubeCorner (Finset.univ.filter fun i => (1 : ℝ) ≤ (x i : ℝ)) := by
      funext i
      apply Subtype.ext
      rw [coe_cubeCorner]
      by_cases hi : (1 : ℝ) ≤ (x i : ℝ)
      · have hiA : i ∈ Finset.univ.filter fun i => (1 : ℝ) ≤ (x i : ℝ) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        rw [ite_eq_left hiA]
        linarith [(x i).2.2]
      · have hiA : i ∉ Finset.univ.filter fun i => (1 : ℝ) ≤ (x i : ℝ) :=
          fun h' => hi (Finset.mem_filter.mp h').2
        rw [ite_eq_right hiA]
        by_contra hne
        have hmem := hx i ⟨lt_of_le_of_ne (x i).2.1 (Ne.symm hne), lt_of_not_ge hi⟩
        rw [hS0] at hmem
        exact Finset.notMem_empty _ hmem
    rw [hxc, fillCube_corner, hℓ 1 ⟨one_pos, le_rfl⟩]
termination_by S.card
decreasing_by
  exact Finset.card_image_le.trans_lt (Finset.card_erase_lt_of_mem (S.min'_mem h))

end Chain

section Filling

variable {n : ℕ} {X : Type*} [MetricSpace X] (hX : HasCATZeroSegments X)
  (P : Submodule (ZMod 2) (Fin n → ZMod 2) → X)

noncomputable def fillPoint (f : RealFiltration (ZMod 2) (Fin n → ZMod 2))
    (b : Module.Basis (Fin n) (ZMod 2) (Fin n → ZMod 2)) : X :=
  fillCube hX (fun A => P (basisSpan b A)) (weightPoint f b)

variable {s : ℝ} (hP : ∀ U V, dist (P U) (P V) ^ 2 = s ^ 2 * (subspaceDistance U V : ℝ))
include hP

private theorem dist_basisSpan_sq (b : Module.Basis (Fin n) (ZMod 2) (Fin n → ZMod 2))
    (A B : Finset (Fin n)) :
    dist (P (basisSpan b A)) (P (basisSpan b B)) ^ 2 = s ^ 2 * ((A ∆ B).card : ℝ) := by
  rw [hP, subspaceDistance_basisSpan]

theorem fillPoint_eq_chain {f : RealFiltration (ZMod 2) (Fin n → ZMod 2)}
    (hf : f.WeightsInUnitInterval)
    {b : Module.Basis (Fin n) (ZMod 2) (Fin n → ZMod 2)} (hb : IsAdaptedBasis f b)
    (S : Finset ℝ) (hS : ∀ v ∈ S, v ∈ Set.Ioo (0 : ℝ) 1)
    (hval : ∀ i, (f.weight (b i)).untopD 0 ∈ Set.Ioo (0 : ℝ) 1 →
      (f.weight (b i)).untopD 0 ∈ S) :
    fillPoint hX P f b = chainPoint hX (fun t => P (f.level t)) S := by
  unfold fillPoint
  apply fillCube_eq_chainPoint hX _ (dist_basisSpan_sq P hP b) S _ _ hS
  · intro i hi
    rw [coe_weightPoint hf b i] at hi ⊢
    exact hval i hi
  · intro t _
    rw [basisSpan_weightPoint hf hb t]

theorem fillPoint_indep {f : RealFiltration (ZMod 2) (Fin n → ZMod 2)}
    (hf : f.WeightsInUnitInterval)
    {b b' : Module.Basis (Fin n) (ZMod 2) (Fin n → ZMod 2)} (hb : IsAdaptedBasis f b)
    (hb' : IsAdaptedBasis f b') : fillPoint hX P f b = fillPoint hX P f b' := by
  let S : Finset ℝ := ((Finset.univ.image fun i => (f.weight (b i)).untopD 0) ∪
    (Finset.univ.image fun i => (f.weight (b' i)).untopD 0)).filter fun v => 0 < v ∧ v < 1
  have hS : ∀ v ∈ S, v ∈ Set.Ioo (0 : ℝ) 1 := fun v hv => (Finset.mem_filter.mp hv).2
  rw [fillPoint_eq_chain hX P hP hf hb S hS, fillPoint_eq_chain hX P hP hf hb' S hS]
  · intro i hi
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)), hi⟩
  · intro i hi
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)), hi⟩

theorem dist_fillPoint (hs : 0 ≤ s) {f g : RealFiltration (ZMod 2) (Fin n → ZMod 2)}
    (hf : f.WeightsInUnitInterval) (hg : g.WeightsInUnitInterval)
    (b : Module.Basis (Fin n) (ZMod 2) (Fin n → ZMod 2)) :
    dist (fillPoint hX P f b) (fillPoint hX P g b) = s * apartmentDist f g b := by
  have h := fillCube_dist_sq hX (fun A => P (basisSpan b A)) (dist_basisSpan_sq P hP b)
    (weightPoint f b) (weightPoint g b)
  rw [apartmentDist, ← Real.sqrt_sq hs, ← Real.sqrt_mul (sq_nonneg s),
    ← Real.sqrt_sq (dist_nonneg (x := fillPoint hX P f b) (y := fillPoint hX P g b))]
  congr 1
  rw [fillPoint, fillPoint, h, cubeSquaredDistance]
  simp only [coe_weightPoint hf b, coe_weightPoint hg b]

include hX in
theorem apartmentDist_indep (hs : 0 < s) {f g : RealFiltration (ZMod 2) (Fin n → ZMod 2)}
    (hf : f.WeightsInUnitInterval) (hg : g.WeightsInUnitInterval)
    {b b' : Module.Basis (Fin n) (ZMod 2) (Fin n → ZMod 2)} (hfb : IsAdaptedBasis f b)
    (hgb : IsAdaptedBasis g b) (hfb' : IsAdaptedBasis f b') (hgb' : IsAdaptedBasis g b') :
    apartmentDist f g b = apartmentDist f g b' := by
  have h1 := dist_fillPoint hX P hP hs.le hf hg b
  have h2 := dist_fillPoint hX P hP hs.le hf hg b'
  rw [fillPoint_indep hX P hP hf hfb hfb', fillPoint_indep hX P hP hg hgb hgb', h2] at h1
  exact (mul_left_cancel₀ hs.ne' h1).symm

include hX in
theorem buildingDist_eq_apartmentDist (hs : 0 < s)
    {f g : RealFiltration (ZMod 2) (Fin n → ZMod 2)}
    (hf : f.WeightsInUnitInterval) (hg : g.WeightsInUnitInterval)
    {b : Module.Basis (Fin n) (ZMod 2) (Fin n → ZMod 2)} (hfb : IsAdaptedBasis f b)
    (hgb : IsAdaptedBasis g b) : buildingDist f g = apartmentDist f g b := by
  have hset : {r : ℝ | ∃ b' : Module.Basis (Fin n) (ZMod 2) (Fin n → ZMod 2),
      IsAdaptedBasis f b' ∧ IsAdaptedBasis g b' ∧ apartmentDist f g b' = r} =
      {apartmentDist f g b} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨b', hfb', hgb', rfl⟩
      exact apartmentDist_indep hX P hP hs hf hg hfb' hgb' hfb hgb
    · rintro rfl
      exact ⟨b, hfb, hgb, rfl⟩
  rw [buildingDist, hset, csInf_singleton]

end Filling

end B0011
