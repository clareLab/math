module

public import B0207.Block.Space
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.LinearAlgebra.LinearPMap

@[expose] public section

namespace B0207

noncomputable section

open Set
open scoped RealInnerProductSpace

abbrev WeightedPoints : Type := List ((ℝ × ℝ × ℝ) × EuclideanSpace ℝ (Fin 2))

def blockSynthesis (K : ℕ) (w : WeightedPoints) : BlockHilbert K :=
  (w.map fun q => ∑ i, q.2 i • blockVector K q.1 i).sum

def listLOneNorm (w : WeightedPoints) : ℝ :=
  (w.map fun q => ‖q.2‖).sum

def decompositionCost {K : ℕ} (h : BlockHilbert K) (w : WeightedPoints) : ℝ :=
  Real.sqrt (‖h‖ ^ 2 + listLOneNorm w ^ 2)

def pairingVector (K : ℕ) (D : ℝ) (a : BlockHilbert K) (x : ℝ × ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i => ⟪a, blockVector K x i⟫ / D

theorem norm_pairingVector_sq (K : ℕ) (D : ℝ) (a : BlockHilbert K) (x : ℝ × ℝ × ℝ) :
    ‖pairingVector K D a x‖ ^ 2 = ∑ i : Fin 2, (⟪a, blockVector K x i⟫ / D) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

theorem isNormingFunctional_iff (K : ℕ) (D : ℝ) (a : BlockHilbert K) :
    IsNormingFunctional K D a ↔ ∀ y, ‖a‖ ^ 2 + ‖pairingVector K D a y‖ ^ 2 ≤ 1 := by
  simp only [norm_pairingVector_sq]
  rfl

theorem listLOneNorm_nonneg (w : WeightedPoints) : 0 ≤ listLOneNorm w :=
  List.sum_nonneg fun _ hx => by
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx
    exact norm_nonneg _

@[simp]
theorem blockSynthesis_nil (K : ℕ) : blockSynthesis K [] = 0 := rfl

@[simp]
theorem listLOneNorm_nil : listLOneNorm [] = 0 := rfl

theorem blockSynthesis_append (K : ℕ) (w w' : WeightedPoints) :
    blockSynthesis K (w ++ w') = blockSynthesis K w + blockSynthesis K w' := by
  simp [blockSynthesis]

theorem listLOneNorm_append (w w' : WeightedPoints) :
    listLOneNorm (w ++ w') = listLOneNorm w + listLOneNorm w' := by
  simp [listLOneNorm]

def smulPoints (c : ℝ) (w : WeightedPoints) : WeightedPoints :=
  w.map fun q => (q.1, c • q.2)

theorem blockSynthesis_smulPoints (K : ℕ) (c : ℝ) (w : WeightedPoints) :
    blockSynthesis K (smulPoints c w) = c • blockSynthesis K w := by
  induction w with
  | nil => simp [smulPoints]
  | cons q w ih =>
    simp only [smulPoints, blockSynthesis, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, smul_add, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PiLp.smul_apply, smul_eq_mul, mul_smul]

theorem listLOneNorm_smulPoints (c : ℝ) (w : WeightedPoints) :
    listLOneNorm (smulPoints c w) = |c| * listLOneNorm w := by
  induction w with
  | nil => simp [smulPoints]
  | cons q w ih =>
    simp only [smulPoints, listLOneNorm, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, norm_smul, Real.norm_eq_abs, mul_add]

theorem inner_smul_blockSynthesis (K : ℕ) (D : ℝ) (a : BlockHilbert K) (w : WeightedPoints) :
    ⟪a, D⁻¹ • blockSynthesis K w⟫ =
      (w.map fun q => ⟪pairingVector K D a q.1, q.2⟫).sum := by
  induction w with
  | nil => simp
  | cons q w ih =>
    simp only [blockSynthesis, List.map_cons, List.sum_cons] at ih ⊢
    rw [smul_add, inner_add_right, ih]
    congr 1
    rw [inner_smul_right, inner_sum, PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_right]
    simp only [pairingVector, PiLp.toLp_apply, Real.inner_apply]
    ring

theorem mul_add_mul_le_sqrt (x y a b : ℝ) :
    x * a + y * b ≤ Real.sqrt (x ^ 2 + y ^ 2) * Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [sq_nonneg (x * b - y * a)]

theorem sqrt_add_sq_le (a₁ b₁ a₂ b₂ : ℝ) :
    Real.sqrt ((a₁ + a₂) ^ 2 + (b₁ + b₂) ^ 2) ≤
      Real.sqrt (a₁ ^ 2 + b₁ ^ 2) + Real.sqrt (a₂ ^ 2 + b₂ ^ 2) := by
  have h := mul_add_mul_le_sqrt a₁ b₁ a₂ b₂
  have s1 := Real.sq_sqrt (show 0 ≤ a₁ ^ 2 + b₁ ^ 2 by positivity)
  have s2 := Real.sq_sqrt (show 0 ≤ a₂ ^ 2 + b₂ ^ 2 by positivity)
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith

theorem inner_le_decompositionCost {K : ℕ} {D : ℝ} {a : BlockHilbert K}
    (ha : IsNormingFunctional K D a) (h : BlockHilbert K) (w : WeightedPoints) :
    ⟪a, h + D⁻¹ • blockSynthesis K w⟫ ≤ decompositionCost h w := by
  rw [isNormingFunctional_iff] at ha
  set s := Real.sqrt (1 - ‖a‖ ^ 2)
  have ha1 : ‖a‖ ^ 2 ≤ 1 := by
    have := ha 0
    nlinarith [sq_nonneg ‖pairingVector K D a 0‖]
  have hF : ∀ y, ‖pairingVector K D a y‖ ≤ s := fun y =>
    Real.le_sqrt_of_sq_le (by linarith [ha y])
  have hpair : (w.map fun q => ⟪pairingVector K D a q.1, q.2⟫).sum ≤ s * listLOneNorm w := by
    induction w with
    | nil => simp
    | cons q w ih =>
      simp only [listLOneNorm, List.map_cons, List.sum_cons] at ih ⊢
      rw [mul_add]
      refine add_le_add ?_ ih
      exact (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hF q.1) (norm_nonneg _))
  rw [inner_add_right, inner_smul_blockSynthesis]
  have hs2 : s ^ 2 = 1 - ‖a‖ ^ 2 := Real.sq_sqrt (by linarith)
  calc ⟪a, h⟫ + (w.map fun q => ⟪pairingVector K D a q.1, q.2⟫).sum
      ≤ ‖a‖ * ‖h‖ + s * listLOneNorm w := add_le_add (real_inner_le_norm a h) hpair
    _ ≤ Real.sqrt (‖a‖ ^ 2 + s ^ 2) * Real.sqrt (‖h‖ ^ 2 + listLOneNorm w ^ 2) :=
        mul_add_mul_le_sqrt _ _ _ _
    _ = decompositionCost h w := by
        rw [hs2, add_sub_cancel, Real.sqrt_one, one_mul]
        rfl

theorem blockNorm_le_decompositionCost {K : ℕ} {D : ℝ} (h : BlockHilbert K)
    (w : WeightedPoints) : blockNorm K D (h + D⁻¹ • blockSynthesis K w) ≤
      decompositionCost h w :=
  blockNorm_le fun _ ha => inner_le_decompositionCost ha h w

def primalNorm (K : ℕ) (D : ℝ) (u : BlockHilbert K) : ℝ :=
  sInf {c | ∃ h w, u = h + D⁻¹ • blockSynthesis K w ∧ decompositionCost h w = c}

theorem primalNorm_set_nonempty (K : ℕ) (D : ℝ) (u : BlockHilbert K) :
    {c | ∃ h w, u = h + D⁻¹ • blockSynthesis K w ∧ decompositionCost h w = c}.Nonempty :=
  ⟨_, u, [], by simp, rfl⟩

theorem primalNorm_set_bddBelow (K : ℕ) (D : ℝ) (u : BlockHilbert K) :
    BddBelow {c | ∃ h w, u = h + D⁻¹ • blockSynthesis K w ∧ decompositionCost h w = c} :=
  ⟨0, by rintro _ ⟨h, w, -, rfl⟩; exact Real.sqrt_nonneg _⟩

theorem primalNorm_le {K : ℕ} {D : ℝ} {u h : BlockHilbert K} {w : WeightedPoints}
    (hu : u = h + D⁻¹ • blockSynthesis K w) : primalNorm K D u ≤ decompositionCost h w :=
  csInf_le (primalNorm_set_bddBelow K D u) ⟨h, w, hu, rfl⟩

theorem exists_decomposition_lt {K : ℕ} {D : ℝ} (u : BlockHilbert K) {ε : ℝ} (hε : 0 < ε) :
    ∃ h w, u = h + D⁻¹ • blockSynthesis K w ∧ decompositionCost h w < primalNorm K D u + ε := by
  obtain ⟨_, ⟨h, w, hu, rfl⟩, hlt⟩ :=
    exists_lt_of_csInf_lt (primalNorm_set_nonempty K D u) (lt_add_of_pos_right _ hε)
  exact ⟨h, w, hu, hlt⟩

theorem primalNorm_nonneg (K : ℕ) (D : ℝ) (u : BlockHilbert K) : 0 ≤ primalNorm K D u :=
  le_csInf (primalNorm_set_nonempty K D u) (by rintro _ ⟨h, w, -, rfl⟩; exact Real.sqrt_nonneg _)

theorem primalNorm_le_norm (K : ℕ) (D : ℝ) (u : BlockHilbert K) : primalNorm K D u ≤ ‖u‖ := by
  refine (primalNorm_le (h := u) (w := []) (by simp)).trans_eq ?_
  simp [decompositionCost, Real.sqrt_sq (norm_nonneg u)]

theorem primalNorm_add_le (K : ℕ) (D : ℝ) (u v : BlockHilbert K) :
    primalNorm K D (u + v) ≤ primalNorm K D u + primalNorm K D v := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨h₁, w₁, hu, c₁⟩ := exists_decomposition_lt (D := D) u (half_pos hε)
  obtain ⟨h₂, w₂, hv, c₂⟩ := exists_decomposition_lt (D := D) v (half_pos hε)
  have hsum : u + v = (h₁ + h₂) + D⁻¹ • blockSynthesis K (w₁ ++ w₂) := by
    rw [hu, hv, blockSynthesis_append, smul_add]
    abel
  have hcost : decompositionCost (h₁ + h₂) (w₁ ++ w₂) ≤
      decompositionCost h₁ w₁ + decompositionCost h₂ w₂ := by
    unfold decompositionCost
    rw [listLOneNorm_append]
    refine (Real.sqrt_le_sqrt ?_).trans (sqrt_add_sq_le _ _ _ _)
    have := norm_add_le h₁ h₂
    have := listLOneNorm_nonneg w₁
    have := listLOneNorm_nonneg w₂
    nlinarith [norm_nonneg (h₁ + h₂)]
  linarith [primalNorm_le hsum]

theorem primalNorm_smul_le (K : ℕ) (D c : ℝ) (u : BlockHilbert K) :
    primalNorm K D (c • u) ≤ |c| * primalNorm K D u := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨h, w, hu, hc⟩ := exists_decomposition_lt (D := D) u
    (show 0 < ε / (|c| + 1) by positivity)
  have hdec : c • u = c • h + D⁻¹ • blockSynthesis K (smulPoints c w) := by
    rw [hu, blockSynthesis_smulPoints, smul_add, smul_comm]
  have hcost : decompositionCost (c • h) (smulPoints c w) = |c| * decompositionCost h w := by
    unfold decompositionCost
    rw [listLOneNorm_smulPoints, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, ← mul_add,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _)]
  have h1 := primalNorm_le hdec
  rw [hcost] at h1
  have h2 : |c| * decompositionCost h w ≤ |c| * (primalNorm K D u + ε / (|c| + 1)) :=
    mul_le_mul_of_nonneg_left hc.le (abs_nonneg c)
  have h3 : |c| * (ε / (|c| + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [abs_nonneg c]
  nlinarith

theorem primalNorm_smul (K : ℕ) (D c : ℝ) (u : BlockHilbert K) :
    primalNorm K D (c • u) = |c| * primalNorm K D u := by
  refine le_antisymm (primalNorm_smul_le K D c u) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simp [primalNorm_nonneg]
  · have h := primalNorm_smul_le K D c⁻¹ (c • u)
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul, abs_inv] at h
    rwa [le_inv_mul_iff₀ (abs_pos.mpr hc)] at h

theorem primalNorm_zero (K : ℕ) (D : ℝ) : primalNorm K D 0 = 0 :=
  le_antisymm ((primalNorm_le_norm K D 0).trans_eq norm_zero) (primalNorm_nonneg K D 0)

theorem exists_linear_le_primalNorm (K : ℕ) (D : ℝ) (u : BlockHilbert K) :
    ∃ g : BlockHilbert K →ₗ[ℝ] ℝ, g u = primalNorm K D u ∧ ∀ v, g v ≤ primalNorm K D v := by
  let f := LinearPMap.mkSpanSingleton' (σ := RingHom.id ℝ) u (primalNorm K D u)
    fun c hcu => by
      rcases eq_or_ne c 0 with rfl | hc
      · simp
      · rw [smul_eq_zero_iff_right hc] at hcu
        rw [hcu, primalNorm_zero, smul_zero]
  obtain ⟨g, hgf, hgp⟩ := exists_extension_of_le_sublinear f (primalNorm K D)
    (fun c hc x => by rw [primalNorm_smul, abs_of_pos hc]) (primalNorm_add_le K D) (by
      rintro ⟨x, hx⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [LinearPMap.mkSpanSingleton'_apply]
      simp only [RingHom.id_apply, smul_eq_mul]
      rcases le_or_gt 0 c with hc | hc
      · rw [primalNorm_smul, abs_of_nonneg hc]
      · exact (mul_nonpos_of_nonpos_of_nonneg hc.le (primalNorm_nonneg K D u)).trans
          (primalNorm_nonneg K D _))
  refine ⟨g, ?_, hgp⟩
  have := hgf ⟨u, Submodule.mem_span_singleton_self u⟩
  rw [this]
  exact LinearPMap.mkSpanSingleton'_apply_self _ _ _ _

theorem primalNorm_le_blockNorm (K : ℕ) (D : ℝ) (u : BlockHilbert K) :
    primalNorm K D u ≤ blockNorm K D u := by
  obtain ⟨g, hgu, hgp⟩ := exists_linear_le_primalNorm K D u
  have hbound : ∀ v, ‖g v‖ ≤ 1 * ‖v‖ := by
    intro v
    rw [one_mul, Real.norm_eq_abs, abs_le]
    have h1 := hgp (-v)
    have h2 : primalNorm K D (-v) = primalNorm K D v := by
      rw [show -v = (-1 : ℝ) • v by simp, primalNorm_smul, abs_neg, abs_one, one_mul]
    rw [map_neg, h2] at h1
    have h3 := primalNorm_le_norm K D v
    exact ⟨by linarith, (hgp v).trans h3⟩
  set a := (InnerProductSpace.toDual ℝ (BlockHilbert K)).symm (g.mkContinuous 1 hbound)
  have hav : ∀ v, ⟪a, v⟫ = g v := fun v => by
    rw [InnerProductSpace.toDual_symm_apply, LinearMap.mkContinuous_apply]
  have ha : IsNormingFunctional K D a := by
    rw [isNormingFunctional_iff]
    intro y
    have hv := hgp (a + D⁻¹ • blockSynthesis K [(y, pairingVector K D a y)])
    rw [← hav, inner_add_right, inner_smul_blockSynthesis, real_inner_self_eq_norm_sq] at hv
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hv
    rw [real_inner_self_eq_norm_sq] at hv
    have hc := primalNorm_le (K := K) (D := D)
      (u := a + D⁻¹ • blockSynthesis K [(y, pairingVector K D a y)])
      (h := a) (w := [(y, pairingVector K D a y)]) rfl
    have hcost : decompositionCost a [(y, pairingVector K D a y)] =
        Real.sqrt (‖a‖ ^ 2 + ‖pairingVector K D a y‖ ^ 2) := by
      simp [decompositionCost, listLOneNorm]
    rw [hcost] at hc
    have hT := hv.trans hc
    have hT0 : 0 ≤ ‖a‖ ^ 2 + ‖pairingVector K D a y‖ ^ 2 := by positivity
    have hsq := Real.mul_self_sqrt hT0
    have hs0 := Real.sqrt_nonneg (‖a‖ ^ 2 + ‖pairingVector K D a y‖ ^ 2)
    by_contra hlt
    push Not at hlt
    have hs := Real.sqrt_lt_sqrt (by norm_num) hlt
    rw [Real.sqrt_one] at hs
    nlinarith
  calc primalNorm K D u = g u := hgu.symm
    _ = ⟪a, u⟫ := (hav u).symm
    _ ≤ blockNorm K D u := inner_le_blockNorm ha u

theorem blockNorm_eq_primalNorm (K : ℕ) (D : ℝ) (u : BlockHilbert K) :
    blockNorm K D u = primalNorm K D u := by
  refine le_antisymm ?_ (primalNorm_le_blockNorm K D u)
  refine le_csInf (primalNorm_set_nonempty K D u) ?_
  rintro _ ⟨h, w, rfl, rfl⟩
  exact blockNorm_le_decompositionCost h w

theorem exists_decomposition_blockNorm_lt {K : ℕ} {D : ℝ} (u : BlockHilbert K) {ε : ℝ}
    (hε : 0 < ε) : ∃ h w, u = h + D⁻¹ • blockSynthesis K w ∧
      decompositionCost h w < blockNorm K D u + ε := by
  rw [blockNorm_eq_primalNorm]
  exact exists_decomposition_lt u hε

end

end B0207
