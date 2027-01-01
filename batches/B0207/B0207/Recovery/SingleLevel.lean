module

public import B0207.Recovery.Deletion
public import B0207.Recovery.LowerBound
public import B0207.Recovery.KeyStep
public import B0207.Recovery.LOneEmbedding

@[expose] public section

namespace B0207

noncomputable section

open scoped RealInnerProductSpace

section Lists

variable {ι : Type*} {κ : ι → ℕ} {δ : ι → ℝ} {n : ℕ}

def diffPoints (W W' : ι → WeightedPoints) : ι → WeightedPoints :=
  fun β => W β ++ smulPoints (-1) (W' β)

theorem lambdaMap_diffPoints (a : Fin n → ∀ β, BlockHilbert (κ β)) (d : Fin n → Fin 2) (h : ℝ)
    (N : ℕ) (t : ι → ℝ) (W W' : ι → WeightedPoints) (i : ι × (Fin n → ℕ) × Fin 2) :
    lambdaMap κ δ a d h N t (diffPoints W W') i =
      lambdaMap κ δ a d h N t W i - lambdaMap κ δ a d h N t W' i :=
  (lambdaMap_append a d h N t W (fun β => smulPoints (-1) (W' β)) i).trans
    (by rw [lambdaMap_neg, sub_eq_add_neg])

theorem synthesisVector_diffPoints (κ : ι → ℕ) (δ : ι → ℝ) (W W' : ι → WeightedPoints)
    (β : ι) : synthesisVector κ δ (diffPoints W W') β =
      synthesisVector κ δ W β - synthesisVector κ δ W' β := by
  simp only [synthesisVector, diffPoints, blockSynthesis_append, blockSynthesis_smulPoints,
    smul_add, neg_one_smul, smul_neg, sub_eq_add_neg]

theorem weightedEll_diffPoints [Fintype ι] (t : ι → ℝ) (W W' : ι → WeightedPoints) :
    weightedEll t (diffPoints W W') = weightedEll t W + weightedEll t W' := by
  simp only [weightedEll, diffPoints, listLOneNorm_append, listLOneNorm_smulPoints, abs_neg,
    abs_one, one_mul, mul_add, Finset.sum_add_distrib]

theorem lambdaSize_le_add_diffPoints [Fintype ι] (a : Fin n → ∀ β, BlockHilbert (κ β))
    (d : Fin n → Fin 2)
    (h : ℝ) (N : ℕ) (t : ι → ℝ) (W W' : ι → WeightedPoints) :
    lambdaSize κ δ a d h N t W ≤
      lambdaSize κ δ a d h N t W' + lambdaSize κ δ a d h N t (diffPoints W W') := by
  simp only [lambdaSize, lambdaMap_diffPoints, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun β _ => Finset.sum_le_sum fun l _ =>
    Finset.sum_le_sum fun j _ => ?_
  have e : lambdaMap κ δ a d h N t W (β, l, j) = lambdaMap κ δ a d h N t W' (β, l, j) +
      (lambdaMap κ δ a d h N t W (β, l, j) - lambdaMap κ δ a d h N t W' (β, l, j)) := by ring
  calc |lambdaMap κ δ a d h N t W (β, l, j)| = |lambdaMap κ δ a d h N t W' (β, l, j) +
        (lambdaMap κ δ a d h N t W (β, l, j) - lambdaMap κ δ a d h N t W' (β, l, j))| :=
        congrArg abs e
    _ ≤ _ := abs_add_le _ _

theorem lambdaSize_diffPoints_comm [Fintype ι] (a : Fin n → ∀ β, BlockHilbert (κ β))
    (d : Fin n → Fin 2)
    (h : ℝ) (N : ℕ) (t : ι → ℝ) (W W' : ι → WeightedPoints) :
    lambdaSize κ δ a d h N t (diffPoints W W') = lambdaSize κ δ a d h N t (diffPoints W' W) := by
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun j _ => ?_
  rw [lambdaMap_diffPoints, lambdaMap_diffPoints, abs_sub_comm]

theorem lambdaSize_diffPoints_self [Fintype ι] (a : Fin n → ∀ β, BlockHilbert (κ β))
    (d : Fin n → Fin 2)
    (h : ℝ) (N : ℕ) (t : ι → ℝ) (W : ι → WeightedPoints) :
    lambdaSize κ δ a d h N t (diffPoints W W) = 0 := by
  simp only [lambdaSize, lambdaMap_diffPoints, sub_self, abs_zero, Finset.sum_const_zero]

theorem weightedEll_le_of_le [Fintype ι] {t e : ι → ℝ} (ht : ∀ β, 0 ≤ t β) {W : ι → WeightedPoints}
    {C T : ℝ} (hC : 0 ≤ C) (hT : Real.sqrt (∑ β, t β ^ 2) ≤ T)
    (hW : ∀ β, listLOneNorm (W β) ≤ C * t β + |e β|) :
    weightedEll t W ≤ C * T ^ 2 + T * Real.sqrt (∑ β, e β ^ 2) := by
  have h1 : weightedEll t W ≤ ∑ β, (C * t β ^ 2 + t β * |e β|) := by
    rw [weightedEll]
    exact Finset.sum_le_sum fun β _ => by
      have := mul_le_mul_of_nonneg_left (hW β) (ht β)
      nlinarith
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ t fun β => |e β|
  simp only [sq_abs] at hcs
  have hs0 : 0 ≤ Real.sqrt (∑ β, t β ^ 2) := Real.sqrt_nonneg _
  have hsq : ∑ β, t β ^ 2 ≤ T ^ 2 := by
    rw [← Real.sq_sqrt (Finset.sum_nonneg fun β _ => sq_nonneg (t β))]
    exact pow_le_pow_left₀ hs0 hT 2
  have he0 : 0 ≤ Real.sqrt (∑ β, e β ^ 2) := Real.sqrt_nonneg _
  have h2 : Real.sqrt (∑ β, t β ^ 2) * Real.sqrt (∑ β, e β ^ 2) ≤
      T * Real.sqrt (∑ β, e β ^ 2) := mul_le_mul_of_nonneg_right hT he0
  nlinarith [mul_le_mul_of_nonneg_left hsq hC]

theorem sum_partition_reindex [Fintype ι] (s : Finset (Fin n → ℕ))
    (f : ι × (Fin n → ℕ) × Fin 2 → ℝ) :
    ∑ k, f (((Fintype.equivFin (ι × s × Fin 2)).symm k).1,
      ((Fintype.equivFin (ι × s × Fin 2)).symm k).2.1.1,
        ((Fintype.equivFin (ι × s × Fin 2)).symm k).2.2) =
      ∑ β, ∑ l ∈ s, ∑ j : Fin 2, f (β, l, j) := by
  refine (Equiv.sum_comp (Fintype.equivFin (ι × s × Fin 2)).symm
    (fun i => f (i.1, i.2.1.1, i.2.2))).trans ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Fintype.sum_prod_type]
  exact Finset.sum_coe_sort s fun l => ∑ j : Fin 2, f (β, l, j)

def lambdaVector [Fintype ι] (κ : ι → ℕ) (δ : ι → ℝ) (a : Fin n → ∀ β, BlockHilbert (κ β))
    (d : Fin n → Fin 2) (h : ℝ) (N : ℕ) (t : ι → ℝ) (W : ι → WeightedPoints) :
    Fin (Fintype.card (ι × partitionIndices n h N × Fin 2)) → ℝ :=
  fun k => lambdaMap κ δ a d h N t W
    (((Fintype.equivFin (ι × partitionIndices n h N × Fin 2)).symm k).1,
      ((Fintype.equivFin (ι × partitionIndices n h N × Fin 2)).symm k).2.1.1,
        ((Fintype.equivFin (ι × partitionIndices n h N × Fin 2)).symm k).2.2)

theorem lOneNorm_lambdaVector_sub [Fintype ι] (a : Fin n → ∀ β, BlockHilbert (κ β))
    (d : Fin n → Fin 2)
    (h : ℝ) (N : ℕ) (t : ι → ℝ) (W W' : ι → WeightedPoints) :
    lOneNorm (lambdaVector κ δ a d h N t W - lambdaVector κ δ a d h N t W') =
      lambdaSize κ δ a d h N t (diffPoints W' W) := by
  rw [lOneNorm, lambdaSize]
  simp only [Pi.sub_apply, lambdaVector]
  refine (sum_partition_reindex (partitionIndices n h N)
    (fun i => |lambdaMap κ δ a d h N t W i - lambdaMap κ δ a d h N t W' i|)).trans ?_
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun j _ => ?_
  rw [lambdaMap_diffPoints, abs_sub_comm]

end Lists

theorem exists_centralLOneMaps_of_levels {c₀ T : ℝ} (hc₀ : 0 < c₀) (hT : 1 ≤ T) :
    ∃ C c θ : ℝ, 0 ≤ C ∧ 0 < c ∧ 0 < θ ∧ ∀ K : Finset (ℝ × ℝ × ℝ), ∃ A : ℝ, 0 ≤ A ∧
      ∀ {ι : Type} [Fintype ι] (κ : ι → ℕ) (δ : ι → ℝ) {Dmin : ℝ}, 1 ≤ Dmin →
      (∀ β, Dmin ≤ δ β) → ∀ t : ι → ℝ, (∀ β, 0 ≤ t β) → Real.sqrt (∑ β, t β ^ 2) ≤ T →
      ∀ (W : ℝ × ℝ × ℝ → ι → WeightedPoints)
        (V : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ → ι → WeightedPoints)
        (e : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ → ι → ℝ),
      (∀ g ∈ K, ∀ h ∈ K, ∀ β,
        listLOneNorm (V g h β) ≤ 14 * heisenbergDist g h * t β + |e g h β|) →
      (∀ g ∈ K, ∀ h ∈ K, g ≠ h → Real.sqrt (∑ β, e g h β ^ 2) ≤ θ * heisenbergDist g h) →
      (∀ g ∈ K, ∀ h ∈ K, g ≠ h →
        A * (T * yNorm κ δ (diffPoints (diffPoints (W h) (W g)) (V g h)) +
          weightedEll t (diffPoints (diffPoints (W h) (W g)) (V g h)) / Dmin) ≤
            θ * heisenbergDist g h) →
      (∀ g ∈ K, ∀ h ∈ K, g ≠ h → g.1 = h.1 → g.2.1 = h.2.1 →
        7 / 8 * c₀ * heisenbergDist g h ≤ yNorm κ δ (V g h)) →
      CentralLOneMaps C c K := by
  set M : ℝ := 56 / c₀ with hM
  set η : ℝ := c₀ / (128 * T ^ 2 * (1 + c₀)) with hη
  set N : ℕ := ⌈M / η⌉₊ with hN
  have hT0 : 0 < T := lt_of_lt_of_le one_pos hT
  have hMpos : 0 < M := by positivity
  have hηpos : 0 < η := by positivity
  have hMN : M ≤ η * N := by
    have := Nat.le_ceil (M / η)
    rw [div_le_iff₀ hηpos] at this
    linarith
  set Q : ℝ := η * (N + 2) with hQ
  have hQpos : 0 < Q := by positivity
  set θ : ℝ := min (c₀ / 16) (c₀ / (8 * Q)) with hθ
  have hθpos : 0 < θ := lt_min (by positivity) (by positivity)
  have hθ1 : θ ≤ c₀ / 16 := min_le_left _ _
  have hθ2 : θ ≤ c₀ / (8 * Q) := min_le_right _ _
  have hwide : 2 * η * (14 * T ^ 2 + T * (c₀ / 16)) ≤ c₀ / 4 := by
    have hTT : T * c₀ ≤ T ^ 2 * c₀ := mul_le_mul_of_nonneg_right (by nlinarith) hc₀.le
    have h1 : 14 * T ^ 2 + T * (c₀ / 16) ≤ 14 * T ^ 2 * (1 + c₀) := by
      nlinarith [mul_pos (pow_pos hT0 2) hc₀]
    have h3 : η * (128 * T ^ 2 * (1 + c₀)) = c₀ := div_mul_cancel₀ c₀ (by positivity)
    have h2 : 2 * η * (14 * T ^ 2 * (1 + c₀)) = 28 / 128 * (η * (128 * T ^ 2 * (1 + c₀))) := by
      ring
    rw [h3] at h2
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * η)]
  have hQθ : Q * θ ≤ c₀ / 8 := by
    calc Q * θ ≤ Q * (c₀ / (8 * Q)) := mul_le_mul_of_nonneg_left hθ2 hQpos.le
      _ = c₀ / 8 := by
          rw [mul_div_assoc', div_eq_iff (by positivity)]
          ring
  have hQc : Q * (c₀ / (8 * Q)) = c₀ / 8 := by
    rw [mul_div_assoc', div_eq_iff (by positivity)]
    ring
  refine ⟨28 * T ^ 2 + T * c₀ / 8 + θ, c₀ / (8 * Q), θ, by positivity, by positivity, hθpos,
    fun K => ?_⟩
  classical
  obtain ⟨A, hA0, hA⟩ := exists_key_constant ((K ×ˢ K).card * 2) η N hηpos hMpos.le
  refine ⟨A, hA0, ?_⟩
  intro ι _ κ δ Dmin hD hδ t ht htT W V e hV he hE hlow
  have hfun : ∀ p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), ∃ b : ∀ β, BlockHilbert (κ β),
      (∀ β, ‖b β‖ ≤ M) ∧ (∀ β x j, |⟪b β, blockVector (κ β) x j⟫ / δ β| ≤ M) ∧
      (p.1 ∈ K → p.2 ∈ K → p.1 ≠ p.2 → p.1.1 = p.2.1 → p.1.2.1 = p.2.2.1 →
        c₀ / 2 * heisenbergDist p.1 p.2 ≤
          ∑ β, t β * ⟪b β, synthesisVector κ δ (V p.1 p.2) β⟫) := by
    intro p
    by_cases hp : p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 ≠ p.2 ∧ p.1.1 = p.2.1 ∧ p.1.2.1 = p.2.2.1
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hp
      have hd : 0 < heisenbergDist p.1 p.2 := lt_of_le_of_ne (heisenbergDist_nonneg _ _)
        fun h0 => h3 (heisenbergDist_eq_zero h0.symm)
      obtain ⟨b, hb1, hb2, hb3⟩ := exists_truncated_functionals κ δ (V p.1 p.2) ht
        (C := 14 * heisenbergDist p.1 p.2) (ε := c₀ / 16 * heisenbergDist p.1 p.2)
        (by positivity) hMpos (by positivity) (hV p.1 h1 p.2 h2)
      refine ⟨b, hb1, hb2, fun _ _ _ _ _ => ?_⟩
      have e1 := hlow p.1 h1 p.2 h2 h3 h4 h5
      have e2 := he p.1 h1 p.2 h2 h3
      have e3 : θ * heisenbergDist p.1 p.2 ≤ c₀ / 16 * heisenbergDist p.1 p.2 :=
        mul_le_mul_of_nonneg_right hθ1 hd.le
      have e4 : 14 * heisenbergDist p.1 p.2 / M = c₀ / 4 * heisenbergDist p.1 p.2 := by
        rw [hM, div_div_eq_mul_div]
        ring
      linarith
    · exact ⟨0, fun β => by simpa using hMpos.le, fun β x j => by simpa using hMpos.le,
        fun h1 h2 h3 h4 h5 => absurd ⟨h1, h2, h3, h4, h5⟩ hp⟩
  choose b hb1 hb2 hb3 using hfun
  let a : Fin ((K ×ˢ K).card * 2) → ∀ β, BlockHilbert (κ β) :=
    fun k => b ((K ×ˢ K).equivFin.symm (finProdFinEquiv.symm k).1).1
  let d : Fin ((K ×ˢ K).card * 2) → Fin 2 := fun k => (finProdFinEquiv.symm k).2
  have ha : ∀ k β, ‖a k β‖ ≤ M := fun k β => hb1 _ β
  have hF : ∀ β x k, |scaledPairings κ δ a d β x k| ≤ M := fun β x k => hb2 _ β x _
  refine ⟨_, fun g => lambdaVector κ δ a d η N t (W g), fun x hx y hy => ?_⟩
  beta_reduce
  rw [lOneNorm_lambdaVector_sub]
  by_cases hxy : x = y
  · subst hxy
    rw [lambdaSize_diffPoints_self, heisenbergDist_self]
    exact ⟨by simp, fun _ _ => by simp⟩
  have hd : 0 < heisenbergDist x y := lt_of_le_of_ne (heisenbergDist_nonneg _ _)
    fun h0 => hxy (heisenbergDist_eq_zero h0.symm)
  have hEsize : lambdaSize κ δ a d η N t (diffPoints (diffPoints (W y) (W x)) (V x y)) ≤
      θ * heisenbergDist x y := by
    refine (hA κ δ hD hδ a d ha ht _).trans (le_trans ?_ (hE x hx y hy hxy))
    have hy0 : 0 ≤ yNorm κ δ (diffPoints (diffPoints (W y) (W x)) (V x y)) := Real.sqrt_nonneg _
    have := mul_le_mul_of_nonneg_right htT hy0
    exact mul_le_mul_of_nonneg_left (by linarith) hA0
  have hwV : weightedEll t (V x y) ≤
      14 * heisenbergDist x y * T ^ 2 + T * (θ * heisenbergDist x y) := by
    have h1 := weightedEll_le_of_le ht (by positivity) htT (hV x hx y hy)
    have h2 := mul_le_mul_of_nonneg_left (he x hx y hy hxy) hT0.le
    linarith
  have hTθ : T * (θ * heisenbergDist x y) ≤ T * (c₀ / 16 * heisenbergDist x y) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hθ1 hd.le) hT0.le
  have hVsize := lambdaSize_le a d η N ht (V x y) (κ := κ) (δ := δ)
  have hsplit1 := lambdaSize_le_add_diffPoints a d η N t (diffPoints (W y) (W x)) (V x y)
    (κ := κ) (δ := δ)
  have hsplit2 := lambdaSize_le_add_diffPoints a d η N t (V x y) (diffPoints (W y) (W x))
    (κ := κ) (δ := δ)
  rw [lambdaSize_diffPoints_comm a d η N t (V x y) (diffPoints (W y) (W x))] at hsplit2
  constructor
  · nlinarith
  · intro h1 h2
    have hlow' : c₀ / 2 * heisenbergDist x y ≤
        ∑ β, t β * ⟪b (x, y) β, synthesisVector κ δ (V x y) β⟫ :=
      hb3 (x, y) hx hy hxy h1 h2
    let kx : Fin 2 → Fin ((K ×ˢ K).card * 2) := fun j =>
      finProdFinEquiv ((K ×ˢ K).equivFin ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩⟩, j)
    have hak : ∀ j, a (kx j) = b (x, y) := fun j => by simp only [a, kx, Equiv.symm_apply_apply]
    have hdk : ∀ j, d (kx j) = j := fun j => by simp only [d, kx, Equiv.symm_apply_apply]
    have hB3 := sum_inner_le_lambdaSize a d hηpos hMN hF ht (b (x, y)) kx hak hdk (V x y)
    rw [← hQ] at hB3
    have hw2 : 2 * η * weightedEll t (V x y) ≤ c₀ / 4 * heisenbergDist x y := by
      have h3 : weightedEll t (V x y) ≤ (14 * T ^ 2 + T * (c₀ / 16)) * heisenbergDist x y := by
        nlinarith
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * η)
      have h5 := mul_le_mul_of_nonneg_right hwide hd.le
      nlinarith
    have hfin : Q * (c₀ / (8 * Q) * heisenbergDist x y) ≤
        Q * lambdaSize κ δ a d η N t (diffPoints (W y) (W x)) := by
      rw [← mul_assoc, hQc]
      have h6 := mul_le_mul_of_nonneg_left hEsize hQpos.le
      have h7 := mul_le_mul_of_nonneg_right hQθ hd.le
      have h8 := mul_le_mul_of_nonneg_left hsplit2 hQpos.le
      nlinarith
    exact le_of_mul_le_mul_left hfin hQpos

end

end B0207
