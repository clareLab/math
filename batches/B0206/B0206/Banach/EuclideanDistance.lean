module

public import B0206.Banach.Euclid

@[expose] public section

namespace B0206.Banach

open Finset Matrix

noncomputable section

section Distance

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem zero_not_mem_convexHull (hd : 1 ≤ Module.finrank ℝ F) {D D' : ℝ} (hD0 : 0 ≤ D)
    (h : OrthoBound F (Module.finrank ℝ F * Module.finrank ℝ F + 1) D) (hDD' : D < D') :
    (0 : (Fin (Module.finrank ℝ F) × Fin (Module.finrank ℝ F) → ℝ) × ℝ) ∉ convexHull ℝ
      ((fun x : F => (tensorSquare x, (-1 : ℝ))) '' Metric.sphere (0 : F) 1 ∪
        (fun y : F => (-tensorSquare y, D' ^ 2)) '' Metric.sphere (0 : F) 1) := by
  classical
  intro h0
  obtain ⟨ι, _, z, w, hz, -, hw, hw1, hzw⟩ := eq_pos_convex_span_of_mem_convexHull h0
  set K₁ := (fun x : F => (tensorSquare x, (-1 : ℝ))) '' Metric.sphere (0 : F) 1 with hK₁
  set K₂ := (fun y : F => (-tensorSquare y, D' ^ 2)) '' Metric.sphere (0 : F) 1 with hK₂
  have hzK : ∀ j, z j ∈ K₁ ∪ K₂ := fun j => hz (Set.mem_range_self j)
  have h₁ : ∀ j, z j ∈ K₁ → ∃ e, e ∈ Metric.sphere (0 : F) 1 ∧ (tensorSquare e, (-1 : ℝ)) = z j :=
    fun j hj => hj
  have h₂ : ∀ j, z j ∉ K₁ → ∃ e, e ∈ Metric.sphere (0 : F) 1 ∧ (-tensorSquare e, D' ^ 2) = z j :=
    fun j hj => (hzK j).resolve_left hj
  choose! ex hex hexz using h₁
  choose! ey hey heyz using h₂
  set P := Finset.univ.filter fun j => z j ∈ K₁ with hP
  set Q := Finset.univ.filter fun j => z j ∉ K₁ with hQ
  have hfst := congrArg Prod.fst hzw
  have hsnd := congrArg Prod.snd hzw
  rw [Prod.fst_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ fun j => z j ∈ K₁] at hfst
  rw [Prod.snd_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ fun j => z j ∈ K₁] at hsnd
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ fun j => z j ∈ K₁] at hw1
  have eP1 : ∑ j ∈ P, (w j • z j).1 = ∑ j ∈ P, w j • tensorSquare (ex j) :=
    Finset.sum_congr rfl fun j hj => by rw [← hexz j (Finset.mem_filter.1 hj).2]; rfl
  have eQ1 : ∑ j ∈ Q, (w j • z j).1 = -∑ j ∈ Q, w j • tensorSquare (ey j) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j hj => by
      rw [← heyz j (Finset.mem_filter.1 hj).2]
      simp
  have eP2 : ∑ j ∈ P, (w j • z j).2 = -∑ j ∈ P, w j := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j hj => by
      rw [← hexz j (Finset.mem_filter.1 hj).2]
      simp
  have eQ2 : ∑ j ∈ Q, (w j • z j).2 = D' ^ 2 * ∑ j ∈ Q, w j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => by
      rw [← heyz j (Finset.mem_filter.1 hj).2]
      simp [mul_comm]
  rw [eP1, eQ1, Prod.fst_zero, add_neg_eq_zero] at hfst
  rw [eP2, eQ2, Prod.snd_zero] at hsnd
  have hnx : ∀ j ∈ P, ‖ex j‖ = 1 := fun j hj =>
    mem_sphere_zero_iff_norm.1 (hex j (Finset.mem_filter.1 hj).2)
  have hny : ∀ j ∈ Q, ‖ey j‖ = 1 := fun j hj =>
    mem_sphere_zero_iff_norm.1 (hey j (Finset.mem_filter.1 hj).2)
  let x'' : ι → F := fun j => Real.sqrt (w j) • ex j
  let y'' : ι → F := fun j => Real.sqrt (w j) • ey j
  have hts : ∀ j, tensorSquare (Real.sqrt (w j) • ex j) = w j • tensorSquare (ex j) := fun j => by
    rw [tensorSquare_smul, Real.sq_sqrt (hw j).le]
  have hts' : ∀ j, tensorSquare (Real.sqrt (w j) • ey j) = w j • tensorSquare (ey j) := fun j => by
    rw [tensorSquare_smul, Real.sq_sqrt (hw j).le]
  have hstep := sum_norm_sq_le_of_tensor_eq hd h P Q x'' y'' (by
    simp only [x'', y'', hts, hts']
    exact hfst)
  have hxP : ∑ j ∈ P, ‖x'' j‖ ^ 2 = ∑ j ∈ P, w j := Finset.sum_congr rfl fun j hj => by
    simp only [x'', norm_smul, hnx j hj, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (hw j).le]
  have hyQ : ∑ j ∈ Q, ‖y'' j‖ ^ 2 = ∑ j ∈ Q, w j := Finset.sum_congr rfl fun j hj => by
    simp only [y'', norm_smul, hny j hj, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (hw j).le]
  rw [hxP, hyQ] at hstep
  have hSQ0 : 0 ≤ ∑ j ∈ Q, w j := Finset.sum_nonneg fun j _ => (hw j).le
  have hlt : D ^ 2 < D' ^ 2 := by nlinarith
  have hSQpos : 0 < ∑ j ∈ Q, w j := by
    rcases hSQ0.eq_or_lt with h' | h'
    · rw [← h'] at hsnd hw1
      linarith
    · exact h'
  nlinarith [mul_pos (sub_pos.2 hlt) hSQpos]

theorem exists_euclidean_of_orthoBound (hd : 1 ≤ Module.finrank ℝ F) {D D' : ℝ}
    (h : OrthoBound F (Module.finrank ℝ F * Module.finrank ℝ F + 1) D) (hDD' : D < D') :
    ∃ L : F →ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ F)),
      ∀ x, ‖x‖ ≤ ‖L x‖ ∧ ‖L x‖ ≤ D' * ‖x‖ := by
  classical
  have : Nontrivial F := Module.finrank_pos_iff.1 hd
  have hD1 : 1 ≤ D := one_le_of_orthoBound (by omega) h
  have hD0 : 0 ≤ D := by linarith
  have hD'1 : 1 < D' := by linarith
  set W := Fin (Module.finrank ℝ F) × Fin (Module.finrank ℝ F) → ℝ with hW
  set K := (fun x : F => (tensorSquare x, (-1 : ℝ))) '' Metric.sphere (0 : F) 1 ∪
    (fun y : F => (-tensorSquare y, D' ^ 2)) '' Metric.sphere (0 : F) 1 with hK
  have hKc : IsCompact K :=
    ((isCompact_sphere 0 1).image (continuous_tensorSquare.prodMk continuous_const)).union
      ((isCompact_sphere 0 1).image (continuous_tensorSquare.neg.prodMk continuous_const))
  have h0 := zero_not_mem_convexHull hd hD0 h hDD'
  obtain ⟨φ, u, v, hφu, huv, hφv⟩ := geometric_hahn_banach_compact_closed
    (convex_convexHull ℝ K) (isCompact_convexHull_of_isCompact hKc) (convex_singleton 0)
    isClosed_singleton (Set.disjoint_singleton_right.2 h0)
  have hφK : ∀ p ∈ K, φ p < 0 := fun p hp => by
    have h1 := hφu p (subset_convexHull ℝ K hp)
    have h2 := hφv 0 rfl
    rw [map_zero] at h2
    linarith
  have hsplit : ∀ (T : W) (σ : ℝ), φ (T, σ) = φ (T, 0) + σ * φ (0, 1) := fun T σ => by
    rw [← smul_eq_mul, ← map_smul, ← map_add]
    congr 1
    exact Prod.ext (by simp) (by simp)
  have hneg : ∀ T : W, φ (-T, 0) = -φ (T, 0) := fun T => by
    rw [← map_neg]
    congr 1
    exact Prod.ext rfl (by simp)
  set c : ℝ := -φ (0, 1) with hc
  set q : F → ℝ := fun x => -φ (tensorSquare x, 0) with hq
  have h₁ : ∀ x : F, ‖x‖ = 1 → c < q x := fun x hx => by
    have := hφK (tensorSquare x, -1) (Or.inl ⟨x, mem_sphere_zero_iff_norm.2 hx, rfl⟩)
    rw [hsplit] at this
    simp only [c, q]
    linarith
  have h₂ : ∀ y : F, ‖y‖ = 1 → q y < D' ^ 2 * c := fun y hy => by
    have := hφK (-tensorSquare y, D' ^ 2) (Or.inr ⟨y, mem_sphere_zero_iff_norm.2 hy, rfl⟩)
    rw [hsplit, hneg] at this
    simp only [c, q]
    linarith
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : F)
  have he₀ : ‖‖v₀‖⁻¹ • v₀‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hv₀)
  have hD'sq : 1 < D' ^ 2 := by nlinarith
  have hcpos : 0 < c := by
    have a := h₁ _ he₀
    have b := h₂ _ he₀
    nlinarith
  have hq_smul : ∀ (t : ℝ) (x : F), q (t • x) = t ^ 2 * q x := fun t x => by
    simp only [q, tensorSquare_smul]
    rw [show ((t ^ 2 • tensorSquare x, (0 : ℝ)) : W × ℝ) = t ^ 2 • (tensorSquare x, 0) from
      Prod.ext rfl (by simp), map_smul, smul_eq_mul]
    ring
  have hbounds : ∀ x : F, c * ‖x‖ ^ 2 ≤ q x ∧ q x ≤ D' ^ 2 * c * ‖x‖ ^ 2 := fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · have hq0 : q 0 = 0 := by simpa using hq_smul 0 0
      simp [hq0]
    · have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
      have hu : ‖‖x‖⁻¹ • x‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm]
        exact inv_mul_cancel₀ hxn.ne'
      have hx' : x = ‖x‖ • (‖x‖⁻¹ • x) := by
        rw [smul_smul, mul_inv_cancel₀ hxn.ne', one_smul]
      have hqx : q x = ‖x‖ ^ 2 * q (‖x‖⁻¹ • x) := by
        conv_lhs => rw [hx']
        exact hq_smul _ _
      have a := h₁ _ hu
      have b := h₂ _ hu
      have hx2 : 0 < ‖x‖ ^ 2 := pow_pos hxn 2
      rw [hqx]
      constructor <;> nlinarith
  let β : F →ₗ[ℝ] F →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun x y => -φ (tensorProd x y, 0) / c)
    (fun x x' y => by
      rw [tensorProd_add_left, show ((tensorProd x y + tensorProd x' y, (0 : ℝ)) : W × ℝ) =
        (tensorProd x y, 0) + (tensorProd x' y, 0) from Prod.ext rfl (by simp), map_add]
      ring)
    (fun a x y => by
      rw [tensorProd_smul_left, show ((a • tensorProd x y, (0 : ℝ)) : W × ℝ) =
        a • (tensorProd x y, 0) from Prod.ext rfl (by simp), map_smul, smul_eq_mul, smul_eq_mul]
      ring)
    (fun x y y' => by
      rw [tensorProd_add_right, show ((tensorProd x y + tensorProd x y', (0 : ℝ)) : W × ℝ) =
        (tensorProd x y, 0) + (tensorProd x y', 0) from Prod.ext rfl (by simp), map_add]
      ring)
    (fun a x y => by
      rw [tensorProd_smul_right, show ((a • tensorProd x y, (0 : ℝ)) : W × ℝ) =
        a • (tensorProd x y, 0) from Prod.ext rfl (by simp), map_smul, smul_eq_mul, smul_eq_mul]
      ring)
  let Qf : QuadraticForm ℝ F := LinearMap.BilinMap.toQuadraticMap β
  have hQf : ∀ x, Qf x = q x / c := fun x => rfl
  have hpos : ∀ x, x ≠ 0 → 0 < Qf x := fun x hx => by
    rw [hQf]
    have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
    have := (hbounds x).1
    exact div_pos (by nlinarith [mul_pos hcpos (pow_pos hxn 2)]) hcpos
  have hsep : (QuadraticMap.associated (R := ℝ) Qf).SeparatingLeft := by
    intro x hx
    by_contra hne
    have h1 := hx x
    rw [QuadraticMap.associated_eq_self_apply] at h1
    exact (hpos x hne).ne' h1
  obtain ⟨w, hw, ⟨e⟩⟩ := QuadraticForm.equivalent_one_neg_one_weighted_sum_squared Qf hsep
  have hw1 : ∀ i, w i = 1 := fun i => by
    rcases hw i with hi | hi
    · exfalso
      have h1 : QuadraticMap.weightedSumSquares ℝ w
          (e.toLinearEquiv (e.toLinearEquiv.symm (Pi.single i 1))) =
            Qf (e.toLinearEquiv.symm (Pi.single i 1)) := e.map_app _
      rw [LinearEquiv.apply_symm_apply, QuadraticMap.weightedSumSquares_apply] at h1
      have hsum : ∑ j, w j • (Pi.single i (1 : ℝ) j * Pi.single i (1 : ℝ) j) = w i := by
        simp [Pi.single_apply]
      rw [hsum, hi] at h1
      have hne : e.toLinearEquiv.symm (Pi.single i (1 : ℝ)) ≠ 0 := by simp
      have := hpos _ hne
      linarith
    · exact hi
  let L : F →ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) :=
    (EuclideanSpace.equiv (Fin (Module.finrank ℝ F)) ℝ).symm.toLinearEquiv.toLinearMap ∘ₗ
      e.toLinearEquiv.toLinearMap
  have hL : ∀ x, ‖L x‖ = Real.sqrt (Qf x) := fun x => by
    rw [EuclideanSpace.norm_eq]
    congr 1
    have h1 : QuadraticMap.weightedSumSquares ℝ w (e.toLinearEquiv x) = Qf x := e.map_app x
    rw [← h1, QuadraticMap.weightedSumSquares_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hw1 i, one_smul, Real.norm_eq_abs, sq_abs, sq]
    rfl
  refine ⟨L, fun x => ⟨?_, ?_⟩⟩
  · rw [hL, hQf, ← Real.sqrt_sq (norm_nonneg x)]
    apply Real.sqrt_le_sqrt
    rw [le_div_iff₀ hcpos]
    nlinarith [(hbounds x).1]
  · rw [hL, hQf]
    have hD'0 : 0 ≤ D' := by linarith
    rw [show D' * ‖x‖ = Real.sqrt ((D' * ‖x‖) ^ 2) from
      (Real.sqrt_sq (mul_nonneg hD'0 (norm_nonneg x))).symm]
    apply Real.sqrt_le_sqrt
    rw [div_le_iff₀ hcpos]
    nlinarith [(hbounds x).2]

end Distance

theorem logb_card_lt {c₀ : ℝ} (hc₀ : 0 < c₀) {d : ℕ} (hd : 1 ≤ d) :
    c₀ * Real.logb 2 (((d * d + 1 : ℕ) : ℝ) + 1) < 2 * c₀ * Real.logb 2 ((d : ℝ) + 1) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : ((d * d + 1 : ℕ) : ℝ) + 1 < ((d : ℝ) + 1) ^ 2 := by
    push_cast
    nlinarith
  have h2 : Real.logb 2 (((d * d + 1 : ℕ) : ℝ) + 1) < Real.logb 2 (((d : ℝ) + 1) ^ 2) :=
    Real.logb_lt_logb (by norm_num) (by positivity) h1
  rw [Real.logb_pow] at h2
  push_cast at h2 ⊢
  nlinarith

theorem localEuclideanLE_of_orthoBound {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {c₀ : ℝ} (hc₀ : 0 < c₀) (h : ∀ N : ℕ, 1 ≤ N → OrthoBound Z N (c₀ * Real.logb 2 (N + 1)))
    (n : ℕ) : LocalEuclideanLE Z n (2 * c₀ * Real.logb 2 (n + 1)) := by
  intro F hF1 hFn
  have : FiniteDimensional ℝ F := Module.finite_of_finrank_pos hF1
  have hF : OrthoBound F (Module.finrank ℝ F * Module.finrank ℝ F + 1)
      (c₀ * Real.logb 2 (((Module.finrank ℝ F * Module.finrank ℝ F + 1 : ℕ) : ℝ) + 1)) :=
    orthoBoundFun_comp F.subtype _ _ (fun _ => rfl) (h _ (by omega))
  obtain ⟨L, hL⟩ := exists_euclidean_of_orthoBound hF1 hF (logb_card_lt hc₀ hF1)
  refine ⟨L, fun x => ⟨(hL x).1, (hL x).2.trans ?_⟩⟩
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hdn : ((Module.finrank ℝ F : ℕ) : ℝ) ≤ n := by exact_mod_cast hFn
  have hlog : Real.logb 2 ((Module.finrank ℝ F : ℝ) + 1) ≤ Real.logb 2 ((n : ℝ) + 1) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  nlinarith

theorem euclidean_of_orthoBoundFun {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {N : V → ℝ} (hN : IsNormFun N) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (h : ∀ m : ℕ, 1 ≤ m → OrthoBoundFun N m (c₀ * Real.logb 2 (m + 1)))
    (hd : 1 ≤ Module.finrank ℝ V) :
    ∃ L : V →ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)), ∀ x,
      N x ≤ ‖L x‖ ∧ ‖L x‖ ≤ 2 * c₀ * Real.logb 2 (Module.finrank ℝ V + 1) * N x := by
  let := normedAddCommGroupOfNormFun hN
  let := normedSpaceOfNormFun hN
  exact exists_euclidean_of_orthoBound hd (h _ (by omega)) (logb_card_lt hc₀ hd)

theorem euclidFromOrtho :
    (∀ (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] (c₀ : ℝ), 0 < c₀ →
        (∀ N : ℕ, 1 ≤ N → OrthoBound Z N (c₀ * Real.logb 2 (N + 1))) →
        ∀ n : ℕ, 1 ≤ n → LocalEuclideanLE Z n (2 * c₀ * Real.logb 2 (n + 1))) ∧
    (∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (N : V → ℝ),
        IsNormFun N → ∀ c₀ : ℝ, 0 < c₀ →
        (∀ m : ℕ, 1 ≤ m → OrthoBoundFun N m (c₀ * Real.logb 2 (m + 1))) →
        1 ≤ Module.finrank ℝ V →
        ∃ L : V →ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)), ∀ x,
          N x ≤ ‖L x‖ ∧ ‖L x‖ ≤ 2 * c₀ * Real.logb 2 (Module.finrank ℝ V + 1) * N x) :=
  ⟨fun _ _ _ _ hc₀ h n _ => localEuclideanLE_of_orthoBound hc₀ h n,
    fun _ _ _ _ _ hN _ hc₀ h hd => euclidean_of_orthoBoundFun hN hc₀ h hd⟩

end

end B0206.Banach
