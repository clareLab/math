module

public import B0194.Groups.FoxCalculus
public import B0194.Groups.Indicable
public import B0194.Rank.Compression

@[expose] public noncomputable section

namespace B0194

open scoped InnerProductSpace InnerProduct Classical

variable {G : Type*} [Group G]

theorem vnDim_ker_pos {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ (MonoidAlgebra ℂ G))
    {x : L2 (κ × G)}
    (hx : convolveCLM A x = 0) (hx0 : x ≠ 0) : 0 < vnDim (convolveCLM A).ker := by
  have hK : ((convolveCLM A).ker).topologicalClosure = (convolveCLM A).ker :=
    IsClosed.submodule_topologicalClosure_eq (convolveCLM A).isClosed_ker
  have hW : ∀ (h : G) (v : L2 (κ × G)), v ∈ ((convolveCLM A).ker).topologicalClosure →
      rightTranslate h v ∈ ((convolveCLM A).ker).topologicalClosure := by
    intro h v hv
    rw [hK] at hv ⊢
    exact mem_ker_rightTranslate (convolveCLM_commutes A) h hv
  have hxW : x ∈ ((convolveCLM A).ker).topologicalClosure := by
    rw [hK]
    exact hx
  rcases (vnDim_nonneg ((convolveCLM A).ker)).lt_or_eq with hlt | heq
  · exact hlt
  exfalso
  apply hx0
  rw [vnDim] at heq
  have hsum := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg
    ‖((convolveCLM A).ker).topologicalClosure.starProjection
      (lp.single 2 (i, (1 : G)) (1 : ℂ))‖).1 heq.symm
  have hPx := Submodule.starProjection_eq_self_iff.2 hxW
  refine lp.ext (funext fun p => ?_)
  obtain ⟨i, g⟩ := p
  have h1 : ((convolveCLM A).ker).topologicalClosure.starProjection
      (lp.single 2 (i, g) (1 : ℂ)) = 0 := by
    rw [← norm_eq_zero, norm_starProjection_single_eq _ hW i g]
    exact pow_eq_zero_iff two_ne_zero |>.1 (hsum i (Finset.mem_univ i))
  calc (x : κ × G → ℂ) (i, g) = ⟪lp.single 2 (i, g) (1 : ℂ), x⟫_ℂ :=
        (inner_single_one_left _ _).symm
    _ = ⟪lp.single 2 (i, g) (1 : ℂ),
          ((convolveCLM A).ker).topologicalClosure.starProjection x⟫_ℂ := by rw [hPx]
    _ = 0 := by
        rw [← Submodule.inner_starProjection_left_eq_right, h1, inner_zero_left]
    _ = ((0 : L2 (κ × G)) : κ × G → ℂ) (i, g) := rfl

theorem locallyIndicable_of_augRank_le (k : Subfield ℂ)
    (h : ∀ (m n : ℕ) (A : Mat (MonoidAlgebra k G) m n), (augRank A : ℝ) ≤ tau k A) :
    LocallyIndicable G := by
  intro H hH hfg
  obtain ⟨S, hS, hSfin⟩ := (Subgroup.fg_iff H).1 hfg
  have : Fintype S := hSfin.fintype
  set s := Fintype.card S
  let gen : Fin s → G := fun i => ((Fintype.equivFin S).symm i : G)
  have hgen : Set.range gen = S := by
    have h1 : Set.range gen = Set.range ((↑) : S → G) :=
      (Fintype.equivFin S).symm.surjective.range_comp _
    rw [h1, Subtype.range_coe]
  let q : FreeGroup (Fin s) →* G := FreeGroup.lift gen
  have hrange : q.range = H := by
    show (FreeGroup.lift gen).range = H
    rw [FreeGroup.range_lift_eq_closure, hgen, hS]
  subst hrange
  by_contra hno
  have hfinab : Finite (Group.Abelianization q.range) := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    have : Group.FG q.range := (Group.fg_iff_subgroup_fg _).2 hfg
    exact hno (exists_surjective_int_of_infinite_abelianization hinf)
  set N := Nat.card (Group.Abelianization q.range)
  have hN : 0 < N := Nat.card_pos
  have hN' : (N : k) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hsurj : Function.Surjective q.rangeRestrict := q.rangeRestrict_surjective
  have hc : ∀ i, ∃ c ∈ commutator (FreeGroup (Fin s)), q c = gen i ^ N := by
    intro i
    have hmem : (q.rangeRestrict (FreeGroup.of i)) ^ N ∈ commutator q.range := by
      rw [← Group.Abelianization.ker_of, MonoidHom.mem_ker, map_pow]
      exact pow_card_eq_one'
    rw [← map_commutator_of_surjective hsurj] at hmem
    obtain ⟨c, hcmem, hcq⟩ := hmem
    refine ⟨c, hcmem, ?_⟩
    have h1 := congrArg Subtype.val hcq
    simpa [q] using h1
  choose c hcmem hcq using hc
  let r : Fin s → FreeGroup (Fin s) := fun i => FreeGroup.of i ^ N * (c i)⁻¹
  have hqr : ∀ i, q (r i) = 1 := fun i => by
    simp only [r, map_mul, map_pow, map_inv, hcq i]
    rw [show q (FreeGroup.of i) = gen i from FreeGroup.lift_apply_of, mul_inv_cancel]
  have hexp : ∀ i j, ((Multiplicative.toAdd (exponentSum (r i)) j : ℤ) : k) =
      if i = j then (N : k) else 0 := by
    intro i j
    have hc0 : exponentSum (c i) = 1 :=
      MonoidHom.mem_ker.1 (Group.Abelianization.commutator_le_ker exponentSum (hcmem i))
    rw [show r i = FreeGroup.of i ^ N * (c i)⁻¹ from rfl, map_mul, map_pow, map_inv, hc0,
      inv_one, mul_one, exponentSum_of, toAdd_pow, toAdd_ofAdd, Pi.smul_apply, Pi.single_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij, Ne.symm hij]
  choose C hC using fun i => exists_foxExpansion (k := k) (r i)
  let φ : MonoidAlgebra k (FreeGroup (Fin s)) →+* MonoidAlgebra k G :=
    MonoidAlgebra.mapDomainRingHom k q
  let M : Mat (MonoidAlgebra k G) s s := Matrix.of fun i j => φ (C i j)
  let V : Mat (MonoidAlgebra k G) s 1 :=
    Matrix.of fun j _ => φ (MonoidAlgebra.single (FreeGroup.of j) 1 - 1)
  have hMV : M * V = 0 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    simp only [M, V, Matrix.of_apply]
    rw [Finset.sum_congr rfl fun l _ => (map_mul φ (C i l) _).symm, ← map_sum, ← (hC i).1,
      map_sub, map_one]
    simp only [φ, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
    rw [hqr i, ← MonoidAlgebra.one_def, sub_self]
  have haug : M.map augmentation = Matrix.diagonal fun _ => (N : k) := by
    ext i j
    rw [Matrix.map_apply, Matrix.diagonal_apply]
    simp only [M, φ, Matrix.of_apply]
    rw [augmentation_mapDomain, (hC i).2 j, hexp i j]
  have hrank : augRank M = s := by
    rw [augRank, haug, Matrix.rank_of_isUnit _ ?_, Fintype.card_fin]
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, Finset.prod_const, isUnit_iff_ne_zero]
    exact pow_ne_zero _ hN'
  have hle := h s s M
  rw [hrank, tau_eq] at hle
  have hMVc : M.map (toComplexHom k G) * V.map (toComplexHom k G) = 0 := by
    rw [← Matrix.map_mul, hMV, Matrix.map_zero _ (map_zero _)]
  let δ : L2 (Fin 1 × G) := lp.single 2 ((0 : Fin 1), (1 : G)) 1
  have hx : convolveCLM (M.map (toComplexHom k G))
      (convolveCLM (V.map (toComplexHom k G)) δ) = 0 := by
    rw [← ContinuousLinearMap.comp_apply, ← convolveCLM_mul, hMVc, convolveCLM_zero]
  obtain ⟨i₀, hi₀⟩ : ∃ i, gen i ≠ 1 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    apply hH
    show (FreeGroup.lift gen).range = ⊥
    rw [FreeGroup.range_lift_eq_closure, Subgroup.closure_eq_bot_iff]
    rintro _ ⟨i, rfl⟩
    exact hall i
  have hVc : V.map (toComplexHom k G) i₀ 0 = MonoidAlgebra.single (gen i₀) 1 - 1 := by
    rw [Matrix.map_apply]
    simp only [V, Matrix.of_apply]
    rw [map_sub, map_one, map_sub, map_one]
    simp only [φ, q, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
      FreeGroup.lift_apply_of, toComplexHom, MonoidAlgebra.mapRingHom_single, map_one]
  have h2 : (convolveCLM (V.map (toComplexHom k G)) δ : Fin s × G → ℂ) (i₀, gen i₀) = 1 := by
    rw [convolveCLM_apply, convolve_eq_sum_lmul, Fin.sum_univ_one]
    dsimp only
    rw [hVc, sub_eq_add_neg, MonoidAlgebra.one_def, ← MonoidAlgebra.single_neg, lmul_add_left,
      Pi.add_apply, lmul_single, lmul_single]
    simp [δ, hi₀]
  have hx0 : convolveCLM (V.map (toComplexHom k G)) δ ≠ 0 := by
    intro h0
    rw [h0] at h2
    simp at h2
  have hpos := vnDim_ker_pos _ hx hx0
  have hsum := vnRank_add_vnDim_ker (M.map (toComplexHom k G))
  linarith

end B0194
