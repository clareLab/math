module

public import B0136.Lattice
public import B0136.Transvection
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.StdBasis

@[expose] public section

namespace B0136

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem zmod_two_cases : ∀ e : ZMod 2, e = 0 ∨ e = 1 := by
  decide

theorem coordinateEquiv_symm_apply (t e : Space) :
    (coordinateEquiv t).symm (coordinateMap t e) = e := by
  rw [← coordinateEquiv_apply, Equiv.symm_apply_apply]

noncomputable def splitEquiv (R : Type*) [CommRing R] (t : Space) :
    (Space × ι → R) ≃ₗ[R] (Plane × ι → R) × (Plane × ι → R) where
  toFun X := (fun k => X (coordinateMap t (0, k.1), k.2),
    fun k => X (coordinateMap t (1, k.1), k.2))
  invFun p k :=
    if ((coordinateEquiv t).symm k.1).1 = 0 then p.1 (((coordinateEquiv t).symm k.1).2, k.2)
    else p.2 (((coordinateEquiv t).symm k.1).2, k.2)
  map_add' X Y := rfl
  map_smul' c X := rfl
  left_inv X := by
    funext k
    obtain ⟨l, i⟩ := k
    simp only
    generalize hc : (coordinateEquiv t).symm l = c
    have hl : l = coordinateMap t c := by
      rw [← hc, ← coordinateEquiv_apply, Equiv.apply_symm_apply]
    subst hl
    obtain ⟨e, q⟩ := c
    rcases zmod_two_cases e with rfl | rfl
    · simp
    · simp
  right_inv p := by
    refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;>
      simp [coordinateEquiv_symm_apply]

omit [Fintype ι] [DecidableEq ι] in
theorem splitEquiv_apply_fst {R : Type*} [CommRing R] (t : Space) (X : Space × ι → R)
    (k : Plane × ι) : (splitEquiv R t X).1 k = X (coordinateMap t (0, k.1), k.2) := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem splitEquiv_apply_snd {R : Type*} [CommRing R] (t : Space) (X : Space × ι → R)
    (k : Plane × ι) : (splitEquiv R t X).2 k = X (coordinateMap t (1, k.1), k.2) := rfl

theorem splitEquiv_graphMatrix {R : Type*} [CommRing R] (t : Space)
    (A : Matrix (Plane × ι) (Plane × ι) R) (x : Plane × ι → R) :
    splitEquiv R t (graphMatrix A *ᵥ x) =
      (hyperplaneMatrix t 0 A *ᵥ x, hyperplaneMatrix t 1 A *ᵥ x) := rfl

noncomputable def transitionMatrix (A : Matrix (Plane × ι) (Plane × ι) (ZMod 2)) (t : Space) :
    Matrix (Plane × ι) (Plane × ι) (ZMod 2) :=
  hyperplaneMatrix t 1 A * (hyperplaneMatrix t 0 A)⁻¹

variable {A : Matrix (Plane × ι) (Plane × ι) (ZMod 2)} {t : Space}

theorem isUnit_transitionMatrix (hA : HyperplaneMatricesInvertible A) (ht : t ≠ 0) :
    IsUnit (transitionMatrix A t) :=
  (hA t ht 1).mul (Matrix.isUnit_nonsing_inv_iff.2 (hA t ht 0))

theorem exists_graphMatrix_iff (hA : HyperplaneMatricesInvertible A) (ht : t ≠ 0)
    (Y : Space × ι → ZMod 2) :
    (∃ x, Y = graphMatrix A *ᵥ x) ↔
      (splitEquiv (ZMod 2) t Y).2 = transitionMatrix A t *ᵥ (splitEquiv (ZMod 2) t Y).1 := by
  have hP := (Matrix.isUnit_iff_isUnit_det _).1 (hA t ht 0)
  constructor
  · rintro ⟨x, rfl⟩
    rw [splitEquiv_graphMatrix, transitionMatrix, mulVec_mulVec, Matrix.mul_assoc,
      nonsing_inv_mul _ hP, Matrix.mul_one]
  · intro h
    refine ⟨(hyperplaneMatrix t 0 A)⁻¹ *ᵥ (splitEquiv (ZMod 2) t Y).1, ?_⟩
    apply (splitEquiv (ZMod 2) t).injective
    rw [splitEquiv_graphMatrix]
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [mulVec_mulVec, mul_nonsing_inv _ hP, one_mulVec]
    · dsimp only
      rw [h, transitionMatrix, mulVec_mulVec]

theorem mem_latticeOfMatrix_iff_split (hA : HyperplaneMatricesInvertible A) (ht : t ≠ 0)
    (X : Space × ι → ℤ) :
    X ∈ latticeOfMatrix A ↔
      (fun k => ((splitEquiv ℤ t X).2 k : ZMod 2)) =
        transitionMatrix A t *ᵥ (fun k => ((splitEquiv ℤ t X).1 k : ZMod 2)) := by
  rw [mem_latticeOfMatrix]
  have h := exists_graphMatrix_iff hA ht (reduce X)
  constructor
  · rintro ⟨x, hx⟩
    exact h.1 ⟨x, hx⟩
  · intro hX
    obtain ⟨x, hx⟩ := h.2 hX
    exact ⟨x, hx⟩

omit [DecidableEq ι] in
theorem reduce_mulVec (Φ : Matrix (Plane × ι) (Plane × ι) ℤ) (v : Plane × ι → ℤ) :
    (fun k => ((Φ *ᵥ v) k : ZMod 2)) =
      Φ.map (Int.castRingHom (ZMod 2)) *ᵥ (fun k => (v k : ZMod 2)) := by
  funext k
  have := RingHom.map_mulVec (Int.castRingHom (ZMod 2)) Φ v k
  simpa [Function.comp_def] using this

noncomputable def freeMap (t : Space) (Φ : Matrix (Plane × ι) (Plane × ι) ℤ) :
    ((Plane × ι → ℤ) × (Plane × ι → ℤ)) →ₗ[ℤ] (Space × ι → ℤ) :=
  (splitEquiv ℤ t).symm.toLinearMap ∘ₗ
    ((LinearMap.fst ℤ _ _ + LinearMap.snd ℤ _ _).prod
      (Φ.mulVecLin ∘ₗ (LinearMap.fst ℤ _ _ - LinearMap.snd ℤ _ _)))

omit [DecidableEq ι] in
theorem splitEquiv_freeMap (t : Space) (Φ : Matrix (Plane × ι) (Plane × ι) ℤ)
    (p : (Plane × ι → ℤ) × (Plane × ι → ℤ)) :
    splitEquiv ℤ t (freeMap t Φ p) = (p.1 + p.2, Φ *ᵥ (p.1 - p.2)) := by
  simp [freeMap]

theorem freeMap_mem (hA : HyperplaneMatricesInvertible A) (ht : t ≠ 0)
    (p : (Plane × ι → ℤ) × (Plane × ι → ℤ)) :
    freeMap t (intLift (transitionMatrix A t)) p ∈ latticeOfMatrix A := by
  rw [mem_latticeOfMatrix_iff_split hA ht, splitEquiv_freeMap]
  simp only
  rw [reduce_mulVec, intLift_map (isUnit_transitionMatrix hA ht)]
  congr 1
  funext k
  have h2 : ∀ a b : ZMod 2, a - b = a + b := by decide
  simp only [Pi.sub_apply, Pi.add_apply, Int.cast_sub, Int.cast_add]
  exact h2 _ _

theorem freeMap_injective {Φ : Matrix (Plane × ι) (Plane × ι) ℤ} (hΦ : Φ.det = 1) :
    Function.Injective (freeMap t Φ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro p hp
  have h := congrArg (splitEquiv ℤ t) hp
  rw [splitEquiv_freeMap, map_zero] at h
  have h1 : p.1 + p.2 = 0 := congrArg Prod.fst h
  have h2 : Φ *ᵥ (p.1 - p.2) = 0 := congrArg Prod.snd h
  have hu : IsUnit Φ.det := by rw [hΦ]; exact isUnit_one
  have h3 : p.1 - p.2 = 0 := by
    have := congrArg (fun v => Φ⁻¹ *ᵥ v) h2
    simp only [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec, mulVec_zero] at this
    exact this
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · have a := congrFun h1 k
    have b := congrFun h3 k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at a b
    simp only [Prod.fst_zero, Pi.zero_apply]
    omega
  · have a := congrFun h1 k
    have b := congrFun h3 k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at a b
    simp only [Prod.snd_zero, Pi.zero_apply]
    omega

theorem exists_freeMap_eq (hA : HyperplaneMatricesInvertible A) (ht : t ≠ 0) (X : Space × ι → ℤ)
    (hX : X ∈ latticeOfMatrix A) :
    ∃ p, freeMap t (intLift (transitionMatrix A t)) p = X := by
  rw [mem_latticeOfMatrix_iff_split hA ht] at hX
  have hφ := isUnit_transitionMatrix hA ht
  set Φ := intLift (transitionMatrix A t) with hΦdef
  have hΦ : Φ.det = 1 := intLift_det hφ
  have hmap : Φ.map (Int.castRingHom (ZMod 2)) = transitionMatrix A t := intLift_map hφ
  have hu : IsUnit Φ.det := by rw [hΦ]; exact isUnit_one
  set x := (splitEquiv ℤ t X).1 with hx
  set y := (splitEquiv ℤ t X).2 with hy
  set z := Φ⁻¹ *ᵥ y with hz
  have hinv : (Φ⁻¹).map (Int.castRingHom (ZMod 2)) = (transitionMatrix A t)⁻¹ := by
    rw [← hmap]
    symm
    apply Matrix.inv_eq_right_inv
    rw [← Matrix.map_mul, mul_nonsing_inv _ hu, Matrix.map_one _ (map_zero _) (map_one _)]
  have hφd := (Matrix.isUnit_iff_isUnit_det _).1 hφ
  have hzx : (fun k => (z k : ZMod 2)) = (fun k => (x k : ZMod 2)) := by
    rw [hz, reduce_mulVec, hinv, hX, mulVec_mulVec, nonsing_inv_mul _ hφd, one_mulVec]
  have hdiv : ∀ k, (2 : ℤ) ∣ x k - z k := by
    intro k
    have h := congrFun hzx k
    have h' : ((x k - z k : ℤ) : ZMod 2) = 0 := by
      push_cast
      rw [h, sub_self]
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (x k - z k) 2).1 h'
  refine ⟨(z + fun k => (x k - z k) / 2, fun k => (x k - z k) / 2), ?_⟩
  apply (splitEquiv ℤ t).injective
  rw [splitEquiv_freeMap]
  refine Prod.ext (funext fun k => ?_) ?_
  · have := hdiv k
    simp only [Pi.add_apply]
    rw [← hx]
    omega
  · simp only [add_sub_cancel_right]
    rw [hz, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec, hy]

noncomputable def freeEquiv (A : Matrix (Plane × ι) (Plane × ι) (ZMod 2)) (t : Space)
    (hA : HyperplaneMatricesInvertible A) (ht : t ≠ 0) :
    ((Plane × ι → ℤ) × (Plane × ι → ℤ)) ≃ₗ[ℤ] latticeOfMatrix A :=
  LinearEquiv.ofBijective
    ((freeMap t (intLift (transitionMatrix A t))).codRestrict (latticeOfMatrix A)
      (freeMap_mem hA ht))
    ⟨fun p q h => freeMap_injective (intLift_det (isUnit_transitionMatrix hA ht))
        (congrArg Subtype.val h),
      fun X => by
        obtain ⟨p, hp⟩ := exists_freeMap_eq hA ht X X.2
        exact ⟨p, Subtype.ext hp⟩⟩

theorem freeEquiv_apply_coe (hA : HyperplaneMatricesInvertible A) (ht : t ≠ 0)
    (p : (Plane × ι → ℤ) × (Plane × ι → ℤ)) :
    ((freeEquiv A t hA ht p : latticeOfMatrix A) : Space × ι → ℤ) =
      freeMap t (intLift (transitionMatrix A t)) p := rfl

noncomputable def freeBasis (A : Matrix (Plane × ι) (Plane × ι) (ZMod 2)) (t : Space)
    (hA : HyperplaneMatricesInvertible A) (ht : t ≠ 0) :
    Module.Basis ((Plane × ι) ⊕ (Plane × ι)) ℤ (latticeOfMatrix A) :=
  ((Pi.basisFun ℤ (Plane × ι)).prod (Pi.basisFun ℤ (Plane × ι))).map (freeEquiv A t hA ht)

omit [Fintype ι] [DecidableEq ι] in
theorem splitEquiv_signRepresentation (ht : t ≠ 0) (g : Multiplicative (Fin 3 → ZMod 2))
    (hg : toSpace g = t) (X : Space × ι → ℤ) :
    splitEquiv ℤ t (signRepresentation g X) =
      ((splitEquiv ℤ t X).1, -(splitEquiv ℤ t X).2) := by
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · rw [splitEquiv_apply_fst, signRepresentation_apply, hg, dot_coordinateMap t ht, sign_zero,
      one_mul, splitEquiv_apply_fst]
  · simp only [splitEquiv_apply_snd, signRepresentation_apply, hg, dot_coordinateMap t ht,
      sign_one, Pi.neg_apply, neg_one_mul]

omit [DecidableEq ι] in
theorem signRepresentation_freeMap (ht : t ≠ 0) (g : Multiplicative (Fin 3 → ZMod 2))
    (hg : toSpace g = t) (Φ : Matrix (Plane × ι) (Plane × ι) ℤ)
    (p : (Plane × ι → ℤ) × (Plane × ι → ℤ)) :
    signRepresentation g (freeMap t Φ p) = freeMap t Φ (p.2, p.1) := by
  apply (splitEquiv ℤ t).injective
  rw [splitEquiv_signRepresentation ht g hg, splitEquiv_freeMap, splitEquiv_freeMap]
  refine Prod.ext (add_comm _ _) ?_
  simp only
  rw [← mulVec_neg, neg_sub]

theorem latticeRepresentation_freeBasis (hA : HyperplaneMatricesInvertible A) (ht : t ≠ 0)
    (g : Multiplicative (Fin 3 → ZMod 2)) (hg : toSpace g = t) (j : (Plane × ι) ⊕ (Plane × ι)) :
    latticeRepresentation A g (freeBasis A t hA ht j) = freeBasis A t hA ht j.swap := by
  apply Subtype.ext
  rw [latticeRepresentation_apply_coe]
  rcases j with k | k
  · simp only [freeBasis, Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inl,
      Function.comp_apply, Sum.swap_inl, Sum.elim_inr, freeEquiv_apply_coe]
    rw [signRepresentation_freeMap ht g hg]
    rfl
  · simp only [freeBasis, Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inl,
      Function.comp_apply, Sum.swap_inr, Sum.elim_inr, freeEquiv_apply_coe]
    rw [signRepresentation_freeMap ht g hg]
    rfl

end B0136
