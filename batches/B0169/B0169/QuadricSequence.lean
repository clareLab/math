module

public import Mathlib.Combinatorics.Nullstellensatz
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import B0169.FreeCoordinates
public import B0169.RegularSequence

@[expose] public section

namespace B0169

open MvPolynomial Module Finset RingTheory.Sequence

def slotWeight {ι : Type*} (v : Fin 5 × ι) : Fin 5 → ℕ := Pi.single v.1 1

theorem le_weight_slotWeight {ι : Type*} (d : (Fin 5 × ι) →₀ ℕ) (v : Fin 5 × ι) :
    d v ≤ Finsupp.weight slotWeight d v.1 := by
  classical
  rw [Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply]
  by_cases hv : v ∈ d.support
  · refine le_trans ?_ (Finset.single_le_sum (f := fun u => (d u • slotWeight u) v.1)
      (fun u _ => Nat.zero_le _) hv)
    simp [slotWeight]
  · simp [Finsupp.notMem_support_iff.1 hv]

theorem degreeOf_le_one_of_isWeightedHomogeneous {ι R : Type*} [CommSemiring R]
    {P : MvPolynomial (Fin 5 × ι) R} (hP : IsWeightedHomogeneous slotWeight P fun _ => 1)
    (v : Fin 5 × ι) : P.degreeOf v ≤ 1 := by
  rw [degreeOf_eq_sup]
  refine Finset.sup_le fun d hd => ?_
  have h2 := le_weight_slotWeight d v
  rw [hP (mem_support_iff.1 hd)] at h2
  exact h2

theorem eq_single_of_weight_eq {ι : Type*} {d : (Fin 5 × ι) →₀ ℕ} {m : Fin 5}
    (h : Finsupp.weight slotWeight d = Pi.single m 1) : ∃ k, d = Finsupp.single (m, k) 1 := by
  classical
  have hle : ∀ v, d v ≤ (Pi.single m 1 : Fin 5 → ℕ) v.1 := fun v => by
    have h1 := le_weight_slotWeight d v
    rwa [h] at h1
  have hsum : ∑ u ∈ d.support, d u * slotWeight u m = 1 := by
    have h1 := congrFun h m
    rw [Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply] at h1
    simpa using h1
  obtain ⟨u, hu, hu0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hsum]; exact one_ne_zero)
  have hum : u.1 = m := by
    by_contra hne
    apply hu0
    simp [slotWeight, Ne.symm hne]
  have hdu : d u = 1 := by
    have h1 := hle u
    rw [hum, Pi.single_eq_same] at h1
    have h2 : d u ≠ 0 := fun h0 => hu0 (by rw [h0, zero_mul])
    omega
  refine ⟨u.2, ?_⟩
  have hu' : ((m, u.2) : Fin 5 × ι) = u := Prod.ext hum.symm rfl
  rw [hu']
  ext v
  rcases eq_or_ne v u with rfl | hvu
  · rw [Finsupp.single_eq_same, hdu]
  · have hs0 : Finsupp.single u 1 v = 0 := by simp [Ne.symm hvu]
    rw [hs0]
    by_contra hv
    have hv1 : v.1 = m := by
      by_contra hne
      have h1 := hle v
      rw [Pi.single_eq_of_ne hne] at h1
      omega
    have hvs : v ∈ d.support := Finsupp.mem_support_iff.2 hv
    have h2 : ∑ x ∈ ({u, v} : Finset (Fin 5 × ι)), d x * slotWeight x m ≤
        ∑ x ∈ d.support, d x * slotWeight x m := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Nat.zero_le _
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hu
      · rw [Finset.mem_singleton.1 hx]; exact hvs
    rw [Finset.sum_pair (Ne.symm hvu), hsum, hdu] at h2
    simp only [slotWeight, hum, hv1, Pi.single_eq_same, mul_one] at h2
    omega

theorem weightedHomogeneousComponent_single_eq {ι R : Type*} [Fintype ι] [CommSemiring R]
    (c : MvPolynomial (Fin 5 × ι) R) (m : Fin 5) :
    weightedHomogeneousComponent slotWeight (Pi.single m 1) c =
      ∑ k, C (c.coeff (Finsupp.single (m, k) 1)) * X (m, k) := by
  classical
  ext d
  rw [coeff_weightedHomogeneousComponent, coeff_sum]
  simp only [coeff_C_mul, coeff_X]
  split_ifs with hd
  · obtain ⟨k, rfl⟩ := eq_single_of_weight_eq hd
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'
      have hne : Finsupp.single (m, k') 1 ≠ Finsupp.single (m, k) 1 := fun he =>
        hk' (Prod.ext_iff.1 (Finsupp.single_left_injective one_ne_zero he)).2
      simp [hne]
    · simp
  · symm
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne : Finsupp.single (m, k) 1 ≠ d := by
      rintro rfl
      apply hd
      simp [Finsupp.weight_apply, Finsupp.sum_single_index, slotWeight]
    simp [hne]

theorem weightedHomogeneousComponent_add_mul {σ R M : Type*} [CommSemiring R]
    [AddCancelCommMonoid M] {w : σ → M} {d : M} {q : MvPolynomial σ R}
    (hq : IsWeightedHomogeneous w q d) (m : M) (c : MvPolynomial σ R) :
    weightedHomogeneousComponent w (m + d) (c * q) = weightedHomogeneousComponent w m c * q := by
  classical
  ext e
  rw [coeff_weightedHomogeneousComponent, coeff_mul, coeff_mul]
  split_ifs with he
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [coeff_weightedHomogeneousComponent]
    split_ifs with hx1
    · rfl
    · by_cases hq0 : q.coeff x.2 = 0
      · simp [hq0]
      · exfalso
        apply hx1
        rw [← Finset.mem_antidiagonal.1 hx, map_add, hq hq0] at he
        exact add_right_cancel he
  · symm
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [coeff_weightedHomogeneousComponent]
    split_ifs with hx1
    · by_cases hq0 : q.coeff x.2 = 0
      · simp [hq0]
      · exfalso
        apply he
        rw [← Finset.mem_antidiagonal.1 hx, map_add, hx1, hq hq0]
    · simp

theorem weightedHomogeneousComponent_mul_eq_zero {σ R M : Type*} [CommSemiring R]
    [AddCommMonoid M] {w : σ → M} {d n : M} {q : MvPolynomial σ R}
    (hq : IsWeightedHomogeneous w q d) (hn : ∀ m, m + d ≠ n) (c : MvPolynomial σ R) :
    weightedHomogeneousComponent w n (c * q) = 0 := by
  classical
  ext e
  rw [coeff_weightedHomogeneousComponent]
  split_ifs with he
  · simp only [AddMonoidAlgebra.coeff_zero]
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    by_cases hq0 : q.coeff x.2 = 0
    · simp [hq0]
    · exfalso
      apply hn (Finsupp.weight w x.1)
      rw [← hq hq0, ← map_add, Finset.mem_antidiagonal.1 hx, he]
  · rfl

def complementPair : Fin 10 → Fin 3 → Fin 10 :=
  ![![9, 8, 7], ![9, 6, 5], ![8, 6, 4], ![7, 5, 4], ![9, 3, 2], ![8, 3, 1], ![7, 2, 1],
    ![6, 3, 0], ![5, 2, 0], ![4, 1, 0]]

theorem complementPair_injective :
    ∀ j k k', complementPair j k = complementPair j k' → k = k' := by
  decide

theorem pairFirst_complementPair : ∀ j k,
    pairFirst (complementPair j k) = pairComplement j (pairFst k) ∧
      pairSecond (complementPair j k) = pairComplement j (pairSnd k) := by
  decide

theorem slot_sum_pair : ∀ j : Fin 10,
    (Pi.single (pairFirst j) 1 + Pi.single (pairSecond j) 1 : Fin 5 → ℕ) +
      ∑ t, Pi.single (pairComplement j t) 1 = fun _ => 1 := by
  simp only [Fin.sum_univ_three]
  decide

theorem slot_sum_complementPair : ∀ j k,
    (∑ t, Pi.single (pairComplement j t) 1 : Fin 5 → ℕ) = Pi.single (pairComplement j k) 1 +
      (Pi.single (pairFirst (complementPair j k)) 1 +
        Pi.single (pairSecond (complementPair j k)) 1) := by
  simp only [Fin.sum_univ_three]
  decide

theorem exists_complementPair : ∀ j j',
    (∀ a, (Pi.single (pairFirst j') 1 + Pi.single (pairSecond j') 1 : Fin 5 → ℕ) a ≤
      (∑ t, Pi.single (pairComplement j t) 1 : Fin 5 → ℕ) a) → ∃ k, complementPair j k = j' := by
  simp only [Fin.sum_univ_three]
  decide

variable {F W ι : Type*} [Field F] [AddCommGroup W] [Module F W] [Fintype ι] (e : Basis ι F W)

noncomputable def slotPoint (h : Fin 5 → W) (v : Fin 5 × ι) : F :=
  e.repr (h v.1) v.2

noncomputable def bilinearPolynomial (β : W →ₗ[F] W →ₗ[F] F) (a c : Fin 5) :
    MvPolynomial (Fin 5 × ι) F :=
  ∑ k, ∑ l, C (β (e k) (e l)) * X (a, k) * X (c, l)

noncomputable def multilinearPolynomial (G : (Fin 3 → W) →ₘₗ[F] F) (s : Fin 3 → Fin 5) :
    MvPolynomial (Fin 5 × ι) F :=
  ∑ k : Fin 3 → ι, C (G fun t => e (k t)) * ∏ t, X (s t, k t)

noncomputable def quadricSequence {b : ℕ} (β : Fin b → W →ₗ[F] W →ₗ[F] F) (t : Fin (10 * b)) :
    MvPolynomial (Fin 5 × ι) F :=
  bilinearPolynomial e (β (finProdFinEquiv.symm t).2) (pairFirst (finProdFinEquiv.symm t).1)
    (pairSecond (finProdFinEquiv.symm t).1)

theorem eval_bilinearPolynomial (β : W →ₗ[F] W →ₗ[F] F) (h : Fin 5 → W) (a c : Fin 5) :
    eval (slotPoint e h) (bilinearPolynomial e β a c) = β (h a) (h c) := by
  have ha := e.sum_repr (h a)
  have hc := e.sum_repr (h c)
  conv_rhs => rw [← ha, ← hc]
  simp only [bilinearPolynomial, map_sum, map_mul, eval_C, eval_X, slotPoint, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem eval_multilinearPolynomial (G : (Fin 3 → W) →ₘₗ[F] F) (s : Fin 3 → Fin 5)
    (h : Fin 5 → W) : eval (slotPoint e h) (multilinearPolynomial e G s) = G (h ∘ s) := by
  have hs : h ∘ s = fun t => ∑ k, slotPoint e h (s t, k) • e k :=
    funext fun t => (e.sum_repr (h (s t))).symm
  rw [hs, MultilinearMap.map_sum]
  simp only [MultilinearMap.map_smul_univ, multilinearPolynomial, map_sum, map_mul, eval_C,
    map_prod, eval_X, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem slotPoint_equivFun (x : Fin 5 × ι → F) :
    slotPoint e (fun a => e.equivFun.symm fun k => x (a, k)) = x := by
  funext v
  change e.equivFun (e.equivFun.symm fun k => x (v.1, k)) v.2 = x v
  rw [LinearEquiv.apply_symm_apply]

theorem isWeightedHomogeneous_bilinearPolynomial (β : W →ₗ[F] W →ₗ[F] F) (a c : Fin 5) :
    IsWeightedHomogeneous slotWeight (bilinearPolynomial e β a c)
      (Pi.single a 1 + Pi.single c 1) := by
  refine IsWeightedHomogeneous.sum _ _ _ fun k _ => IsWeightedHomogeneous.sum _ _ _ fun l _ => ?_
  have h := ((isWeightedHomogeneous_C slotWeight (β (e k) (e l))).mul
    (isWeightedHomogeneous_X (R := F) slotWeight (a, k))).mul
      (isWeightedHomogeneous_X (R := F) slotWeight (c, l))
  rwa [zero_add] at h

theorem isWeightedHomogeneous_multilinearPolynomial (G : (Fin 3 → W) →ₘₗ[F] F)
    (s : Fin 3 → Fin 5) :
    IsWeightedHomogeneous slotWeight (multilinearPolynomial e G s) (∑ t, Pi.single (s t) 1) := by
  refine IsWeightedHomogeneous.sum _ _ _ fun k _ => ?_
  have h := (isWeightedHomogeneous_C slotWeight (G fun t => e (k t))).mul
    (IsWeightedHomogeneous.prod univ (fun t => (X (s t, k t) : MvPolynomial _ F))
      (fun t => slotWeight (s t, k t)) fun t _ => isWeightedHomogeneous_X (R := F) slotWeight _)
  rwa [zero_add] at h

theorem eval_sum_quadricSequence_mul {b : ℕ} (β : Fin b → W →ₗ[F] W →ₗ[F] F)
    (G : Fin 10 → Fin b → (Fin 3 → W) →ₘₗ[F] F) (h : Fin 5 → W) :
    eval (slotPoint e h) (∑ t, quadricSequence e β t *
      multilinearPolynomial e (G (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2)
        (pairComplement (finProdFinEquiv.symm t).1)) = pairExpansion β G h := by
  simp only [map_sum, map_mul, quadricSequence, eval_bilinearPolynomial,
    eval_multilinearPolynomial]
  exact (Equiv.sum_comp finProdFinEquiv.symm fun x : Fin 10 × Fin b =>
    β x.2 (h (pairFirst x.1)) (h (pairSecond x.1)) * G x.1 x.2 (h ∘ pairComplement x.1)).trans
      (Fintype.sum_prod_type _)

theorem sum_quadricSequence_mul_eq_zero {b : ℕ} (β : Fin b → W →ₗ[F] W →ₗ[F] F)
    (G : Fin 10 → Fin b → (Fin 3 → W) →ₘₗ[F] F) (hG : ∀ h, pairExpansion β G h = 0) :
    ∑ t, quadricSequence e β t *
      multilinearPolynomial e (G (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2)
        (pairComplement (finProdFinEquiv.symm t).1) = 0 := by
  classical
  have hom : IsWeightedHomogeneous slotWeight (∑ t, quadricSequence e β t *
      multilinearPolynomial e (G (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2)
        (pairComplement (finProdFinEquiv.symm t).1)) fun _ => 1 := by
    refine IsWeightedHomogeneous.sum _ _ _ fun t _ => ?_
    have h := (isWeightedHomogeneous_bilinearPolynomial e (β (finProdFinEquiv.symm t).2)
      (pairFirst (finProdFinEquiv.symm t).1) (pairSecond (finProdFinEquiv.symm t).1)).mul
        (isWeightedHomogeneous_multilinearPolynomial e
          (G (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2)
          (pairComplement (finProdFinEquiv.symm t).1))
    rwa [slot_sum_pair] at h
  refine eq_zero_of_eval_zero_at_prod_finset _ (fun _ => {0, 1}) (fun v => ?_) fun x _ => ?_
  · rw [Finset.card_pair zero_ne_one]
    have := degreeOf_le_one_of_isWeightedHomogeneous hom v
    omega
  · rw [← slotPoint_equivFun e x, eval_sum_quadricSequence_mul, hG]

theorem mem_range_pairSum_of_isWeaklyRegular {b : ℕ} (β : Fin b → W →ₗ[F] W →ₗ[F] F)
    (hreg : IsWeaklyRegular (MvPolynomial (Fin 5 × ι) F)
      (List.ofFn (quadricSequence e β)))
    (G : Fin 10 → Fin b → (Fin 3 → W) →ₘₗ[F] F) (hG : ∀ h, pairExpansion β G h = 0)
    (j : Fin 10) (i : Fin b) : G j i ∈ LinearMap.range (pairSum β) := by
  classical
  have hmem := mem_span_range_of_sum_mul_eq_zero _ _ _ hreg
    (sum_quadricSequence_mul_eq_zero e β G hG) (finProdFinEquiv (j, i))
  simp only [Equiv.symm_apply_apply] at hmem
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 hmem
  have hpoly : multilinearPolynomial e (G j i) (pairComplement j) =
      ∑ x : Fin 10 × Fin b, weightedHomogeneousComponent slotWeight
        (∑ t, Pi.single (pairComplement j t) 1 : Fin 5 → ℕ)
        (c (finProdFinEquiv x) *
          bilinearPolynomial e (β x.2) (pairFirst x.1) (pairSecond x.1)) := by
    have h1 : weightedHomogeneousComponent slotWeight
        (∑ t, Pi.single (pairComplement j t) 1 : Fin 5 → ℕ)
        (multilinearPolynomial e (G j i) (pairComplement j)) =
          multilinearPolynomial e (G j i) (pairComplement j) := by
      have hm : multilinearPolynomial e (G j i) (pairComplement j) ∈
          weightedHomogeneousSubmodule F slotWeight
            (∑ t, Pi.single (pairComplement j t) 1 : Fin 5 → ℕ) := by
        rw [mem_weightedHomogeneousSubmodule]
        exact isWeightedHomogeneous_multilinearPolynomial e (G j i) (pairComplement j)
      simp only [weightedHomogeneousComponent_of_mem hm, ↓reduceIte]
    rw [← h1, ← hc, map_sum, ← Equiv.sum_comp finProdFinEquiv]
    simp only [quadricSequence, Equiv.symm_apply_apply]
  set ℓ : Fin 3 → Fin b → Dual F W := fun k i' => ∑ kk,
    (c (finProdFinEquiv (complementPair j k, i'))).coeff
      (Finsupp.single (pairComplement j k, kk) 1) • e.coord kk with hℓ
  refine ⟨ℓ, MultilinearMap.ext fun y => ?_⟩
  have hinj := (pairComplement_strictMono j).injective
  set h : Fin 5 → W := Function.extend (pairComplement j) y 0
  have hy : ∀ k, h (pairComplement j k) = y k := fun k => hinj.extend_apply y 0 k
  have hcomp : h ∘ pairComplement j = y := funext hy
  have hval : G j i y =
      eval (slotPoint e h) (multilinearPolynomial e (G j i) (pairComplement j)) := by
    rw [eval_multilinearPolynomial, hcomp]
  rw [hval, hpoly, map_sum, Fintype.sum_prod_type]
  have hsub : ∀ f : Fin 10 → F, (∀ j', (∀ k, complementPair j k ≠ j') → f j' = 0) →
      ∑ j', f j' = ∑ k, f (complementPair j k) := by
    intro f hf
    rw [← Finset.sum_image fun k _ k' _ hk => complementPair_injective j k k' hk]
    refine (Finset.sum_subset (Finset.subset_univ _) fun j' _ hj' => hf j' fun k hk => ?_).symm
    exact hj' (Finset.mem_image.2 ⟨k, Finset.mem_univ _, hk⟩)
  rw [hsub]
  · rw [pairSum_apply]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i' _ => ?_
    have hA : eval (slotPoint e h) (∑ kk, C ((c (finProdFinEquiv (complementPair j k, i'))).coeff
        (Finsupp.single (pairComplement j k, kk) 1)) * X (pairComplement j k, kk)) =
          ℓ k i' (y k) := by
      simp only [hℓ, map_sum, map_mul, eval_C, eval_X, slotPoint, hy, LinearMap.coe_sum,
        Finset.sum_apply, LinearMap.smul_apply, Basis.coord_apply, smul_eq_mul]
    rw [slot_sum_complementPair j k,
      weightedHomogeneousComponent_add_mul (isWeightedHomogeneous_bilinearPolynomial e _ _ _),
      weightedHomogeneousComponent_single_eq, map_mul, eval_bilinearPolynomial,
      (pairFirst_complementPair j k).1, (pairFirst_complementPair j k).2, hy, hy, hA]
    exact mul_comm _ _
  · intro j' hj'
    refine Finset.sum_eq_zero fun i' _ => ?_
    rw [weightedHomogeneousComponent_mul_eq_zero (isWeightedHomogeneous_bilinearPolynomial e _ _ _),
      map_zero]
    intro m hm
    obtain ⟨k, hk⟩ := exists_complementPair j j' fun a => by
      rw [← hm, Pi.add_apply]
      exact Nat.le_add_left _ _
    exact hj' k hk

end B0169
