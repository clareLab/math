module

public import B0176.Rank.InnerRank
public import B0176.Series.Kernel
public import B0176.Series.WeakDimension
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

noncomputable section

namespace B0176

open Matrix

universe u v w

theorem weakDimensionLETwo_of_hasFreeRightKernels {S : Type u} [Ring S]
    (h : HasFreeRightKernels S) : WeakDimensionLETwo S := by
  intro a b A m n Z R hAZ hZR
  obtain ⟨l, U, ⟨hAU, hspan⟩, hind⟩ := h A
  have hcol : ∀ t : Fin m, ∃ d : Mat S l 1, Matrix.of (fun i (_ : Fin 1) => Z i t) = U * d :=
    fun t => hspan _ (by
      refine Matrix.ext fun i k => ?_
      have := congrFun (congrFun hAZ i) t
      simpa [Matrix.mul_apply] using this)
  choose d hd using hcol
  let D : Mat S l m := Matrix.of fun j t => d t j 0
  have hZ : Z = U * D := by
    refine Matrix.ext fun i t => ?_
    have := congrFun (congrFun (hd t) i) 0
    simpa [Matrix.mul_apply, D] using this
  refine ⟨l, U, D, hAU, hZ, ?_⟩
  refine Matrix.ext fun j s => ?_
  have h1 := hind (Matrix.of fun j (_ : Fin 1) => (D * R) j s) (by
    refine Matrix.ext fun i k => ?_
    have h2 : (U * (D * R)) i s = 0 := by
      rw [← Matrix.mul_assoc, ← hZ, hZR, Matrix.zero_apply]
    simpa [Matrix.mul_apply] using h2)
  have := congrFun (congrFun h1 j) 0
  simpa using this

namespace Series

theorem not_weakDimensionLEZero_of_letter {B : Type u} {X : Type w} [Ring B] [Nontrivial B]
    (x : X) : ¬ WeakDimensionLEZero (Series B X) := by
  intro h
  obtain ⟨D, hD⟩ := h (Matrix.of fun (_ _ : Fin 1) => letter (B := B) x)
  have h1 := congrFun (congrFun hD 0) 0
  simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Matrix.of_apply] at h1
  have h2 := congrArg (fun f : Series B X => f.coeff [x]) h1
  simp only [coeff_mul_letter_singleton, coeff_letter_mul_nil] at h2
  have h3 : (letter (B := B) x).coeff [x] = 1 := by simp [letter]
  rw [h3] at h2
  exact zero_ne_one h2

variable {K : Type u} [Field K] {X : Type w}

theorem exists_kernel_complement {a b : ℕ} (A : Mat (Series K X) a b) :
    ∃ (l k : ℕ) (U : Mat (Series K X) b l) (W : Mat (Series K X) b k)
      (Y : Mat (Series K X) k b), l + k = b ∧ A * U = 0 ∧
      (∀ y, A *ᵥ y = 0 → ∃ f, y = U *ᵥ f) ∧ (∀ g, (A * W) *ᵥ g = 0 → g = 0) ∧
      A = A * W * Y := by
  obtain ⟨l, U, hAU, hgen, hind⟩ := exists_kernel_basis A
  set U0 := coeffMatrix U []
  let col : Fin l → Fin b → K := fun j i => U0 i j
  have hli : LinearIndependent K col := Fintype.linearIndependent_iff.mpr fun g hg i =>
    congrFun (hind g (by rw [mulVec_eq_sum_smul]; exact hg)) i
  let V0 : Submodule K (Fin b → K) := Submodule.span K (Set.range col)
  obtain ⟨W0, hc⟩ := Submodule.exists_isCompl V0
  have hrank := Submodule.finrank_add_eq_of_isCompl hc
  rw [Module.finrank_fin_fun, finrank_span_eq_card hli, Fintype.card_fin] at hrank
  set k := Module.finrank K W0
  let wb : Module.Basis (Fin k) K W0 := Module.finBasis K W0
  let W : Mat (Series K X) b k := Matrix.of fun i j => C ((wb j : Fin b → K) i)
  let M : Mat (Series K X) b (l + k) := Matrix.of fun i => Fin.append (U i) (W i)
  have hMl : ∀ i j, M i (Fin.castAdd k j) = U i j := fun i j => Fin.append_left _ _ _
  have hMr : ∀ i j, M i (Fin.natAdd l j) = W i j := fun i j => Fin.append_right _ _ _
  have hW0 : ∀ i j, (W i j).coeff [] = (wb j : Fin b → K) i := fun i j => by
    simp [W, coeff_C]
  have hM0 : ∀ d : Fin (l + k) → K, coeffMatrix M [] *ᵥ d =
      (∑ j, d (Fin.castAdd k j) • col j) + ∑ j, d (Fin.natAdd l j) • (wb j : Fin b → K) := by
    intro d
    rw [mulVec_eq_sum_smul, Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      funext i
      simp [coeffMatrix, hMl, col, U0]
    · refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      funext i
      simp only [coeffMatrix, Matrix.of_apply, hMr]
      exact hW0 i j
  have hsurj : ∀ e : Fin b → K, ∃ d, coeffMatrix M [] *ᵥ d = e := by
    intro e
    have he : e ∈ V0 ⊔ W0 := by rw [hc.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp he
    obtain ⟨c, hcy⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hy
    refine ⟨Fin.append c fun j => wb.repr ⟨z, hz⟩ j, ?_⟩
    rw [hM0]
    simp only [Fin.append_left, Fin.append_right]
    rw [hcy]
    congr 1
    have h := congrArg Subtype.val (wb.sum_repr ⟨z, hz⟩)
    rw [Submodule.coe_sum] at h
    simpa using h
  have hMinj : ∀ d : Fin (l + k) → K, coeffMatrix M [] *ᵥ d = 0 → d = 0 := by
    intro d hd
    rw [hM0] at hd
    set v1 := ∑ j, d (Fin.castAdd k j) • col j
    set v2 := ∑ j, d (Fin.natAdd l j) • (wb j : Fin b → K)
    have hv1 : v1 ∈ V0 := Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hv2 : v2 ∈ W0 := Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (wb j).2
    have hv : v1 = -v2 := eq_neg_of_add_eq_zero_left hd
    have h1 : v1 ∈ V0 ⊓ W0 := ⟨hv1, by rw [hv]; exact W0.neg_mem hv2⟩
    rw [hc.inf_eq_bot, Submodule.mem_bot] at h1
    have h2 : v2 = 0 := by rw [h1, zero_eq_neg] at hv; exact hv
    have hd1 := Fintype.linearIndependent_iff.mp hli _ h1
    have hd2 : ∀ j, d (Fin.natAdd l j) = 0 := by
      have h3 : ∑ j, d (Fin.natAdd l j) • wb j = 0 := by
        apply Subtype.ext
        rw [Submodule.coe_sum]
        simpa using h2
      exact Fintype.linearIndependent_iff.mp wb.linearIndependent _ h3
    funext j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · exact hd1 j
    · exact hd2 j
  have hone : ∀ t : Fin b, ∃ f, (fun i => (1 : Mat (Series K X) b b) i t) = M *ᵥ f :=
    fun t => exists_eq_mulVec_of_surjective M hsurj _
  choose f hf using hone
  let Y' : Mat (Series K X) (l + k) b := Matrix.of fun j t => f t j
  have hMY : M * Y' = 1 := by
    refine Matrix.ext fun i t => ?_
    have := congrFun (hf t) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Y'] using this.symm
  let Y : Mat (Series K X) k b := Matrix.of fun j t => Y' (Fin.natAdd l j) t
  refine ⟨l, k, U, W, Y, hrank, hAU, hgen, ?_, ?_⟩
  · intro g hg
    rw [← Matrix.mulVec_mulVec] at hg
    obtain ⟨h, hh⟩ := hgen _ hg
    have hz : M *ᵥ Fin.append (-h) g = 0 := by
      funext i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
        hMl, hMr, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, Pi.zero_apply]
      have := congrFun hh i
      simp only [Matrix.mulVec, dotProduct] at this
      rw [← this]
      exact neg_add_cancel _
    have h0 := eq_zero_of_mulVec_eq_zero M hMinj hz
    funext j
    have := congrFun h0 (Fin.natAdd l j)
    rwa [Fin.append_right] at this
  · have hAM : ∀ i j, (A * M) i (Fin.castAdd k j) = 0 := fun i j => by
      have := congrFun (congrFun hAU i) j
      simpa [Matrix.mul_apply, hMl] using this
    have hAM' : ∀ i j, (A * M) i (Fin.natAdd l j) = (A * W) i j := fun i j => by
      simp [Matrix.mul_apply, hMr]
    calc A = A * (M * Y') := by rw [hMY, Matrix.mul_one]
      _ = A * W * Y := by
        rw [← Matrix.mul_assoc]
        refine Matrix.ext fun i t => ?_
        rw [Matrix.mul_apply, Fin.sum_univ_add]
        simp only [hAM, zero_mul, Finset.sum_const_zero, zero_add, hAM', Matrix.mul_apply]
        rfl

theorem isSylvesterDomain : IsSylvesterDomain (Series K X) := by
  refine ⟨⟨0, 1, fun h => ?_⟩, fun {a b c} P Q hPQ => ?_⟩
  · have h1 := congrArg (fun f : Series K X => f.coeff []) h
    simp [coeff_one] at h1
  · obtain ⟨l, k, U, W, Y, hlk, _, hgen, _, hP⟩ := exists_kernel_complement P
    have hcol : ∀ t : Fin c, ∃ f, (fun i => Q i t) = U *ᵥ f := fun t => hgen _ (by
      funext r
      have := congrFun (congrFun hPQ r) t
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this)
    choose f hf using hcol
    have hQ : Q = U * Matrix.of fun j t => f t j := by
      refine Matrix.ext fun i t => ?_
      have := congrFun (hf t) i
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
    have h1 := innerRank_le_of_eq_mul _ _ hQ
    have h2 := innerRank_le_of_eq_mul _ _ hP
    omega

theorem exists_eq_mul_injective {m n : ℕ} (A : Mat (Series K X) m n) :
    ∃ (U : Mat (Series K X) m (innerRank A)) (V : Mat (Series K X) (innerRank A) n),
      A = U * V ∧ ∀ u, U *ᵥ u = 0 → u = 0 := by
  have hmem : innerRank A ∈ {r : ℕ | ∃ (P : Mat (Series K X) m r) (Q : Mat (Series K X) r n),
      A = P * Q} := Nat.sInf_mem ⟨n, A, 1, (Matrix.mul_one A).symm⟩
  obtain ⟨U, V, hUV⟩ := hmem
  refine ⟨U, V, hUV, fun u hu => ?_⟩
  obtain ⟨l, k, Z, W, Y, hlk, _, hgen, _, hU⟩ := exists_kernel_complement U
  have h1 : U * V = U * W * (Y * V) := by
    conv_lhs => rw [hU]
    simp only [Matrix.mul_assoc]
  have hle : innerRank A ≤ k := innerRank_le_of_eq_mul (U * W) (Y * V) (hUV.trans h1)
  have hl : l = 0 := by omega
  subst hl
  obtain ⟨g, hg⟩ := hgen u hu
  rw [hg]
  funext i
  simp [Matrix.mulVec, dotProduct]

theorem weakDimensionLEOne : WeakDimensionLEOne (Series K X) := by
  intro a b A m n Z R hZR
  obtain ⟨l, k, U, W, Y, _, _, _, hinj, hA⟩ := exists_kernel_complement A
  refine ⟨k, W, Y * Z, ?_, ?_⟩
  · conv_lhs => rw [hA]
    simp only [Matrix.mul_assoc]
  · have e : A * W * (Y * Z * R) = 0 := by
      rw [← hZR]
      conv_rhs => rw [hA]
      simp only [Matrix.mul_assoc]
    refine Matrix.ext fun j s => ?_
    have h1 := hinj (fun j => (Y * Z * R) j s) (by
      funext i
      have := congrFun (congrFun e i) s
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this)
    exact congrFun h1 j

end Series

end B0176
