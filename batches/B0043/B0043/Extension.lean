module

public import B0043.Rank
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Combinatorics.Nullstellensatz
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace B0043

open Finset Matrix Function Statements

noncomputable section

variable {p : ℕ} {K F L I : Type*}

def genericSlice [CommRing K] [Fintype I] [DecidableEq I] (S : Tensor p I K) (i j : Fin p) :
    Matrix I I (MvPolynomial (Fin p × I) K) :=
  sliceMatrix (MvPolynomial.C ∘ S) i j fun k c => MvPolynomial.X (k, c)

theorem aeval_genericSlice [Field K] [Field L] [Algebra K L] [Fintype I] [DecidableEq I]
    (S : Tensor p I K) (i j : Fin p) (u : Fin p → I → L) (a b : I) :
    MvPolynomial.aeval (fun v : Fin p × I => u v.1 v.2) (genericSlice S i j a b) =
      sliceMatrix (algebraMap K L ∘ S) i j u a b := by
  simp only [genericSlice, sliceMatrix, contract, Function.comp_apply, of_apply, map_sum, map_mul,
    map_prod, MvPolynomial.aeval_C]
  refine sum_congr rfl fun x _ =>
    congrArg (algebraMap K L (S x) * ·) (prod_congr rfl fun k _ => ?_)
  rcases eq_or_ne k j with rfl | hkj
  · by_cases h : x k = b <;> simp [h]
  rcases eq_or_ne k i with rfl | hki
  · by_cases h : x k = a <;> simp [h, hkj]
  · simp [hki, hkj]

theorem degreeOf_genericSlice_le [Field K] [Fintype I] [DecidableEq I] (S : Tensor p I K)
    (i j : Fin p) (a b : I) (v : Fin p × I) : (genericSlice S i j a b).degreeOf v ≤ 1 := by
  simp only [genericSlice, sliceMatrix, contract, Function.comp_apply, of_apply]
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun x _ => ?_)
  refine (MvPolynomial.degreeOf_C_mul_le _ _ _).trans
    ((MvPolynomial.degreeOf_prod_le _ _ _).trans ?_)
  refine (sum_le_sum fun k _ => (?_ : _ ≤ if k = v.1 then 1 else 0)).trans_eq (by simp)
  rcases eq_or_ne k j with rfl | hkj
  · by_cases h : x k = b <;> simp [h]
  rcases eq_or_ne k i with rfl | hki
  · by_cases h : x k = a <;> simp [h, hkj]
  by_cases hv : v = (k, x k)
  · subst hv
    simp [hki, hkj]
  · simp [hki, hkj, hv, MvPolynomial.degreeOf_X]

theorem degreeOf_det_le {R σ : Type*} [CommRing R] {r : ℕ}
    (M : Matrix (Fin r) (Fin r) (MvPolynomial σ R)) (v : σ)
    (h : ∀ a b, (M a b).degreeOf v ≤ 1) : M.det.degreeOf v ≤ r := by
  rw [Matrix.det_apply']
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun π _ => ?_)
  rw [← map_intCast (MvPolynomial.C : R →+* MvPolynomial σ R)]
  refine (MvPolynomial.degreeOf_C_mul_le _ _ _).trans
    ((MvPolynomial.degreeOf_prod_le _ _ _).trans ?_)
  exact (sum_le_sum fun k _ => h _ _).trans_eq (by simp)

theorem aeval_det_genericSlice [Field K] [Field L] [Algebra K L] [Fintype I] [DecidableEq I]
    (S : Tensor p I K) (i j : Fin p) {r : ℕ} (e₁ e₂ : Fin r → I) (u : Fin p → I → L) :
    MvPolynomial.aeval (fun v : Fin p × I => u v.1 v.2) ((genericSlice S i j).submatrix e₁ e₂).det =
      ((sliceMatrix (algebraMap K L ∘ S) i j u).submatrix e₁ e₂).det := by
  rw [AlgHom.map_det]
  congr 1
  ext a b
  exact aeval_genericSlice S i j u (e₁ a) (e₂ b)

theorem exists_rank_le_sliceMatrix [Field K] [Field F] [Field L] [Algebra K F] [Algebra K L]
    [Fintype I] [DecidableEq I] (S : Tensor p I K) (i j : Fin p) (w : Fin p → I → F)
    (Λ : Finset L) (hΛ : (sliceMatrix (algebraMap K F ∘ S) i j w).rank < Λ.card) :
    ∃ u : Fin p → I → L, (sliceMatrix (algebraMap K F ∘ S) i j w).rank ≤
      (sliceMatrix (algebraMap K L ∘ S) i j u).rank := by
  classical
  obtain ⟨e₁, e₂, hdet⟩ := exists_minor (sliceMatrix (algebraMap K F ∘ S) i j w)
  have hP : MvPolynomial.map (algebraMap K L) ((genericSlice S i j).submatrix e₁ e₂).det ≠ 0 := by
    intro h0
    apply hdet
    rw [← aeval_det_genericSlice S i j e₁ e₂ w,
      MvPolynomial.map_injective _ (algebraMap K L).injective (h0.trans (map_zero _).symm),
      map_zero]
  have hdeg (v) : (MvPolynomial.map (algebraMap K L)
      ((genericSlice S i j).submatrix e₁ e₂).det).degreeOf v < Λ.card := by
    refine lt_of_le_of_lt ?_ ((degreeOf_det_le ((genericSlice S i j).submatrix e₁ e₂) v
      fun a b => degreeOf_genericSlice_le S i j (e₁ a) (e₂ b) v).trans_lt hΛ)
    rw [MvPolynomial.degreeOf_def, MvPolynomial.degreeOf_def]
    exact Multiset.count_le_of_le _ MvPolynomial.degrees_map_le
  by_contra! hno
  refine hP (MvPolynomial.eq_zero_of_eval_zero_at_prod_finset _ (fun _ => Λ) hdeg fun y _ => ?_)
  have hy : MvPolynomial.aeval y ((genericSlice S i j).submatrix e₁ e₂).det =
      ((sliceMatrix (algebraMap K L ∘ S) i j fun k c => y (k, c)).submatrix e₁ e₂).det :=
    aeval_det_genericSlice S i j e₁ e₂ fun k c => y (k, c)
  rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def, hy]
  by_contra hne
  exact (hno fun k c => y (k, c)).not_ge (le_rank_of_minor _ e₁ e₂ hne)

theorem exists_le_rank_pow_of_card [Field K] [Field F] [Algebra K F] [Fintype I] [DecidableEq I]
    (S : Tensor p I K) (i j : Fin p) (w : Fin p → I → F) (Λ : Finset K)
    (hΛ : (sliceMatrix (algebraMap K F ∘ S) i j w).rank < Λ.card) (M : ℕ) :
    ∃ v : Fin p → (Fin M → I) → K, (sliceMatrix (algebraMap K F ∘ S) i j w).rank ^ M ≤
      (sliceMatrix (tensorPower S M) i j v).rank := by
  obtain ⟨u, hu⟩ := exists_rank_le_sliceMatrix S i j w Λ hΛ
  refine ⟨fun k y => ∏ t, u k (y t), ?_⟩
  rw [sliceMatrix_tensorPower, B0028.rank_kroneckerPow]
  exact Nat.pow_le_pow_left hu M

theorem single_map [CommSemiring K] [CommSemiring L] [DecidableEq I] (f : K →+* L) (A a : I) :
    Pi.single (M := fun _ => L) A 1 a = f (Pi.single (M := fun _ => K) A 1 a) := by
  rw [Pi.single_apply, Pi.single_apply]
  split_ifs <;> simp

theorem contract_expand {τ : Fin p → Type*} [CommRing K] [CommRing L] [Algebra K L] [Fintype I]
    (T : (k : Fin p) → Finset (τ k)) (c : (k : Fin p) → τ k → L)
    (V : (k : Fin p) → τ k → I → K) (X : Tensor p I K) (w : Fin p → I → L)
    (hw : ∀ k a, w k a = ∑ t ∈ T k, c k t * algebraMap K L (V k t a)) :
    contract (algebraMap K L ∘ X) w = ∑ t ∈ Fintype.piFinset T, (∏ k, c k (t k)) *
      algebraMap K L (contract X fun k => V k (t k)) := by
  simp only [contract, Function.comp_apply, hw, prod_univ_sum, mul_sum, map_sum, map_mul, map_prod]
  conv_lhs => rw [sum_comm]
  refine sum_congr rfl fun t _ => sum_congr rfl fun x _ => ?_
  rw [prod_mul_distrib]
  ring

def basisIndices (i j : Fin p) (d : ℕ) (hd : 0 < d) (k : Fin p) : Finset (Fin d) :=
  if k ∈ ({i, j} : Finset (Fin p)) then {⟨0, hd⟩} else univ

theorem rank_sliceMatrix_le_sum [Field K] [Field L] [Algebra K L] [Fintype I] [DecidableEq I]
    (X : Tensor p I K) {i j : Fin p} (hij : i ≠ j) {d : ℕ} (β : Module.Basis (Fin d) K L)
    (hd : 0 < d) (U : Fin p → I → L) :
    (sliceMatrix (algebraMap K L ∘ X) i j U).rank ≤
      ∑ t ∈ Fintype.piFinset (basisIndices i j d hd),
        (sliceMatrix X i j fun k x => β.repr (U k x) (t k)).rank := by
  classical
  have key : sliceMatrix (algebraMap K L ∘ X) i j U =
      ∑ t ∈ Fintype.piFinset (basisIndices i j d hd),
        (∏ k, if k ∈ ({i, j} : Finset (Fin p)) then 1 else β (t k)) •
          (sliceMatrix X i j fun k x => β.repr (U k x) (t k)).map (algebraMap K L) := by
    ext A B
    rw [Matrix.sum_apply]
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    have hw (k : Fin p) (a : I) : update (update U i (Pi.single A 1)) j (Pi.single B 1) k a =
        ∑ t ∈ basisIndices i j d hd k, (if k ∈ ({i, j} : Finset (Fin p)) then 1 else β t) *
          algebraMap K L (if k = j then Pi.single (M := fun _ => K) B 1 a
            else if k = i then Pi.single (M := fun _ => K) A 1 a else β.repr (U k a) t) := by
      by_cases hk : k ∈ ({i, j} : Finset (Fin p))
      · rw [basisIndices, ite_eq_left hk, sum_singleton, ite_eq_left hk, one_mul]
        rcases eq_or_ne k j with rfl | hkj
        · rw [update_self, ite_eq_left rfl, single_map (algebraMap K L)]
        · obtain rfl : k = i := by simpa [hkj] using hk
          rw [update_of_ne hkj, update_self, ite_eq_right hkj, ite_eq_left rfl,
            single_map (algebraMap K L)]
      · have hki : k ≠ i := fun h => hk (by simp [h])
        have hkj : k ≠ j := fun h => hk (by simp [h])
        rw [update_of_ne hkj, update_of_ne hki]
        simp only [basisIndices, hk, hki, hkj, ↓reduceIte]
        conv_lhs => rw [← β.sum_repr (U k a)]
        exact sum_congr rfl fun t _ => by rw [Algebra.smul_def, mul_comm]
    rw [show sliceMatrix (algebraMap K L ∘ X) i j U A B = contract (algebraMap K L ∘ X)
        (update (update U i (Pi.single A 1)) j (Pi.single B 1)) from rfl,
      contract_expand (basisIndices i j d hd)
        (fun k t => if k ∈ ({i, j} : Finset (Fin p)) then 1 else β t)
        (fun k t a => if k = j then Pi.single (M := fun _ => K) B 1 a
          else if k = i then Pi.single (M := fun _ => K) A 1 a else β.repr (U k a) t) X _ hw]
    refine sum_congr rfl fun t _ => ?_
    have h : contract X (fun k a => if k = j then Pi.single (M := fun _ => K) B 1 a
        else if k = i then Pi.single (M := fun _ => K) A 1 a else β.repr (U k a) (t k)) =
        sliceMatrix X i j (fun k x => β.repr (U k x) (t k)) A B := by
      show contract X _ = contract X _
      congr 1
      funext k a
      simp only [update_apply, ite_apply]
    rw [← h]
  rw [key]
  refine (rank_sum_le _ _).trans (sum_le_sum fun t _ => ?_)
  rw [smul_eq_diagonal_mul]
  exact (rank_mul_le_right _ _).trans (rank_map _ _).le

theorem exists_le_rank_pow_of_extension [Field K] [Field F] [Algebra K F] [Field L]
    [Algebra K L] [Fintype L] [FiniteDimensional K L] [Fintype I] [DecidableEq I]
    (S : Tensor p I K) {i j : Fin p} (hij : i ≠ j) (w : Fin p → I → F)
    (hcard : (sliceMatrix (algebraMap K F ∘ S) i j w).rank < Fintype.card L)
    (hdim : Module.finrank K L = (sliceMatrix (algebraMap K F ∘ S) i j w).rank)
    (hpos : 1 ≤ (sliceMatrix (algebraMap K F ∘ S) i j w).rank) (M : ℕ) :
    ∃ v : Fin p → (Fin M → I) → K, (sliceMatrix (algebraMap K F ∘ S) i j w).rank ^ M ≤
      (sliceMatrix (algebraMap K F ∘ S) i j w).rank ^ (p - 2) *
        (sliceMatrix (tensorPower S M) i j v).rank := by
  classical
  obtain ⟨u, hu⟩ := exists_rank_le_sliceMatrix S i j w (univ : Finset L) (by rwa [card_univ])
  have hT : algebraMap K L ∘ tensorPower S M = tensorPower (algebraMap K L ∘ S) M := by
    funext x
    simp [tensorPower]
  have hL : (sliceMatrix (algebraMap K L ∘ tensorPower S M) i j
      (fun k y => ∏ t, u k (y t))).rank = (sliceMatrix (algebraMap K L ∘ S) i j u).rank ^ M := by
    rw [hT, sliceMatrix_tensorPower, B0028.rank_kroneckerPow]
  have hd : 0 < Module.finrank K L := by omega
  have hne : (Fintype.piFinset (basisIndices i j (Module.finrank K L) hd)).Nonempty :=
    Fintype.piFinset_nonempty.mpr fun k => by
      unfold basisIndices
      split_ifs
      exacts [singleton_nonempty _, ⟨⟨0, hd⟩, mem_univ _⟩]
  obtain ⟨t₀, -, ht₀⟩ := exists_max_image (Fintype.piFinset (basisIndices i j _ hd))
    (fun t => (sliceMatrix (tensorPower S M) i j
      fun k x => (Module.finBasis K L).repr (∏ s, u k (x s)) (t k)).rank) hne
  have hcardT : (Fintype.piFinset (basisIndices i j _ hd)).card =
      (sliceMatrix (algebraMap K F ∘ S) i j w).rank ^ (p - 2) := by
    rw [Fintype.card_piFinset]
    have h1 (k) : (basisIndices i j (Module.finrank K L) hd k).card =
        if k ∈ ({i, j} : Finset (Fin p))ᶜ then Module.finrank K L else 1 := by
      by_cases hk : k ∈ ({i, j} : Finset (Fin p))
      · rw [basisIndices, ite_eq_left hk, card_singleton, ite_eq_right (notMem_compl.2 hk)]
      · rw [basisIndices, ite_eq_right hk, card_univ, Fintype.card_fin,
          ite_eq_left (mem_compl.2 hk)]
    rw [prod_congr rfl fun k _ => h1 k, prod_ite_mem, univ_inter, prod_const, card_compl,
      card_pair hij, Fintype.card_fin, hdim]
  have hbound := sum_le_card_nsmul _ _ _ ht₀
  rw [hcardT, smul_eq_mul] at hbound
  exact ⟨_, ((Nat.pow_le_pow_left hu M).trans_eq hL.symm).trans
    ((rank_sliceMatrix_le_sum (tensorPower S M) hij (Module.finBasis K L) hd
      fun k y => ∏ t, u k (y t)).trans hbound)⟩

theorem exists_le_rank_pow_of_finite [Field K] [Finite K] [Field F] [Algebra K F] [Fintype I]
    [DecidableEq I] (S : Tensor p I K) {i j : Fin p} (hij : i ≠ j) (w : Fin p → I → F)
    (hpos : 1 ≤ (sliceMatrix (algebraMap K F ∘ S) i j w).rank) (M : ℕ) :
    ∃ v : Fin p → (Fin M → I) → K, (sliceMatrix (algebraMap K F ∘ S) i j w).rank ^ M ≤
      (sliceMatrix (algebraMap K F ∘ S) i j w).rank ^ (p - 2) *
        (sliceMatrix (tensorPower S M) i j v).rank := by
  have : Fact (ringChar K).Prime := ⟨CharP.prime_ringChar K⟩
  have := ringChar.charP K
  have : NeZero (sliceMatrix (algebraMap K F ∘ S) i j w).rank := ⟨by omega⟩
  let : Fintype (FiniteField.Extension K (ringChar K)
      (sliceMatrix (algebraMap K F ∘ S) i j w).rank) := Fintype.ofFinite _
  refine exists_le_rank_pow_of_extension (L := FiniteField.Extension K (ringChar K)
    (sliceMatrix (algebraMap K F ∘ S) i j w).rank) S hij w ?_
    (FiniteField.finrank_extension _ _ _) hpos M
  rw [← Nat.card_eq_fintype_card, FiniteField.natCard_extension]
  exact Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_left (Finite.one_lt_card : 2 ≤ Nat.card K) _)

end

end B0043
