module

public import B0176.Series.Equivalences
public import B0176.Series.Kernel
public import B0176.Coherence.RingEquiv
public import B0176.Valuation.ValuationRing

@[expose] public section

noncomputable section

namespace B0176

open Matrix

universe u v w

variable {K : Type u} [Field K] {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] {v : AddValuation K (WithTop Γ)}

theorem mulVec_succ {b l : ℕ} (U : Matrix (Fin (b + 1)) (Fin l) (integer v))
    (c : Fin l → integer v) (i : Fin b) : (U *ᵥ c) i.succ = (U.submatrix Fin.succ id *ᵥ c) i :=
  rfl

theorem submatrix_succ_mul {b l s : ℕ} (M : Matrix (Fin (b + 1)) (Fin l) (integer v))
    (N : Matrix (Fin l) (Fin s) (integer v)) :
    (M * N).submatrix Fin.succ id = M.submatrix Fin.succ id * N :=
  Matrix.ext fun _ _ => rfl

theorem exists_injective_basis : ∀ (b l : ℕ) (U : Matrix (Fin b) (Fin l) (integer v)),
    ∃ (s : ℕ) (t : Matrix (Fin l) (Fin s) (integer v)), (∀ d, (U * t) *ᵥ d = 0 → d = 0) ∧
      ∀ c, ∃ d, U *ᵥ c = (U * t) *ᵥ d := by
  classical
  intro b
  induction b with
  | zero =>
    intro l U
    refine ⟨0, 0, fun d _ => funext fun j => j.elim0, fun c => ⟨0, funext fun i => i.elim0⟩⟩
  | succ b ih =>
    intro l U
    by_cases hr : ∃ k, U 0 k ≠ 0
    · obtain ⟨k₀, hk₀, hmin⟩ := exists_min_ne_zero v (fun k => U 0 k) hr
      choose q hq using fun k => exists_mul_eq_of_le v hk₀ (hmin k)
      let E : Matrix (Fin l) (Fin l) (integer v) :=
        1 - Matrix.of fun k k' => if k = k₀ then q k' else 0
      have hUE : ∀ i k, (U * E) i k = U i k - U i k₀ * q k := by
        intro i k
        have e : U * E = U - U * Matrix.of fun k k' => if k = k₀ then q k' else 0 := by
          simp only [E, Matrix.mul_sub, Matrix.mul_one]
        rw [e, Matrix.sub_apply, Matrix.mul_apply]
        simp only [Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]
      have hE0 : ∀ k', (U * E) 0 k' = 0 := by
        intro k'
        rw [hUE, mul_comm, hq k', sub_self]
      obtain ⟨s, t', hinj, hspan⟩ := ih l ((U * E).submatrix Fin.succ id)
      let t : Matrix (Fin l) (Fin (s + 1)) (integer v) := Matrix.of fun k j =>
        Fin.cases (if k = k₀ then 1 else 0) (fun j' => (E * t') k j') j
      have ht0 : ∀ i, (U * t) i 0 = U i k₀ := by
        intro i
        simp [t, Matrix.mul_apply]
      have hts : ∀ i j', (U * t) i j'.succ = (U * E * t') i j' := by
        intro i j'
        have e : (U * t) i j'.succ = (U * (E * t')) i j' := by
          simp only [Matrix.mul_apply, t, Matrix.of_apply, Fin.cases_succ]
        rw [e, Matrix.mul_assoc]
      have hmul : ∀ d : Fin (s + 1) → integer v, (U * t) *ᵥ d =
          (fun i => U i k₀ * d 0) + (U * E * t') *ᵥ Fin.tail d := by
        intro d
        funext i
        simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Fin.sum_univ_succ, ht0, hts,
          Fin.tail]
      have hrow0 : ∀ d' : Fin s → integer v, ((U * E * t') *ᵥ d') 0 = 0 := by
        intro d'
        simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, hE0, zero_mul,
          Finset.sum_const_zero]
      refine ⟨s + 1, t, fun d hd => ?_, fun c => ?_⟩
      · have h0 : U 0 k₀ * d 0 = 0 := by
          have := congrFun hd 0
          rw [hmul, Pi.add_apply, hrow0, add_zero] at this
          exact this
        have hd0 : d 0 = 0 := (mul_eq_zero.mp h0).resolve_left hk₀
        have htail : Fin.tail d = 0 := by
          refine hinj _ (funext fun i => ?_)
          have := congrFun hd i.succ
          rw [hmul, Pi.add_apply, hd0, mul_zero, zero_add, mulVec_succ,
            submatrix_succ_mul] at this
          exact this
        funext j
        refine Fin.cases hd0 (fun j' => ?_) j
        exact congrFun htail j'
      · obtain ⟨d', hd'⟩ := hspan c
        refine ⟨Fin.cons (∑ k, q k * c k) d', funext fun i => ?_⟩
        rw [hmul]
        have hc : (U *ᵥ c) i = U i k₀ * (∑ k, q k * c k) + ((U * E) *ᵥ c) i := by
          simp only [Matrix.mulVec, dotProduct, hUE, sub_mul, Finset.sum_sub_distrib,
            Finset.mul_sum, mul_assoc]
          abel
        have hEc : ((U * E) *ᵥ c) i = ((U * E * t') *ᵥ d') i := by
          refine Fin.cases ?_ (fun i' => ?_) i
          · rw [hrow0]
            simp only [Matrix.mulVec, dotProduct, hE0, zero_mul, Finset.sum_const_zero]
          · have := congrFun hd' i'
            rw [mulVec_succ, mulVec_succ, submatrix_succ_mul]
            exact this
        rw [hc, Pi.add_apply, hEc, Fin.cons_zero, Fin.tail_cons]
    · push Not at hr
      obtain ⟨s, t, hinj, hspan⟩ := ih l (U.submatrix Fin.succ id)
      refine ⟨s, t, fun d hd => hinj d (funext fun i => ?_), fun c => ?_⟩
      · have := congrFun hd i.succ
        rw [mulVec_succ, submatrix_succ_mul] at this
        exact this
      · obtain ⟨d, hd⟩ := hspan c
        refine ⟨d, funext fun i => Fin.cases ?_ (fun i' => ?_) i⟩
        · simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, hr]
        · rw [mulVec_succ, mulVec_succ, hd, submatrix_succ_mul]


namespace Series

variable {X : Type w}

theorem hasFreeRightKernels_of_isRightCoherent (h : IsRightCoherent (Series (integer v) X)) :
    HasFreeRightKernels (Series (integer v) X) := by
  intro a b A
  obtain ⟨l, U, hAU, hspan⟩ := h A
  obtain ⟨s, t, hinj, hspan0⟩ := exists_injective_basis b l (coeffMatrix U [])
  let W : Mat (Series (integer v) X) b s := U * Matrix.of fun k j => C (t k j)
  have hW0 : coeffMatrix W [] = coeffMatrix U [] * t := by
    refine Matrix.ext fun i j => ?_
    simp only [W, coeffMatrix, Matrix.of_apply, Matrix.mul_apply, coeff_sum, coeff_mul_C]
  have hAW : A * W = 0 := by
    simp only [W, ← Matrix.mul_assoc, hAU, Matrix.zero_mul]
  have hker : ∀ y : Fin b → Series (integer v) X, A *ᵥ y = 0 → ∃ f, y = W *ᵥ f := by
    intro y hy
    refine exists_eq_mulVec {y | A *ᵥ y = 0} W (fun z hz => ?_) hy
    obtain ⟨f, hf⟩ := hspan (Matrix.of fun i _ => z i) (by
      refine Matrix.ext fun i k => ?_
      have := congrFun hz i
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this)
    have hz0 : coeffVec z [] = coeffMatrix U [] *ᵥ fun k => (f k 0).coeff [] := by
      funext i
      have h1 := congrArg (fun M : Mat (Series (integer v) X) b 1 => (M i 0).coeff []) hf
      simp only [Matrix.of_apply, Matrix.mul_apply, coeff_sum] at h1
      simp only [coeffVec, h1, Matrix.mulVec, dotProduct, coeffMatrix, Matrix.of_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [coeff_mul]
      simp
    obtain ⟨d, hd⟩ := hspan0 (fun k => (f k 0).coeff [])
    refine ⟨d, by rw [hz0, hd, hW0], fun x => ?_⟩
    have h1 : A *ᵥ (z - W *ᵥ fun j => C (d j)) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hAW, Matrix.zero_mulVec, hz, sub_zero]
    have h0 : coeffVec (z - W *ᵥ fun j => C (d j)) [] = 0 := by
      rw [coeffVec_sub, coeffVec_mulVec_C, hz0, hd, hW0, sub_self]
    exact rightQuotient_eq_zero_of_mulVec x h1 h0
  refine ⟨s, W, ⟨hAW, fun y hy => ?_⟩, fun d hd => ?_⟩
  · obtain ⟨f, hf⟩ := hker (fun i => y i 0) (by
      funext k
      have := congrFun (congrFun hy k) 0
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this)
    refine ⟨Matrix.of fun j _ => f j, ?_⟩
    refine Matrix.ext fun i k => ?_
    rw [Subsingleton.elim k 0]
    have := congrFun hf i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  · have h := eq_zero_of_mulVec_eq_zero W (fun e he => hinj e (by rw [← hW0]; exact he))
      (f := fun j => d j 0) (by
        funext i
        have := congrFun (congrFun hd i) 0
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this)
    refine Matrix.ext fun j k => ?_
    rw [Subsingleton.elim k 0]
    exact congrFun h j

theorem hasFreeRightKernels_op_of_isRightCoherent
    (h : IsRightCoherent (Series (integer v) X)ᵐᵒᵖ) :
    HasFreeRightKernels (Series (integer v) X)ᵐᵒᵖ :=
  HasFreeRightKernels.of_ringEquiv reverse
    (hasFreeRightKernels_of_isRightCoherent ((IsRightCoherent.ringEquiv_iff reverse).mpr h))

end Series

end B0176
