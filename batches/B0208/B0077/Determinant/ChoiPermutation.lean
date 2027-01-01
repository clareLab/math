module

public import B0077.Determinant.ChoiOverlap

@[expose] public section

namespace B0077

open Finset Matrix Equiv

section Pairs

variable {n : ℕ} (π : Perm (Fin n))

def pairEquiv : (Fin n ⊕ Fin n → Fin 2) ≃ (Fin n → Fin 2 × Fin 2) where
  toFun w i := (w (Sum.inl i), w (Sum.inr (π i)))
  invFun ζ := Sum.elim (fun i => (ζ i).1) (fun j => (ζ (π.symm j)).2)
  left_inv w := by
    funext j
    rcases j with i | j <;> simp
  right_inv ζ := by
    funext i
    simp

variable (V : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (S : Finset (Fin n))

def pairProduct (w : Fin n ⊕ Fin n → Fin 2) : ℂ := ∏ i, V i (w (Sum.inr (π i))) (w (Sum.inl i))

theorem sum_mul_star_col {V : Matrix (Fin 2) (Fin 2) ℂ} (hV : V ∈ unitaryGroup (Fin 2) ℂ)
    (a a' : Fin 2) : ∑ d, V d a * star (V d a') = if a' = a then 1 else 0 := by
  have h : (Vᴴ * V) a' a = (1 : Matrix (Fin 2) (Fin 2) ℂ) a' a := by
    rw [← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp hV]
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  rw [← h]
  exact Finset.sum_congr rfl fun d _ => by rw [conjTranspose_apply, mul_comm]

theorem sum_mul_star_row {V : Matrix (Fin 2) (Fin 2) ℂ} (hV : V ∈ unitaryGroup (Fin 2) ℂ)
    (b b' : Fin 2) : ∑ c, V b c * star (V b' c) = if b = b' then 1 else 0 := by
  have h : (V * Vᴴ) b b' = (1 : Matrix (Fin 2) (Fin 2) ℂ) b b' := by
    rw [← star_eq_conjTranspose, mem_unitaryGroup_iff.mp hV]
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  rw [← h]
  exact Finset.sum_congr rfl fun c _ => by rw [conjTranspose_apply]

def freeSet : Finset (Fin n) := univ.filter fun i => i ∉ S ∧ π i ∉ S

local notation "cutEquiv" => Equiv.piEquivPiSubtypeProd (· ∈ S.disjSum S)
  (fun _ : Fin n ⊕ Fin n => Fin 2)

def extendRow (u : ∀ _ : {j // j ∈ S.disjSum S}, Fin 2) : Fin n ⊕ Fin n → Fin 2 :=
  (cutEquiv).symm (u, fun _ => 0)

theorem extendRow_apply (u : ∀ _ : {j // j ∈ S.disjSum S}, Fin 2) {j : Fin n ⊕ Fin n}
    (h : j ∈ S.disjSum S) : extendRow S u j = u ⟨j, h⟩ := by
  simp [extendRow, Equiv.piEquivPiSubtypeProd_symm_apply, h]

theorem sum_cut_eq (F G : (Fin n ⊕ Fin n → Fin 2) → ℂ)
    (u u' : ∀ _ : {j // j ∈ S.disjSum S}, Fin 2) :
    ∑ v, F ((cutEquiv).symm (u, v)) * G ((cutEquiv).symm (u', v)) =
      ∑ w, if ((cutEquiv) w).1 = u then
        F w * G ((cutEquiv).symm (u', ((cutEquiv) w).2)) else 0 := by
  rw [← (cutEquiv).symm.sum_comp]
  simp only [Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_ite_eq']
  simp

noncomputable def pairTerm (u u' : ∀ _ : {j // j ∈ S.disjSum S}, Fin 2) (i : Fin n)
    (a : Fin 2 × Fin 2) : ℂ :=
  if (i ∈ S → a.1 = extendRow S u (Sum.inl i)) ∧ (π i ∈ S → a.2 = extendRow S u (Sum.inr (π i)))
  then V i a.2 a.1 * star (V i (if π i ∈ S then extendRow S u' (Sum.inr (π i)) else a.2)
    (if i ∈ S then extendRow S u' (Sum.inl i) else a.1)) else 0

theorem pairProduct_mul_star_eq (u u' : ∀ _ : {j // j ∈ S.disjSum S}, Fin 2)
    (ζ : Fin n → Fin 2 × Fin 2) :
    (if ((cutEquiv) ((pairEquiv π).symm ζ)).1 = u then pairProduct π V ((pairEquiv π).symm ζ) *
      star (pairProduct π V ((cutEquiv).symm (u', ((cutEquiv) ((pairEquiv π).symm ζ)).2)))
      else 0) = ∏ i, pairTerm π V S u u' i (ζ i) := by
  set w := (pairEquiv π).symm ζ with hw
  have hwl : ∀ i, w (Sum.inl i) = (ζ i).1 := fun i => rfl
  have hwr : ∀ i, w (Sum.inr (π i)) = (ζ i).2 := fun i => by simp [hw, pairEquiv]
  have hcond : ((cutEquiv) w).1 = u ↔ ∀ i, (i ∈ S → (ζ i).1 = extendRow S u (Sum.inl i)) ∧
      (π i ∈ S → (ζ i).2 = extendRow S u (Sum.inr (π i))) := by
    constructor
    · intro h i
      constructor
      · intro hi
        have hm : Sum.inl i ∈ S.disjSum S := Finset.inl_mem_disjSum.mpr hi
        rw [extendRow_apply S u hm, ← hwl, ← h]
        rfl
      · intro hi
        have hm : Sum.inr (π i) ∈ S.disjSum S := Finset.inr_mem_disjSum.mpr hi
        rw [extendRow_apply S u hm, ← hwr, ← h]
        rfl
    · intro h
      funext ⟨j, hj⟩
      rcases j with i | k
      · have hi : i ∈ S := Finset.inl_mem_disjSum.mp hj
        have := (h i).1 hi
        rw [extendRow_apply S u hj] at this
        rw [← this]
        rfl
      · have hk : k ∈ S := Finset.inr_mem_disjSum.mp hj
        have := (h (π.symm k)).2 (by simpa using hk)
        simp only [Equiv.apply_symm_apply] at this
        rw [extendRow_apply S u hj] at this
        rw [← this, ← hwr, Equiv.apply_symm_apply]
        rfl
  have hw' : ∀ j, ((cutEquiv).symm (u', ((cutEquiv) w).2)) j =
      if h : j ∈ S.disjSum S then u' ⟨j, h⟩ else w j := by
    intro j
    simp [Equiv.piEquivPiSubtypeProd_symm_apply]
  have hl' : ∀ i, ((cutEquiv).symm (u', ((cutEquiv) w).2)) (Sum.inl i) =
      if i ∈ S then extendRow S u' (Sum.inl i) else (ζ i).1 := by
    intro i
    rw [hw']
    by_cases hi : i ∈ S
    · have hm : Sum.inl i ∈ S.disjSum S := Finset.inl_mem_disjSum.mpr hi
      rw [dite_eq_left hm, ite_eq_left hi, extendRow_apply S u' hm]
    · have hm : Sum.inl i ∉ S.disjSum S := fun h => hi (Finset.inl_mem_disjSum.mp h)
      rw [dite_eq_right hm, ite_eq_right hi, hwl]
  have hr' : ∀ i, ((cutEquiv).symm (u', ((cutEquiv) w).2)) (Sum.inr (π i)) =
      if π i ∈ S then extendRow S u' (Sum.inr (π i)) else (ζ i).2 := by
    intro i
    rw [hw']
    by_cases hi : π i ∈ S
    · have hm : Sum.inr (π i) ∈ S.disjSum S := Finset.inr_mem_disjSum.mpr hi
      rw [dite_eq_left hm, ite_eq_left hi, extendRow_apply S u' hm]
    · have hm : Sum.inr (π i) ∉ S.disjSum S := fun h => hi (Finset.inr_mem_disjSum.mp h)
      rw [dite_eq_right hm, ite_eq_right hi, hwr]
  simp only [pairTerm]
  rw [Finset.prod_ite_zero]
  by_cases hc : ∀ i, (i ∈ S → (ζ i).1 = extendRow S u (Sum.inl i)) ∧
      (π i ∈ S → (ζ i).2 = extendRow S u (Sum.inr (π i)))
  · rw [ite_eq_left (hcond.mpr hc), ite_eq_left fun i _ => hc i, Finset.prod_mul_distrib,
      pairProduct,
      pairProduct, star_prod]
    congr 1
    · exact Finset.prod_congr rfl fun i _ => by rw [hwr, hwl]
    · exact Finset.prod_congr rfl fun i _ => by rw [hl', hr']
  · rw [ite_eq_right fun h => hc (hcond.mp h),
      ite_eq_right fun h => hc fun i => h i (Finset.mem_univ i)]

theorem sum_pairTerm (hV : ∀ i, V i ∈ unitaryGroup (Fin 2) ℂ) (hS : ∀ i ∈ S, π i ∉ S)
    (u u' : ∀ _ : {j // j ∈ S.disjSum S}, Fin 2) (i : Fin n) :
    ∑ a, pairTerm π V S u u' i a = if i ∈ S then
      (if extendRow S u' (Sum.inl i) = extendRow S u (Sum.inl i) then 1 else 0)
      else if π i ∈ S then
        (if extendRow S u (Sum.inr (π i)) = extendRow S u' (Sum.inr (π i)) then 1 else 0)
      else 2 := by
  rw [Fintype.sum_prod_type]
  by_cases hi : i ∈ S
  · have hπ := hS i hi
    simp only [pairTerm, hi, hπ, true_implies, false_implies, and_true, ↓reduceIte]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact sum_mul_star_col (hV i) _ _
  · by_cases hπ : π i ∈ S
    · simp only [pairTerm, hi, hπ, true_implies, false_implies, true_and, ↓reduceIte]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact sum_mul_star_row (hV i) _ _
    · simp only [pairTerm, hi, hπ, false_implies, and_self, ↓reduceIte]
      have h : ∀ c, ∑ d, V i d c * star (V i d c) = 1 := fun c => by
        rw [sum_mul_star_col (hV i), ite_eq_left rfl]
      simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num

theorem prod_sum_pairTerm (hV : ∀ i, V i ∈ unitaryGroup (Fin 2) ℂ) (hS : ∀ i ∈ S, π i ∉ S)
    (u u' : ∀ _ : {j // j ∈ S.disjSum S}, Fin 2) :
    ∏ i, ∑ a, pairTerm π V S u u' i a = if u = u' then 2 ^ (freeSet π S).card else 0 := by
  simp only [sum_pairTerm π V S hV hS]
  by_cases huu : u = u'
  · subst huu
    have h : ∀ i, (if i ∈ S then (if extendRow S u (Sum.inl i) = extendRow S u (Sum.inl i)
        then (1 : ℂ) else 0) else if π i ∈ S then (if extendRow S u (Sum.inr (π i)) =
        extendRow S u (Sum.inr (π i)) then 1 else 0) else 2) =
        if i ∈ freeSet π S then 2 else 1 := by
      intro i
      by_cases hi : i ∈ S
      · simp [hi, freeSet]
      · by_cases hπ : π i ∈ S <;> simp [hi, hπ, freeSet]
    rw [ite_eq_left rfl, Finset.prod_congr rfl fun i _ => h i, Finset.prod_ite_mem,
      Finset.univ_inter, Finset.prod_const]
  · rw [ite_eq_right huu]
    obtain ⟨⟨j, hj⟩, hne⟩ : ∃ j, u j ≠ u' j := not_forall.mp fun h => huu (funext h)
    rcases j with i | k
    · have hi : i ∈ S := Finset.inl_mem_disjSum.mp hj
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [ite_eq_left hi, extendRow_apply S u hj, extendRow_apply S u' hj]
      exact ite_eq_right (Ne.symm hne)
    · have hk : k ∈ S := Finset.inr_mem_disjSum.mp hj
      have hπ : π (π.symm k) ∈ S := by simpa using hk
      have hi : π.symm k ∉ S := fun h => hS _ h hπ
      refine Finset.prod_eq_zero (Finset.mem_univ (π.symm k)) ?_
      have hj' : Sum.inr (π (π.symm k)) ∈ S.disjSum S := by simpa using hj
      rw [ite_eq_right hi, ite_eq_left hπ, extendRow_apply S u hj', extendRow_apply S u' hj']
      refine ite_eq_right fun h => hne ?_
      simpa using h

theorem sum_pairProduct_mul_star (hV : ∀ i, V i ∈ unitaryGroup (Fin 2) ℂ)
    (hS : ∀ i ∈ S, π i ∉ S) (u u' : ∀ _ : {j // j ∈ S.disjSum S}, Fin 2) :
    ∑ v, pairProduct π V ((cutEquiv).symm (u, v)) *
      star (pairProduct π V ((cutEquiv).symm (u', v))) =
      if u = u' then 2 ^ (freeSet π S).card else 0 := by
  rw [sum_cut_eq S (pairProduct π V) (fun w => star (pairProduct π V w)) u u',
    ← (pairEquiv π).symm.sum_comp]
  simp only [pairProduct_mul_star_eq]
  rw [← Fintype.prod_sum, prod_sum_pairTerm π V S hV hS]

theorem choiVector_permutationOperator_mul (V : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (w : Fin n ⊕ Fin n → Fin 2) :
    choiVector (permutationOperator (q := 2) π * productOperator V) w =
      pairProduct π V w / (Real.sqrt (2 ^ n) : ℂ) := by
  rw [choiVector, permutationOperator_mul_productOperator_apply]
  rfl

theorem matricization_mul_conjTranspose (hV : ∀ i, V i ∈ unitaryGroup (Fin 2) ℂ)
    (hS : ∀ i ∈ S, π i ∉ S) :
    matricization (D := fun _ => 2) (choiVector (permutationOperator (q := 2) π *
      productOperator V)) (S.disjSum S) *
    (matricization (D := fun _ => 2) (choiVector (permutationOperator (q := 2) π *
      productOperator V)) (S.disjSum S))ᴴ =
      (((2 : ℝ) ^ (freeSet π S).card / 2 ^ n : ℝ) : ℂ) • 1 := by
  ext u u'
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp only [matricization, conjTranspose_apply, choiVector_permutationOperator_mul]
  have hc : (Real.sqrt (2 ^ n) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    positivity
  have hsq : ((Real.sqrt (2 ^ n) : ℝ) : ℂ) * (Real.sqrt (2 ^ n) : ℂ) = 2 ^ n := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast
    rfl
  have e : ∀ v, pairProduct π V ((cutEquiv).symm (u, v)) / (Real.sqrt (2 ^ n) : ℂ) *
      star (pairProduct π V ((cutEquiv).symm (u', v)) / (Real.sqrt (2 ^ n) : ℂ)) =
      pairProduct π V ((cutEquiv).symm (u, v)) * star (pairProduct π V ((cutEquiv).symm (u', v))) /
        2 ^ n := by
    intro v
    rw [star_div₀, Complex.star_def, Complex.conj_ofReal, ← hsq]
    field_simp
  rw [Finset.sum_congr rfl fun v _ => e v, ← Finset.sum_div, sum_pairProduct_mul_star π V S hV hS]
  split_ifs with h
  · push_cast
    ring
  · simp

end Pairs

end B0077
