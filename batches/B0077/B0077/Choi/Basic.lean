module

public import B0077.Entropy.PureState
public import B0077.Choi.Relabelling
public import B0077.Determinant.OperatorRank

@[expose] public section

namespace B0077

open Matrix Finset
open scoped symmDiff

section Lipschitz

variable {α : Type*} [DecidableEq α]

theorem abs_sub_le_card_of_disjoint (g : Finset α → ℝ)
    (hg : ∀ J j, j ∉ J → |g (insert j J) - g J| ≤ 1) (A B : Finset α) (h : Disjoint A B) :
    |g (A ∪ B) - g A| ≤ B.card := by
  induction B using Finset.induction_on with
  | empty => simp
  | insert b B hb ih =>
    have hA : b ∉ A := fun h' => Finset.disjoint_left.mp h h' (mem_insert_self b B)
    have hAB : b ∉ A ∪ B := by simp [hA, hb]
    have ih' := ih (Finset.disjoint_of_subset_right (subset_insert b B) h)
    have hstep := hg (A ∪ B) b hAB
    rw [union_insert, card_insert_of_notMem hb]
    push_cast
    calc |g (insert b (A ∪ B)) - g A| ≤
          |g (insert b (A ∪ B)) - g (A ∪ B)| + |g (A ∪ B) - g A| := abs_sub_le _ _ _
      _ ≤ 1 + B.card := add_le_add hstep ih'
      _ = B.card + 1 := add_comm _ _

theorem le_add_card_symmDiff (g : Finset α → ℝ)
    (hg : ∀ J j, j ∉ J → |g (insert j J) - g J| ≤ 1) (J J' : Finset α) :
    g J' ≤ g J + (J ∆ J').card := by
  have h1 := abs_sub_le_card_of_disjoint g hg (J ∩ J') (J' \ J)
    (Finset.disjoint_left.mpr fun x hx hx' => (mem_sdiff.mp hx').2 (mem_inter.mp hx).1)
  have h2 := abs_sub_le_card_of_disjoint g hg (J ∩ J') (J \ J')
    (Finset.disjoint_left.mpr fun x hx hx' => (mem_sdiff.mp hx').2 (mem_inter.mp hx).2)
  have e1 : J ∩ J' ∪ J' \ J = J' := by
    ext x
    by_cases hx : x ∈ J <;> by_cases hx' : x ∈ J' <;> simp [hx]
  have e2 : J ∩ J' ∪ J \ J' = J := by
    ext x
    by_cases hx : x ∈ J <;> by_cases hx' : x ∈ J' <;> simp [hx]
  have c1 := card_sdiff_add_card_inter J' J
  have c2 := card_sdiff_add_card_inter J J'
  have c3 := card_symmDiff_add_two_mul J J'
  rw [inter_comm J' J] at c1
  have e3 : (J ∆ J').card = (J \ J').card + (J' \ J).card := by omega
  rw [e1] at h1
  rw [e2] at h2
  rw [e3]
  push_cast
  have := (abs_le.mp h1).2
  have := (abs_le.mp h2).1
  linarith

end Lipschitz

section DisjSum

variable {n : ℕ}

theorem disjSum_inter (I I' J J' : Finset (Fin n)) :
    (I ∩ I').disjSum (J ∩ J') = I.disjSum J ∩ I'.disjSum J' := by
  ext x
  cases x <;> simp

theorem disjSum_union (I I' J J' : Finset (Fin n)) :
    (I ∪ I').disjSum (J ∪ J') = I.disjSum J ∪ I'.disjSum J' := by
  ext x
  cases x <;> simp

theorem disjSum_sdiff (I I' J J' : Finset (Fin n)) :
    I.disjSum J \ I'.disjSum J' = (I \ I').disjSum (J \ J') := by
  ext x
  cases x <;> simp

theorem disjSum_empty_union (I J : Finset (Fin n)) :
    I.disjSum ∅ ∪ (∅ : Finset (Fin n)).disjSum J = I.disjSum J := by
  ext x
  cases x <;> simp

theorem disjoint_disjSum_empty (I J : Finset (Fin n)) :
    Disjoint (I.disjSum (∅ : Finset (Fin n))) ((∅ : Finset (Fin n)).disjSum J) :=
  Finset.disjoint_left.mpr fun x h1 h2 => by cases x <;> simp_all

theorem empty_disjSum_empty : (∅ : Finset (Fin n)).disjSum (∅ : Finset (Fin n)) = ∅ := by
  ext x
  cases x <;> simp

theorem insert_inr_disjSum (I J : Finset (Fin n)) (j : Fin n) :
    I.disjSum (insert j J) = I.disjSum J ∪ {Sum.inr j} := by
  ext x
  cases x <;> simp

end DisjSum

section Choi

variable {n q : ℕ}

def inputEquiv (I : Finset (Fin n)) :
    Configuration (fun _ : Fin n ⊕ Fin n => q) (· ∈ I.disjSum (∅ : Finset (Fin n))) ≃
      ({i // i ∈ I} → Fin q) where
  toFun x i := x ⟨Sum.inl i.1, inl_mem_disjSum.mpr i.2⟩
  invFun u w := match w with
    | ⟨Sum.inl i, h⟩ => u ⟨i, inl_mem_disjSum.mp h⟩
    | ⟨Sum.inr j, h⟩ => absurd (inr_mem_disjSum.mp h) (Finset.notMem_empty j)
  left_inv x := by
    funext ⟨w, h⟩
    cases w with
    | inl i => rfl
    | inr j => exact absurd (inr_mem_disjSum.mp h) (Finset.notMem_empty j)
  right_inv u := rfl

def inputComplementEquiv (I : Finset (Fin n)) :
    Configuration (fun _ : Fin n ⊕ Fin n => q) (· ∉ I.disjSum (∅ : Finset (Fin n))) ≃
      ({i // i ∉ I} → Fin q) × (Fin n → Fin q) where
  toFun z := (fun i => z ⟨Sum.inl i.1, fun h => i.2 (inl_mem_disjSum.mp h)⟩,
    fun j => z ⟨Sum.inr j, fun h => Finset.notMem_empty j (inr_mem_disjSum.mp h)⟩)
  invFun v w := match w with
    | ⟨Sum.inl i, h⟩ => v.1 ⟨i, fun h' => h (inl_mem_disjSum.mpr h')⟩
    | ⟨Sum.inr j, _⟩ => v.2 j
  left_inv z := by
    funext ⟨w, h⟩
    cases w <;> rfl
  right_inv v := rfl

def outputEquiv (J : Finset (Fin n)) :
    Configuration (fun _ : Fin n ⊕ Fin n => q) (· ∈ (∅ : Finset (Fin n)).disjSum J) ≃
      ({j // j ∈ J} → Fin q) where
  toFun x j := x ⟨Sum.inr j.1, inr_mem_disjSum.mpr j.2⟩
  invFun u w := match w with
    | ⟨Sum.inl i, h⟩ => absurd (inl_mem_disjSum.mp h) (Finset.notMem_empty i)
    | ⟨Sum.inr j, h⟩ => u ⟨j, inr_mem_disjSum.mp h⟩
  left_inv x := by
    funext ⟨w, h⟩
    cases w with
    | inl i => exact absurd (inl_mem_disjSum.mp h) (Finset.notMem_empty i)
    | inr j => rfl
  right_inv u := rfl

def outputComplementEquiv (J : Finset (Fin n)) :
    Configuration (fun _ : Fin n ⊕ Fin n => q) (· ∉ (∅ : Finset (Fin n)).disjSum J) ≃
      ({j // j ∉ J} → Fin q) × (Fin n → Fin q) where
  toFun z := (fun j => z ⟨Sum.inr j.1, fun h => j.2 (inr_mem_disjSum.mp h)⟩,
    fun i => z ⟨Sum.inl i, fun h => Finset.notMem_empty i (inl_mem_disjSum.mp h)⟩)
  invFun v w := match w with
    | ⟨Sum.inl i, _⟩ => v.2 i
    | ⟨Sum.inr j, h⟩ => v.1 ⟨j, fun h' => h (inr_mem_disjSum.mpr h')⟩
  left_inv z := by
    funext ⟨w, h⟩
    cases w <;> rfl
  right_inv v := rfl

theorem card_subtype_notMem (I : Finset (Fin n)) :
    Fintype.card {i // i ∉ I} = n - I.card := by
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]

theorem mul_conjTranspose_eq_smul_one (hq : 0 < q) {Y : Type*} [Fintype Y]
    (W : Matrix (Fin n → Fin q) Y ℂ)
    (hW : W * Wᴴ = 1) (I : Finset (Fin n)) :
    (Matrix.of fun (u : {i // i ∈ I} → Fin q) (p : ({i // i ∉ I} → Fin q) × Y) =>
        W ((Equiv.piEquivPiSubtypeProd (· ∈ I) (fun _ => Fin q)).symm (u, p.1)) p.2 /
          (Real.sqrt ((q : ℝ) ^ n) : ℂ)) *
      (Matrix.of fun (u : {i // i ∈ I} → Fin q) (p : ({i // i ∉ I} → Fin q) × Y) =>
        W ((Equiv.piEquivPiSubtypeProd (· ∈ I) (fun _ => Fin q)).symm (u, p.1)) p.2 /
          (Real.sqrt ((q : ℝ) ^ n) : ℂ))ᴴ = (((q : ℝ) ^ I.card)⁻¹) • 1 := by
  have hI : I.card ≤ n := by
    simpa using Finset.card_le_univ I
  ext u u'
  have key : ∀ v : {i // i ∉ I} → Fin q,
      ∑ y, W ((Equiv.piEquivPiSubtypeProd (· ∈ I) (fun _ => Fin q)).symm (u, v)) y *
        star (W ((Equiv.piEquivPiSubtypeProd (· ∈ I) (fun _ => Fin q)).symm (u', v)) y) =
      if u = u' then 1 else 0 := by
    intro v
    have h := congrFun (congrFun hW
      ((Equiv.piEquivPiSubtypeProd (· ∈ I) (fun _ => Fin q)).symm (u, v)))
      ((Equiv.piEquivPiSubtypeProd (· ∈ I) (fun _ => Fin q)).symm (u', v))
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    simp only [conjTranspose_apply] at h
    rw [h]
    simp only [Equiv.apply_eq_iff_eq, Prod.mk.injEq, and_true]
  have hcard : (Fintype.card ({i // i ∉ I} → Fin q) : ℂ) / (q : ℂ) ^ n =
      (((q : ℝ) ^ I.card)⁻¹ : ℝ) := by
    have hq' : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    rw [Fintype.card_fun, card_subtype_notMem, Fintype.card_fin]
    push_cast
    have e : (q : ℂ) ^ n = (q : ℂ) ^ (n - I.card) * (q : ℂ) ^ I.card := by
      rw [← pow_add, Nat.sub_add_cancel hI]
    rw [e]
    field_simp
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Complex.real_smul]
  simp only [Matrix.of_apply, conjTranspose_apply, Fintype.sum_prod_type, star_div₀, star_ofReal,
    div_mul_div_comm, ofReal_sqrt_pow_mul_self, ← Finset.sum_div, key]
  split_ifs with h
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard, mul_one]
  · simp

theorem vonNeumannEntropy_inv_card_smul_one {P : Type*} [Fintype P] [DecidableEq P] :
    vonNeumannEntropy (((Fintype.card P : ℝ))⁻¹ • (1 : Matrix P P ℂ)) =
      Real.logb 2 (Fintype.card P) := by
  have h0 : (0 : Matrix P P ℂ).IsHermitian := isHermitian_zero
  have h := vonNeumannEntropy_add_smul_one h0 (Fintype.card P : ℝ)⁻¹
  rw [zero_add] at h
  rw [h]
  have he : h0.eigenvalues = 0 := (IsHermitian.eigenvalues_eq_zero_iff h0).mpr rfl
  simp only [he, Pi.zero_apply, zero_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos (Fintype.card P) with hP | hP
  · simp [hP]
  · have hP' : (Fintype.card P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
    rw [Real.negMulLog, Real.logb, Real.log_inv]
    field_simp

theorem card_coe_fun (I : Finset (Fin n)) :
    (Fintype.card ({i // i ∈ I} → Fin q) : ℝ) = (q : ℝ) ^ I.card := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  push_cast
  rfl

theorem vonNeumannEntropy_choiVector_inputs (hq : 0 < q)
    {U : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n → Fin q) ℂ) (I : Finset (Fin n)) :
    vonNeumannEntropy (reducedState (D := fun _ => q) (choiVector U)
      (I.disjSum (∅ : Finset (Fin n)))) = I.card * Real.logb 2 q := by
  have hUU : Uᴴ * U = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hU
    rwa [star_eq_conjTranspose] at h
  have hW : Uᵀ * (Uᵀ)ᴴ = 1 := by
    rw [conjTranspose_transpose_eq_transpose_conjTranspose, ← transpose_mul, hUU, transpose_one]
  rw [reducedState_eq_submatrix (choiVector U) _ (inputEquiv I) (inputComplementEquiv I)
    (fun u p => Uᵀ ((Equiv.piEquivPiSubtypeProd (· ∈ I) (fun _ => Fin q)).symm (u, p.1)) p.2 /
      (Real.sqrt ((q : ℝ) ^ n) : ℂ)) ?_,
    vonNeumannEntropy_submatrix _ (isHermitian_mul_conjTranspose_self _),
    mul_conjTranspose_eq_smul_one hq Uᵀ hW I, ← card_coe_fun, vonNeumannEntropy_inv_card_smul_one,
    card_coe_fun, Real.logb_pow]
  intro x z
  simp only [choiVector, transpose_apply]
  congr 2
  · funext i
    simp [inputComplementEquiv, Equiv.piEquivPiSubtypeProd_symm_apply]
  · funext i
    by_cases hi : i ∈ I <;>
      simp [hi, inputEquiv, inputComplementEquiv, Equiv.piEquivPiSubtypeProd_symm_apply]

theorem vonNeumannEntropy_choiVector_outputs (hq : 0 < q)
    {U : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n → Fin q) ℂ) (J : Finset (Fin n)) :
    vonNeumannEntropy (reducedState (D := fun _ => q) (choiVector U)
      ((∅ : Finset (Fin n)).disjSum J)) = J.card * Real.logb 2 q := by
  have hW : U * Uᴴ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hU
    rwa [star_eq_conjTranspose] at h
  rw [reducedState_eq_submatrix (choiVector U) _ (outputEquiv J) (outputComplementEquiv J)
    (fun u p => U ((Equiv.piEquivPiSubtypeProd (· ∈ J) (fun _ => Fin q)).symm (u, p.1)) p.2 /
      (Real.sqrt ((q : ℝ) ^ n) : ℂ)) ?_,
    vonNeumannEntropy_submatrix _ (isHermitian_mul_conjTranspose_self _),
    mul_conjTranspose_eq_smul_one hq U hW J, ← card_coe_fun, vonNeumannEntropy_inv_card_smul_one,
    card_coe_fun, Real.logb_pow]
  intro x z
  simp only [choiVector]
  congr 2
  · funext j
    by_cases hj : j ∈ J <;>
      simp [hj, outputEquiv, outputComplementEquiv, Equiv.piEquivPiSubtypeProd_symm_apply]
  · funext i
    simp [outputComplementEquiv, Equiv.piEquivPiSubtypeProd_symm_apply]

theorem vonNeumannEntropy_reducedState_le_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : (ι → Fin q) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) (A : Finset ι) :
    vonNeumannEntropy (reducedState (D := fun _ => q) ψ A) ≤ A.card * Real.logb 2 q := by
  have h := vonNeumannEntropy_le_logb_rank (posSemidef_reducedState (D := fun _ => q) ψ A)
    ((trace_reducedState (D := fun _ => q) ψ A).trans hψ) (R := q ^ A.card) ?_
  · rw [Nat.cast_pow, Real.logb_pow] at h
    exact h
  · refine (rank_le_card_height _).trans ?_
    rw [Fintype.card_pi]
    simp

end Choi

end B0077
