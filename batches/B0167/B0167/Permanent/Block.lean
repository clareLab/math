module

public import B0167.Permanent.Reduction

@[expose] public section

namespace B0167

open Finset

noncomputable section

variable {n : ℕ}

theorem perm_apply_inv_self (σ : Equiv.Perm (Fin n)) (x : Fin n) : σ (σ⁻¹ x) = x :=
  σ.apply_symm_apply x

theorem perm_inv_apply_self (σ : Equiv.Perm (Fin n)) (x : Fin n) : σ⁻¹ (σ x) = x :=
  σ.symm_apply_apply x

def permWeight (M : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∏ i, M i (σ i)

theorem permWeight_nonneg {M : Matrix (Fin n) (Fin n) ℝ} (hM : ∀ i j, 0 ≤ M i j)
    (σ : Equiv.Perm (Fin n)) : 0 ≤ permWeight M σ :=
  Finset.prod_nonneg fun i _ => hM i (σ i)

theorem rowMarginal_permanentLaw (M : Matrix (Fin n) (Fin n) ℝ) (k x : Fin n) :
    rowMarginal (permanentLaw M) k x =
      (∑ σ, if σ k = x then permWeight M σ else 0) / ∑ τ, permWeight M τ := by
  rw [rowMarginal, Finset.sum_div]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs
  · rfl
  · rw [zero_div]

theorem isLaw_permanentLaw_of_ne {M : Matrix (Fin n) (Fin n) ℝ} (hM : ∀ i j, 0 ≤ M i j)
    (hZ : ∑ τ, permWeight M τ ≠ 0) : IsLaw (permanentLaw M) := by
  refine ⟨fun σ => div_nonneg (permWeight_nonneg hM σ)
    (Finset.sum_nonneg fun τ _ => permWeight_nonneg hM τ), ?_⟩
  unfold permanentLaw
  rw [← Finset.sum_div]
  exact div_self hZ

theorem sum_rowMarginal_permanentLaw {M : Matrix (Fin n) (Fin n) ℝ} (hM : ∀ i j, 0 ≤ M i j)
    (hZ : ∑ τ, permWeight M τ ≠ 0) (k : Fin n) : ∑ x, rowMarginal (permanentLaw M) k x = 1 := by
  rw [sum_rowMarginal]
  exact (isLaw_permanentLaw_of_ne hM hZ).2

def restrictRow (M : Matrix (Fin n) (Fin n) ℝ) (r c : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = r then (if j = c then M i j else 0) else M i j

theorem permWeight_restrictRow (M : Matrix (Fin n) (Fin n) ℝ) (r c : Fin n)
    (σ : Equiv.Perm (Fin n)) :
    permWeight (restrictRow M r c) σ = if σ r = c then permWeight M σ else 0 := by
  simp only [permWeight, restrictRow]
  by_cases h : σ r = c
  · rw [ite_eq_left h]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i = r
    · have h' : σ i = c := by rw [hi]; exact h
      rw [ite_eq_left hi, ite_eq_left h']
    · rw [ite_eq_right hi]
  · rw [ite_eq_right h]
    exact Finset.prod_eq_zero (mem_univ r) (by rw [ite_eq_left rfl, ite_eq_right h])

theorem restrictRow_nonneg {M : Matrix (Fin n) (Fin n) ℝ} (hM : ∀ i j, 0 ≤ M i j) (r c : Fin n) :
    ∀ i j, 0 ≤ restrictRow M r c i j := by
  intro i j
  simp only [restrictRow]
  split_ifs
  · exact hM i j
  · exact le_rfl
  · exact hM i j

theorem rowMarginal_eq_sum_restrictRow {ι : Type} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (E : Finset ι) (r c : ι → Fin n)
    (hE : ∀ σ, permWeight M σ ≠ 0 → ∑ e ∈ E, (if σ (r e) = c e then (1 : ℝ) else 0) = 1)
    (k x : Fin n) :
    rowMarginal (permanentLaw M) k x = ∑ e ∈ E, rowMarginal (permanentLaw M) (r e) (c e) *
      rowMarginal (permanentLaw (restrictRow M (r e) (c e))) k x := by
  have hterm : ∀ e, rowMarginal (permanentLaw M) (r e) (c e) *
      rowMarginal (permanentLaw (restrictRow M (r e) (c e))) k x =
        (∑ σ, if σ k = x then (if σ (r e) = c e then permWeight M σ else 0) else 0) /
          ∑ τ, permWeight M τ := by
    intro e
    rw [rowMarginal_permanentLaw, rowMarginal_permanentLaw]
    simp only [permWeight_restrictRow]
    set Ze := ∑ σ, if σ (r e) = c e then permWeight M σ else 0
    set N := ∑ σ, if σ k = x then (if σ (r e) = c e then permWeight M σ else 0) else 0
    by_cases h0 : Ze = 0
    · have hN : N = 0 := by
        refine le_antisymm ?_ (Finset.sum_nonneg fun σ _ => ?_)
        · calc N ≤ Ze := Finset.sum_le_sum fun σ _ => by
                split_ifs <;> first | exact le_rfl | exact permWeight_nonneg hM σ
            _ = 0 := h0
        · split_ifs <;> first | exact le_rfl | exact permWeight_nonneg hM σ
      rw [h0, hN, zero_div, zero_div, mul_zero]
    · rw [div_mul_div_comm, mul_comm Ze N, mul_div_mul_right _ _ h0]
  rw [Finset.sum_congr rfl fun e _ => hterm e, ← Finset.sum_div, rowMarginal_permanentLaw]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases hk : σ k = x
  · simp only [ite_eq_left hk]
    by_cases hw : permWeight M σ = 0
    · rw [hw]
      exact (Finset.sum_eq_zero fun e _ => by split_ifs <;> rfl).symm
    · have h1 := hE σ hw
      calc permWeight M σ =
          permWeight M σ * ∑ e ∈ E, (if σ (r e) = c e then (1 : ℝ) else 0) := by
            rw [h1, mul_one]
        _ = _ := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
  · simp only [ite_eq_right hk, Finset.sum_const_zero]

def blockMatrix (W : Matrix (Fin n) (Fin n) ℝ) (R C : Finset (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i ∈ R then (if j ∈ C then W i j else 0) else (if j ∈ C then 0 else 1)

theorem blockMatrix_nonneg {W : Matrix (Fin n) (Fin n) ℝ} (hW : ∀ i j, 0 ≤ W i j)
    (R C : Finset (Fin n)) : ∀ i j, 0 ≤ blockMatrix W R C i j := by
  intro i j
  simp only [blockMatrix]
  split_ifs
  · exact hW i j
  · exact le_rfl
  · exact le_rfl
  · exact zero_le_one

theorem blockMatrix_univ (W : Matrix (Fin n) (Fin n) ℝ) : blockMatrix W univ univ = W := by
  funext i j
  simp [blockMatrix]

theorem mem_iff_of_permWeight_blockMatrix_ne_zero {W : Matrix (Fin n) (Fin n) ℝ}
    {R C : Finset (Fin n)} {σ : Equiv.Perm (Fin n)} (h : permWeight (blockMatrix W R C) σ ≠ 0) :
    ∀ i, i ∈ R ↔ σ i ∈ C := by
  intro i
  by_contra hi
  refine h (Finset.prod_eq_zero (mem_univ i) ?_)
  simp only [blockMatrix]
  by_cases hR : i ∈ R
  · have hC : σ i ∉ C := fun hC => hi ⟨fun _ => hC, fun _ => hR⟩
    rw [ite_eq_left hR, ite_eq_right hC]
  · by_cases hC : σ i ∈ C
    · rw [ite_eq_right hR, ite_eq_left hC]
    · exact absurd ⟨fun h' => absurd h' hR, fun h' => absurd h' hC⟩ hi

theorem permWeight_blockMatrix_pos {W : Matrix (Fin n) (Fin n) ℝ} (hW : ∀ i j, 0 < W i j)
    {R C : Finset (Fin n)} {σ : Equiv.Perm (Fin n)} (h : ∀ i, i ∈ R ↔ σ i ∈ C) :
    0 < permWeight (blockMatrix W R C) σ := by
  refine Finset.prod_pos fun i _ => ?_
  simp only [blockMatrix]
  by_cases hR : i ∈ R
  · rw [ite_eq_left hR, ite_eq_left ((h i).1 hR)]
    exact hW i (σ i)
  · rw [ite_eq_right hR, ite_eq_right fun hC => hR ((h i).2 hC)]
    exact zero_lt_one

theorem exists_perm_mem_iff {R C : Finset (Fin n)} (hRC : R.card = C.card) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, i ∈ R ↔ σ i ∈ C := by
  have h1 : Fintype.card {x // x ∈ R} = Fintype.card {x // x ∈ C} := by
    rw [Fintype.card_coe, Fintype.card_coe, hRC]
  have h2 : Fintype.card {x // ¬ x ∈ R} = Fintype.card {x // ¬ x ∈ C} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, h1]
  set e₁ := Fintype.equivOfCardEq h1
  set e₂ := Fintype.equivOfCardEq h2
  refine ⟨((Equiv.sumCompl (fun x => x ∈ R)).symm.trans (Equiv.sumCongr e₁ e₂)).trans
    (Equiv.sumCompl (fun x => x ∈ C)), fun i => ?_⟩
  by_cases hi : i ∈ R
  · simp only [Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hi, Equiv.sumCongr_apply,
      Sum.map_inl, Equiv.sumCompl_apply_inl]
    exact ⟨fun _ => (e₁ ⟨i, hi⟩).2, fun _ => hi⟩
  · simp only [Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg hi, Equiv.sumCongr_apply,
      Sum.map_inr, Equiv.sumCompl_apply_inr]
    exact ⟨fun h => absurd h hi, fun h => absurd h (e₂ ⟨i, hi⟩).2⟩

theorem sum_permWeight_blockMatrix_pos {W : Matrix (Fin n) (Fin n) ℝ} (hW : ∀ i j, 0 < W i j)
    {R C : Finset (Fin n)} (hRC : R.card = C.card) :
    0 < ∑ τ, permWeight (blockMatrix W R C) τ := by
  obtain ⟨σ, hσ⟩ := exists_perm_mem_iff hRC
  exact lt_of_lt_of_le (permWeight_blockMatrix_pos hW hσ) (Finset.single_le_sum
    (f := fun τ => permWeight (blockMatrix W R C) τ)
    (fun τ _ => permWeight_nonneg (blockMatrix_nonneg (fun i j => (hW i j).le) R C) τ)
    (mem_univ σ))

def mixFun (R : Finset (Fin n)) (σ τ : Equiv.Perm (Fin n)) (x : Fin n) : Fin n :=
  if x ∈ R then σ x else τ x

theorem mixFun_injective {R C : Finset (Fin n)} {σ τ : Equiv.Perm (Fin n)}
    (hσ : ∀ i, i ∈ R ↔ σ i ∈ C) (hτ : ∀ i, i ∈ R ↔ τ i ∈ C) :
    Function.Injective (mixFun R σ τ) := by
  intro x y h
  unfold mixFun at h
  by_cases hx : x ∈ R <;> by_cases hy : y ∈ R
  · rw [ite_eq_left hx, ite_eq_left hy] at h
    exact σ.injective h
  · rw [ite_eq_left hx, ite_eq_right hy] at h
    have h1 := (hσ x).1 hx
    rw [h] at h1
    exact absurd ((hτ y).2 h1) hy
  · rw [ite_eq_right hx, ite_eq_left hy] at h
    have h1 := (hσ y).1 hy
    rw [← h] at h1
    exact absurd ((hτ x).2 h1) hx
  · rw [ite_eq_right hx, ite_eq_right hy] at h
    exact τ.injective h

def mixPerm (R C : Finset (Fin n)) (σ τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  if h : (∀ i, i ∈ R ↔ σ i ∈ C) ∧ ∀ i, i ∈ R ↔ τ i ∈ C then
    Equiv.ofBijective (mixFun R σ τ) (Finite.injective_iff_bijective.1 (mixFun_injective h.1 h.2))
  else σ

theorem mixPerm_apply {R C : Finset (Fin n)} {σ τ : Equiv.Perm (Fin n)}
    (h : (∀ i, i ∈ R ↔ σ i ∈ C) ∧ ∀ i, i ∈ R ↔ τ i ∈ C) (x : Fin n) :
    mixPerm R C σ τ x = if x ∈ R then σ x else τ x := by
  rw [mixPerm, dite_eq_left h]
  rfl

theorem mixPerm_mem {R C : Finset (Fin n)} {σ τ : Equiv.Perm (Fin n)}
    (h : (∀ i, i ∈ R ↔ σ i ∈ C) ∧ ∀ i, i ∈ R ↔ τ i ∈ C) :
    ∀ i, i ∈ R ↔ mixPerm R C σ τ i ∈ C := by
  intro i
  rw [mixPerm_apply h]
  by_cases hi : i ∈ R
  · rw [ite_eq_left hi]
    exact h.1 i
  · rw [ite_eq_right hi]
    exact h.2 i

theorem mixPerm_mixPerm {R C : Finset (Fin n)} {σ τ : Equiv.Perm (Fin n)}
    (h : (∀ i, i ∈ R ↔ σ i ∈ C) ∧ ∀ i, i ∈ R ↔ τ i ∈ C) :
    mixPerm R C (mixPerm R C σ τ) (mixPerm R C τ σ) = σ := by
  have h' : (∀ i, i ∈ R ↔ τ i ∈ C) ∧ ∀ i, i ∈ R ↔ σ i ∈ C := ⟨h.2, h.1⟩
  ext x
  rw [mixPerm_apply ⟨mixPerm_mem h, mixPerm_mem h'⟩]
  by_cases hx : x ∈ R
  · rw [ite_eq_left hx, mixPerm_apply h, ite_eq_left hx]
  · rw [ite_eq_right hx, mixPerm_apply h', ite_eq_right hx]

def mixPair (R C : Finset (Fin n)) (p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin n) × Equiv.Perm (Fin n) :=
  (mixPerm R C p.1 p.2, mixPerm R C p.2 p.1)

theorem mixPair_involutive (R C : Finset (Fin n)) : Function.Involutive (mixPair R C) := by
  rintro ⟨σ, τ⟩
  by_cases h : (∀ i, i ∈ R ↔ σ i ∈ C) ∧ ∀ i, i ∈ R ↔ τ i ∈ C
  · have h' : (∀ i, i ∈ R ↔ τ i ∈ C) ∧ ∀ i, i ∈ R ↔ σ i ∈ C := ⟨h.2, h.1⟩
    simp only [mixPair]
    rw [mixPerm_mixPerm h, mixPerm_mixPerm h']
  · have h' : ¬ ((∀ i, i ∈ R ↔ τ i ∈ C) ∧ ∀ i, i ∈ R ↔ σ i ∈ C) := fun h' => h ⟨h'.2, h'.1⟩
    have e1 : mixPerm R C σ τ = σ := by rw [mixPerm, dite_eq_right h]
    have e2 : mixPerm R C τ σ = τ := by rw [mixPerm, dite_eq_right h']
    simp only [mixPair, e1, e2]

theorem permWeight_eq_mul (M : Matrix (Fin n) (Fin n) ℝ) (R : Finset (Fin n))
    (σ : Equiv.Perm (Fin n)) :
    permWeight M σ = (∏ i ∈ R, M i (σ i)) * ∏ i ∈ Rᶜ, M i (σ i) :=
  (Finset.prod_mul_prod_compl R _).symm

theorem sum_mul_sum_eq_of_block {M M' : Matrix (Fin n) (Fin n) ℝ} {R C : Finset (Fin n)}
    (hM : ∀ σ, permWeight M σ ≠ 0 → ∀ i, i ∈ R ↔ σ i ∈ C)
    (hM' : ∀ σ, permWeight M' σ ≠ 0 → ∀ i, i ∈ R ↔ σ i ∈ C)
    (hagree : ∀ i ∈ R, ∀ j ∈ C, M i j = M' i j) {k : Fin n} (hk : k ∈ R) (x : Fin n) :
    (∑ σ, if σ k = x then permWeight M σ else 0) * ∑ τ, permWeight M' τ =
      (∑ σ, if σ k = x then permWeight M' σ else 0) * ∑ τ, permWeight M τ := by
  have hpt : ∀ p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
      (if (mixPair R C p).1 k = x then permWeight M (mixPair R C p).1 else 0) *
          permWeight M' (mixPair R C p).2 =
        (if p.1 k = x then permWeight M' p.1 else 0) * permWeight M p.2 := by
    rintro ⟨σ, τ⟩
    by_cases h : (∀ i, i ∈ R ↔ σ i ∈ C) ∧ ∀ i, i ∈ R ↔ τ i ∈ C
    · have h' : (∀ i, i ∈ R ↔ τ i ∈ C) ∧ ∀ i, i ∈ R ↔ σ i ∈ C := ⟨h.2, h.1⟩
      have hk1 : mixPerm R C σ τ k = σ k := by rw [mixPerm_apply h, ite_eq_left hk]
      have hin : ∀ (N : Matrix (Fin n) (Fin n) ℝ) (α β : Equiv.Perm (Fin n))
          (hαβ : (∀ i, i ∈ R ↔ α i ∈ C) ∧ ∀ i, i ∈ R ↔ β i ∈ C),
          (∏ i ∈ R, N i (mixPerm R C α β i)) = ∏ i ∈ R, N i (α i) := fun N α β hαβ =>
        Finset.prod_congr rfl fun i hi => by rw [mixPerm_apply hαβ, ite_eq_left hi]
      have hout : ∀ (N : Matrix (Fin n) (Fin n) ℝ) (α β : Equiv.Perm (Fin n))
          (hαβ : (∀ i, i ∈ R ↔ α i ∈ C) ∧ ∀ i, i ∈ R ↔ β i ∈ C),
          (∏ i ∈ Rᶜ, N i (mixPerm R C α β i)) = ∏ i ∈ Rᶜ, N i (β i) := fun N α β hαβ =>
        Finset.prod_congr rfl fun i hi => by
          rw [mixPerm_apply hαβ, ite_eq_right (Finset.mem_compl.1 hi)]
      have hA : ∀ α : Equiv.Perm (Fin n), (∀ i, i ∈ R ↔ α i ∈ C) →
          (∏ i ∈ R, M i (α i)) = ∏ i ∈ R, M' i (α i) := fun α hα =>
        Finset.prod_congr rfl fun i hi => hagree i hi (α i) ((hα i).1 hi)
      simp only [mixPair, hk1, permWeight_eq_mul _ R, hin M σ τ h, hout M σ τ h,
        hin M' τ σ h', hout M' τ σ h', hA σ h.1, hA τ h.2]
      split_ifs
      · ring
      · ring
    · have e1 : mixPair R C (σ, τ) = (σ, τ) := by
        have h' : ¬ ((∀ i, i ∈ R ↔ τ i ∈ C) ∧ ∀ i, i ∈ R ↔ σ i ∈ C) :=
          fun h' => h ⟨h'.2, h'.1⟩
        simp only [mixPair, mixPerm, dite_eq_right h, dite_eq_right h']
      simp only [e1]
      by_cases hσ : ∀ i, i ∈ R ↔ σ i ∈ C
      · have hτ : ¬ ∀ i, i ∈ R ↔ τ i ∈ C := fun hτ => h ⟨hσ, hτ⟩
        have h1 : permWeight M τ = 0 := by
          by_contra h0
          exact hτ (hM τ h0)
        have h2 : permWeight M' τ = 0 := by
          by_contra h0
          exact hτ (hM' τ h0)
        simp only [h1, h2, mul_zero]
      · have h1 : permWeight M σ = 0 := by
          by_contra h0
          exact hσ (hM σ h0)
        have h2 : permWeight M' σ = 0 := by
          by_contra h0
          exact hσ (hM' σ h0)
        simp only [h1, h2, ite_self, zero_mul]
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Fintype.sum_prod_type',
    ← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv ((mixPair_involutive R C).toPerm _) _ _ fun p => (hpt p).symm).symm

theorem rowMarginal_eq_of_block {M M' : Matrix (Fin n) (Fin n) ℝ} {R C : Finset (Fin n)}
    (hM : ∀ σ, permWeight M σ ≠ 0 → ∀ i, i ∈ R ↔ σ i ∈ C)
    (hM' : ∀ σ, permWeight M' σ ≠ 0 → ∀ i, i ∈ R ↔ σ i ∈ C)
    (hagree : ∀ i ∈ R, ∀ j ∈ C, M i j = M' i j) (hZ : ∑ τ, permWeight M τ ≠ 0)
    (hZ' : ∑ τ, permWeight M' τ ≠ 0) {k : Fin n} (hk : k ∈ R) (x : Fin n) :
    rowMarginal (permanentLaw M) k x = rowMarginal (permanentLaw M') k x := by
  rw [rowMarginal_permanentLaw, rowMarginal_permanentLaw, div_eq_div_iff hZ hZ']
  exact sum_mul_sum_eq_of_block hM hM' hagree hk x

theorem mem_iff_of_permWeight_restrictRow_ne_zero {W : Matrix (Fin n) (Fin n) ℝ}
    {R C : Finset (Fin n)} {r c : Fin n} {σ : Equiv.Perm (Fin n)}
    (h : permWeight (restrictRow (blockMatrix W R C) r c) σ ≠ 0) :
    ∀ i, i ∈ R.erase r ↔ σ i ∈ C.erase c := by
  rw [permWeight_restrictRow] at h
  have hrc : σ r = c := by
    by_contra h'
    exact h (ite_eq_right h')
  rw [ite_eq_left hrc] at h
  have hS := mem_iff_of_permWeight_blockMatrix_ne_zero h
  intro i
  rw [Finset.mem_erase, Finset.mem_erase]
  by_cases hi : i = r
  · rw [hi, hrc]
    exact ⟨fun h' => absurd rfl h'.1, fun h' => absurd rfl h'.1⟩
  · have hne : σ i ≠ c := fun h' => hi (σ.injective (h'.trans hrc.symm))
    exact ⟨fun h' => ⟨hne, (hS i).1 h'.2⟩, fun h' => ⟨hi, (hS i).2 h'.2⟩⟩

theorem sum_permWeight_restrictRow_blockMatrix_ne_zero {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : ∀ i j, 0 < W i j) {R C : Finset (Fin n)} (hRC : R.card = C.card) {r c : Fin n}
    (hr : r ∈ R) (hc : c ∈ C) :
    ∑ τ, permWeight (restrictRow (blockMatrix W R C) r c) τ ≠ 0 := by
  have hRC' : (R.erase r).card = (C.erase c).card := by
    rw [Finset.card_erase_of_mem hr, Finset.card_erase_of_mem hc, hRC]
  obtain ⟨σ, hσ⟩ := exists_perm_mem_iff hRC'
  set τ := σ * Equiv.swap r (σ⁻¹ c)
  have hτr : τ r = c := by
    simp only [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_left, perm_apply_inv_self]
  have hτ : ∀ i, i ∈ R ↔ τ i ∈ C := by
    have hσc : σ⁻¹ c ∉ R.erase r := fun h' => by
      have := (hσ _).1 h'
      rw [perm_apply_inv_self, Finset.mem_erase] at this
      exact this.1 rfl
    have hσcR : σ⁻¹ c = r ∨ σ⁻¹ c ∉ R := by
      by_cases h1 : σ⁻¹ c = r
      · exact Or.inl h1
      · exact Or.inr fun h2 => hσc (Finset.mem_erase.2 ⟨h1, h2⟩)
    intro i
    by_cases hir : i = r
    · rw [hir, hτr]
      exact ⟨fun _ => hc, fun _ => hr⟩
    by_cases hic : i = σ⁻¹ c
    · have hτi : τ i = σ r := by
        simp only [τ, Equiv.Perm.mul_apply, hic, Equiv.swap_apply_right]
      rw [hτi]
      rcases hσcR with h1 | h1
      · exact absurd (hic.trans h1) hir
      · have hσr : σ r ∉ C.erase c := fun h' => by
          have := (hσ r).2 h'
          exact (Finset.mem_erase.1 this).1 rfl
        have hσrc : σ r ≠ c := fun h' => by
          have : r = σ⁻¹ c := by rw [← h', perm_inv_apply_self]
          exact hir (hic.trans this.symm) |>.elim
        have hσrC : σ r ∉ C := fun h' => hσr (Finset.mem_erase.2 ⟨hσrc, h'⟩)
        rw [hic]
        exact ⟨fun h' => absurd h' h1, fun h' => absurd h' hσrC⟩
    · have hτi : τ i = σ i := by
        simp only [τ, Equiv.Perm.mul_apply]
        rw [Equiv.swap_apply_of_ne_of_ne hir hic]
      rw [hτi]
      have hσic : σ i ≠ c := fun h' => hic (by rw [← h', perm_inv_apply_self])
      have := hσ i
      rw [Finset.mem_erase, Finset.mem_erase] at this
      constructor
      · intro h'
        exact (this.1 ⟨hir, h'⟩).2
      · intro h'
        exact (this.2 ⟨hσic, h'⟩).2
  have hpos : 0 < permWeight (restrictRow (blockMatrix W R C) r c) τ := by
    rw [permWeight_restrictRow, ite_eq_left hτr]
    exact permWeight_blockMatrix_pos hW hτ
  exact (lt_of_lt_of_le hpos (Finset.single_le_sum
    (f := fun τ => permWeight (restrictRow (blockMatrix W R C) r c) τ)
    (fun τ _ => permWeight_nonneg (restrictRow_nonneg
      (blockMatrix_nonneg (fun i j => (hW i j).le) R C) r c) τ) (mem_univ τ))).ne'

theorem rowMarginal_restrictRow_blockMatrix {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : ∀ i j, 0 < W i j) {R C : Finset (Fin n)} (hRC : R.card = C.card) {r c : Fin n}
    (hr : r ∈ R) (hc : c ∈ C) {k : Fin n} (hk : k ∈ R.erase r) (x : Fin n) :
    rowMarginal (permanentLaw (restrictRow (blockMatrix W R C) r c)) k x =
      rowMarginal (permanentLaw (blockMatrix W (R.erase r) (C.erase c))) k x := by
  have hRC' : (R.erase r).card = (C.erase c).card := by
    rw [Finset.card_erase_of_mem hr, Finset.card_erase_of_mem hc, hRC]
  refine rowMarginal_eq_of_block (R := R.erase r) (C := C.erase c)
    (fun τ h => mem_iff_of_permWeight_restrictRow_ne_zero h)
    (fun τ h => mem_iff_of_permWeight_blockMatrix_ne_zero h) ?_
    (sum_permWeight_restrictRow_blockMatrix_ne_zero hW hRC hr hc)
    (sum_permWeight_blockMatrix_pos hW hRC').ne' hk x
  intro i hi j hj
  have hir : i ≠ r := (Finset.mem_erase.1 hi).1
  simp only [restrictRow, blockMatrix, ite_eq_right hir, ite_eq_left (Finset.mem_erase.1 hi).2,
    ite_eq_left (Finset.mem_erase.1 hj).2, ite_eq_left hi, ite_eq_left hj]

theorem rowMarginal_restrictRow_self {M : Matrix (Fin n) (Fin n) ℝ} (hM : ∀ i j, 0 ≤ M i j)
    {r c : Fin n} (hZ : ∑ τ, permWeight (restrictRow M r c) τ ≠ 0) (x : Fin n) :
    rowMarginal (permanentLaw (restrictRow M r c)) r x = if x = c then 1 else 0 := by
  have hlaw := isLaw_permanentLaw_of_ne (restrictRow_nonneg hM r c) hZ
  have hzero : ∀ σ : Equiv.Perm (Fin n), σ r ≠ c → permanentLaw (restrictRow M r c) σ = 0 := by
    intro σ hσ
    unfold permanentLaw
    rw [show (∏ i, restrictRow M r c i (σ i)) = permWeight (restrictRow M r c) σ from rfl,
      permWeight_restrictRow, ite_eq_right hσ, zero_div]
  unfold rowMarginal
  by_cases hx : x = c
  · rw [ite_eq_left hx, ← hlaw.2]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases hσ : σ r = x
    · rw [ite_eq_left hσ]
    · rw [ite_eq_right hσ, hzero σ (fun h => hσ (h.trans hx.symm))]
  · rw [ite_eq_right hx]
    refine Finset.sum_eq_zero fun σ _ => ?_
    by_cases hσ : σ r = x
    · rw [ite_eq_left hσ, hzero σ (fun h => hx (hσ.symm.trans h))]
    · rw [ite_eq_right hσ]

end

end B0167
