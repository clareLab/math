module

public import B0077.Choi.Entropy
public import B0077.Determinant.OperatorRank

@[expose] public section

namespace B0077

open Matrix Finset

variable {n q : ℕ}

theorem permutationOperator_mul_apply (π : Equiv.Perm (Fin n))
    (A : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ) (y x : Fin n → Fin q) :
    (permutationOperator (q := q) π * A) y x = A (y ∘ π) x := by
  simp [permutationOperator, Matrix.mul_apply]

theorem frobeniusNorm_permutationOperator_mul (π : Equiv.Perm (Fin n))
    (A : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ) :
    frobeniusNorm (permutationOperator (q := q) π * A) = frobeniusNorm A := by
  unfold frobeniusNorm
  congr 1
  simp only [permutationOperator_mul_apply]
  exact Fintype.sum_equiv (Equiv.arrowCongr π.symm (Equiv.refl (Fin q))) _ _ fun y => rfl

theorem permutationOperator_mul_permutationOperator_inv_mul (π : Equiv.Perm (Fin n))
    (A : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ) :
    permutationOperator (q := q) π * (permutationOperator π⁻¹ * A) = A := by
  ext y x
  rw [permutationOperator_mul_apply, permutationOperator_mul_apply]
  congr 1
  funext i
  simp

theorem permutationOperator_mem_unitaryGroup (π : Equiv.Perm (Fin n)) :
    permutationOperator (q := q) π ∈ unitaryGroup (Fin n → Fin q) ℂ := by
  rw [mem_unitaryGroup_iff]
  ext y x
  rw [star_eq_conjTranspose, permutationOperator_mul_apply, conjTranspose_apply,
    Matrix.one_apply]
  have e : y ∘ π = x ∘ π ↔ y = x :=
    ⟨fun h => funext fun i => by simpa using congrFun h (π.symm i), fun h => h ▸ rfl⟩
  by_cases h : y = x
  · simp [permutationOperator, h]
  · have h' : ¬ y ∘ π = x ∘ π := fun h'' => h (e.mp h'')
    simp [permutationOperator, h, h']

theorem choiVector_permutationOperator_mul_eq_comp (π : Equiv.Perm (Fin n))
    (A : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ) :
    choiVector (permutationOperator (q := q) π * A) =
      fun w => choiVector A (w ∘ Equiv.sumCongr (Equiv.refl (Fin n)) π) := by
  funext w
  simp only [choiVector]
  rw [permutationOperator_mul_apply]
  rfl

theorem vonNeumannEntropy_reducedState_comp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : (ι → Fin q) → ℂ) (τ : Equiv.Perm ι) (A : Finset ι) :
    vonNeumannEntropy (reducedState (D := fun _ => q) (fun w => ψ (w ∘ τ)) A) =
      vonNeumannEntropy (reducedState (D := fun _ => q) ψ (A.map τ.symm.toEmbedding)) := by
  set A' := A.map τ.symm.toEmbedding with hA'
  have hmem : ∀ i, i ∈ A' ↔ τ i ∈ A := fun i => by simp [hA', Finset.mem_map_equiv]
  let gA : Configuration (fun _ : ι => q) (· ∈ A) ≃ Configuration (fun _ : ι => q) (· ∈ A') :=
    { toFun := fun x j => x ⟨τ j, (hmem j).1 j.2⟩
      invFun := fun x i => x ⟨τ.symm i, (hmem _).2 (by simp)⟩
      left_inv := fun x => funext fun i => congrArg x (Subtype.ext (by simp))
      right_inv := fun x => funext fun j => congrArg x (Subtype.ext (by simp)) }
  let gB : Configuration (fun _ : ι => q) (· ∉ A) ≃ Configuration (fun _ : ι => q) (· ∉ A') :=
    { toFun := fun x j => x ⟨τ j, fun h => j.2 ((hmem j).2 h)⟩
      invFun := fun x i => x ⟨τ.symm i, fun h => i.2 (by simpa using (hmem _).1 h)⟩
      left_inv := fun x => funext fun i => congrArg x (Subtype.ext (by simp))
      right_inv := fun x => funext fun j => congrArg x (Subtype.ext (by simp)) }
  rw [reducedState_eq_submatrix (D := fun _ => q) (fun w => ψ (w ∘ τ)) A gA gB
    (matricization (D := fun _ => q) ψ A') ?_,
    vonNeumannEntropy_submatrix _ (isHermitian_mul_conjTranspose_self _),
    reducedState_eq_mul_conjTranspose]
  · rfl
  · intro x z
    simp only [matricization]
    congr 1
    funext i
    by_cases h : τ i ∈ A
    · have h' : i ∈ A' := (hmem i).2 h
      simp [Equiv.piEquivPiSubtypeProd_symm_apply, h, h', gA]
    · have h' : i ∉ A' := fun h'' => h ((hmem i).1 h'')
      simp [Equiv.piEquivPiSubtypeProd_symm_apply, h, h', gB]

def pairSplit (z : Fin n → Fin (q * q)) : Fin n ⊕ Fin n → Fin q :=
  Sum.elim (fun i => (finProdFinEquiv.symm (z i)).1) (fun i => (finProdFinEquiv.symm (z i)).2)

def pairSplitEquiv : (Fin n → Fin (q * q)) ≃ (Fin n ⊕ Fin n → Fin q) where
  toFun := pairSplit
  invFun w i := finProdFinEquiv (w (Sum.inl i), w (Sum.inr i))
  left_inv z := funext fun i => by simp [pairSplit, -finProdFinEquiv_symm_apply]
  right_inv w := funext fun j => by cases j <;> simp [pairSplit, -finProdFinEquiv_symm_apply]

noncomputable def pairVector (A : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ) :
    (Fin n → Fin (q * q)) → ℂ :=
  fun z => choiVector A (pairSplit z)

def pairConfigEquiv (p : Fin n → Prop) (P : Fin n ⊕ Fin n → Prop)
    (h : ∀ j, P j ↔ p (Sum.elim id id j)) :
    (∀ _ : {i // p i}, Fin (q * q)) ≃ (∀ _ : {j // P j}, Fin q) where
  toFun x j := Sum.elim (fun _ => Prod.fst) (fun _ => Prod.snd) j.1
    (finProdFinEquiv.symm (x ⟨Sum.elim id id j.1, (h j.1).1 j.2⟩))
  invFun y i := finProdFinEquiv (y ⟨Sum.inl i.1, (h _).2 i.2⟩, y ⟨Sum.inr i.1, (h _).2 i.2⟩)
  left_inv x := funext fun i => by simp [-finProdFinEquiv_symm_apply]
  right_inv y := by
    funext j
    obtain ⟨j, hj⟩ := j
    cases j <;> simp [-finProdFinEquiv_symm_apply]

theorem vonNeumannEntropy_reducedState_pairVector (A : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ)
    (K : Finset (Fin n)) :
    vonNeumannEntropy (reducedState (D := fun _ => q * q) (pairVector A) K) =
      vonNeumannEntropy (reducedState (D := fun _ => q) (choiVector A) (K.disjSum K)) := by
  have hK : ∀ j : Fin n ⊕ Fin n, j ∈ K.disjSum K ↔ Sum.elim id id j ∈ K := fun j => by
    cases j <;> simp [-finProdFinEquiv_symm_apply]
  have hK' : ∀ j : Fin n ⊕ Fin n, j ∉ K.disjSum K ↔ Sum.elim id id j ∉ K := fun j => by
    cases j <;> simp [-finProdFinEquiv_symm_apply]
  rw [reducedState_eq_submatrix (D := fun _ => q * q) (pairVector A) K
    (pairConfigEquiv (q := q) (· ∈ K) (· ∈ K.disjSum K) hK)
    (pairConfigEquiv (q := q) (· ∉ K) (· ∉ K.disjSum K) hK')
    (matricization (D := fun _ => q) (choiVector A) (K.disjSum K)) ?_,
    vonNeumannEntropy_submatrix _ (isHermitian_mul_conjTranspose_self _),
    reducedState_eq_mul_conjTranspose]
  · rfl
  · intro x z
    simp only [matricization, pairVector]
    congr 1
    funext j
    cases j with
    | inl i =>
      by_cases hi : i ∈ K <;>
        simp [pairSplit, Equiv.piEquivPiSubtypeProd_symm_apply, hi, pairConfigEquiv]
    | inr i =>
      by_cases hi : i ∈ K <;>
        simp [pairSplit, Equiv.piEquivPiSubtypeProd_symm_apply, hi, pairConfigEquiv]

theorem averageEntanglementEntropy_pairVector (A : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ) :
    averageEntanglementEntropy (D := fun _ : Fin n => q * q) (pairVector A) =
      (∑ K : Finset (Fin n), vonNeumannEntropy
        (reducedState (D := fun _ => q) (choiVector A) (K.disjSum K))) / 2 ^ n := by
  simp only [averageEntanglementEntropy, vonNeumannEntropy_reducedState_pairVector,
    Fintype.card_fin]

theorem sum_pairVector {M : Type*} [AddCommMonoid M] 
    (f : (Fin n ⊕ Fin n → Fin q) → M) :
    ∑ z : Fin n → Fin (q * q), f (pairSplit z) = ∑ w, f w :=
  Fintype.sum_equiv pairSplitEquiv _ _ fun _ => rfl

theorem star_choiVector_dotProduct (A B : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ) :
    star (choiVector A) ⬝ᵥ choiVector B = (∑ y, ∑ x, star (A y x) * B y x) / (q : ℂ) ^ n := by
  have hc : (Real.sqrt ((q : ℝ) ^ n) : ℂ) * (Real.sqrt ((q : ℝ) ^ n) : ℂ) = (q : ℂ) ^ n := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast
    ring
  have hs : star (Real.sqrt ((q : ℝ) ^ n) : ℂ) = (Real.sqrt ((q : ℝ) ^ n) : ℂ) :=
    Complex.conj_ofReal _
  rw [dotProduct, ← (Equiv.sumArrowEquivProdArrow (Fin n) (Fin n) (Fin q)).symm.sum_comp]
  simp only [Fintype.sum_prod_type, choiVector, Pi.star_apply, star_div₀, hs,
    Equiv.sumArrowEquivProdArrow_symm_apply_inl, Equiv.sumArrowEquivProdArrow_symm_apply_inr]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [div_mul_div_comm, hc]

theorem star_pairVector_dotProduct (A B : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ) :
    star (pairVector A) ⬝ᵥ pairVector B = (∑ y, ∑ x, star (A y x) * B y x) / (q : ℂ) ^ n := by
  rw [← star_choiVector_dotProduct]
  exact sum_pairVector (fun w => star (choiVector A w) * choiVector B w)

theorem euclideanNorm_pairVector (A : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ) :
    euclideanNorm (pairVector A) = frobeniusNorm A / Real.sqrt ((q : ℝ) ^ n) := by
  rw [← euclideanNorm_choiVector, euclideanNorm, euclideanNorm]
  congr 1
  exact sum_pairVector (fun w => ‖choiVector A w‖ ^ 2)

theorem pairVector_sub (A B : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ) :
    pairVector (A - B) = pairVector A - pairVector B := by
  funext z
  simp [pairVector, choiVector, sub_div]

theorem pairVector_sum_smul {κ : Type*} (S : Finset κ) (c : κ → ℂ)
    (P : κ → Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ) :
    pairVector (∑ k ∈ S, c k • P k) = ∑ k ∈ S, c k • pairVector (P k) := by
  funext z
  simp [pairVector, choiVector, Finset.sum_apply, Finset.sum_div, mul_div_assoc]

def pairMatrix (a : Fin (q * q) → ℂ) : Matrix (Fin q) (Fin q) ℂ :=
  fun y x => a (finProdFinEquiv (x, y))

theorem pairVector_productOperator (W : Fin n → Matrix (Fin q) (Fin q) ℂ)
    (z : Fin n → Fin (q * q)) :
    pairVector (productOperator W) z =
      (∏ i, W i (finProdFinEquiv.symm (z i)).2 (finProdFinEquiv.symm (z i)).1) /
        (Real.sqrt ((q : ℝ) ^ n) : ℂ) := by
  simp [pairVector, choiVector, productOperator, pairSplit]

theorem productVector_eq_pairVector (hq : 0 < q) (v : Fin n → Fin (q * q) → ℂ) :
    productVector (D := fun _ => q * q) v =
      (Real.sqrt ((q : ℝ) ^ n) : ℂ) • pairVector (productOperator (fun i => pairMatrix (v i))) := by
  have hs : (Real.sqrt ((q : ℝ) ^ n) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (pow_pos (Nat.cast_pos.mpr hq) n)).ne'
  funext z
  rw [Pi.smul_apply, pairVector_productOperator, smul_eq_mul, mul_div_cancel₀ _ hs]
  simp [productVector, pairMatrix, -finProdFinEquiv_symm_apply]

theorem sum_norm_sq_pairMatrix (a : Fin (q * q) → ℂ) :
    ∑ y, ∑ x, ‖pairMatrix a y x‖ ^ 2 = ∑ k, ‖a k‖ ^ 2 := by
  rw [Finset.sum_comm, ← Fintype.sum_prod_type', ← finProdFinEquiv.sum_comp]
  rfl

end B0077
