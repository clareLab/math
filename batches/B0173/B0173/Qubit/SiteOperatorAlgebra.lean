module

public import B0173.Qubit.SiteOperator

@[expose] public section

namespace B0173

open Finset Matrix Function
open scoped ComplexOrder Kronecker

noncomputable section

variable {n : ℕ}

theorem update_eq_update_iff (c c' : Fin n → Fin 2) (i : Fin n) :
    update c i 0 = update c' i 0 ↔ ∀ k, k ≠ i → c k = c' k := by
  constructor
  · intro h k hk
    have h1 := congrFun h k
    rwa [update_of_ne hk, update_of_ne hk] at h1
  · intro h
    funext k
    by_cases hk : k = i
    · rw [hk, update_self, update_self]
    · rw [update_of_ne hk, update_of_ne hk, h k hk]

theorem siteOperator_eq_submatrix (A : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin n) :
    siteOperator A i =
      (A ⊗ₖ (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)).submatrix
        (fun c => (c i, update c i 0)) (fun c => (c i, update c i 0)) := by
  funext c c'
  simp only [siteOperator, submatrix_apply, kronecker_apply, Matrix.one_apply]
  by_cases h : ∀ k, k ≠ i → c k = c' k
  · rw [ite_eq_left h, ite_eq_left ((update_eq_update_iff c c' i).2 h), mul_one]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ((update_eq_update_iff c c' i).1 h')), mul_zero]

theorem posSemidef_siteOperator {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.PosSemidef) (i : Fin n) :
    (siteOperator A i).PosSemidef := by
  rw [siteOperator_eq_submatrix]
  exact (hA.kronecker PosSemidef.one).submatrix _

theorem siteOperator_add (A C : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin n) :
    siteOperator (A + C) i = siteOperator A i + siteOperator C i := by
  funext c c'
  simp only [siteOperator, Matrix.add_apply]
  split_ifs <;> simp

theorem siteOperator_sub (A C : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin n) :
    siteOperator (A - C) i = siteOperator A i - siteOperator C i := by
  funext c c'
  simp only [siteOperator, Matrix.sub_apply]
  split_ifs <;> simp

theorem siteOperator_smul (r : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin n) :
    siteOperator (r • A) i = r • siteOperator A i := by
  funext c c'
  simp only [siteOperator, Matrix.smul_apply]
  split_ifs <;> simp

theorem siteOperator_one (i : Fin n) : siteOperator (1 : Matrix (Fin 2) (Fin 2) ℂ) i = 1 := by
  funext c c'
  simp only [siteOperator, Matrix.one_apply]
  by_cases h : ∀ k, k ≠ i → c k = c' k
  · rw [ite_eq_left h]
    by_cases hci : c i = c' i
    · have hc : c = c' := by
        funext k
        by_cases hk : k = i
        · rw [hk]
          exact hci
        · exact h k hk
      rw [ite_eq_left hci, ite_eq_left hc]
    · have hc : c ≠ c' := by
        intro hc
        apply hci
        rw [hc]
      rw [ite_eq_right hci, ite_eq_right hc]
  · have hc : c ≠ c' := by
      intro hc
      apply h
      intro k _
      rw [hc]
    rw [ite_eq_right h, ite_eq_right hc]

theorem conjTranspose_siteOperator (A : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin n) :
    (siteOperator A i)ᴴ = siteOperator Aᴴ i := by
  funext c c'
  rw [conjTranspose_apply]
  unfold siteOperator
  by_cases h : ∀ k, k ≠ i → c k = c' k
  · have h' : ∀ k, k ≠ i → c' k = c k := fun k hk => (h k hk).symm
    rw [ite_eq_left h', ite_eq_left h, conjTranspose_apply]
  · have h' : ¬ ∀ k, k ≠ i → c' k = c k := fun h' => h fun k hk => (h' k hk).symm
    rw [ite_eq_right h', ite_eq_right h, star_zero]

theorem siteOperator_mul_left_apply (A : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin n)
    (X : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (c c' : Fin n → Fin 2) :
    (siteOperator A i * X) c c' = ∑ a, A (c i) a * X (update c i a) c' := by
  rw [Matrix.mul_apply]
  have h : ∀ c'', siteOperator A i c c'' * X c'' c' =
      if ∀ k, k ≠ i → c k = c'' k then A (c i) (c'' i) * X c'' c' else 0 := by
    intro c''
    by_cases hc : ∀ k, k ≠ i → c k = c'' k
    · rw [ite_eq_left hc, show siteOperator A i c c'' = A (c i) (c'' i) from ite_eq_left hc]
    · rw [ite_eq_right hc, show siteOperator A i c c'' = 0 from ite_eq_right hc, zero_mul]
  rw [Finset.sum_congr rfl fun c'' _ => h c'',
    sum_agree_update c i (fun c'' => A (c i) (c'' i) * X c'' c')]
  simp only [update_self]

theorem siteOperator_mul_siteOperator_same (A C : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin n) :
    siteOperator A i * siteOperator C i = siteOperator (A * C) i := by
  funext c c'
  rw [siteOperator_mul_left_apply]
  by_cases hcc : ∀ k, k ≠ i → c k = c' k
  · rw [show siteOperator (A * C) i c c' = (A * C) (c i) (c' i) from ite_eq_left hcc,
      Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 : ∀ k, k ≠ i → update c i a k = c' k := fun k hk => by
      rw [update_of_ne hk]
      exact hcc k hk
    rw [show siteOperator C i (update c i a) c' = C (update c i a i) (c' i) from ite_eq_left h1,
      update_self]
  · rw [show siteOperator (A * C) i c c' = 0 from ite_eq_right hcc]
    refine Finset.sum_eq_zero fun a _ => ?_
    have h1 : ¬ ∀ k, k ≠ i → update c i a k = c' k := fun h' => hcc fun k hk => by
      have h2 := h' k hk
      rwa [update_of_ne hk] at h2
    rw [show siteOperator C i (update c i a) c' = 0 from ite_eq_right h1, mul_zero]

theorem pairOperator_kronecker_swap (A C : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin n) :
    pairOperator (A ⊗ₖ C) i j = pairOperator (C ⊗ₖ A) j i := by
  funext c c'
  simp only [pairOperator, kronecker_apply]
  by_cases h : ∀ k, k ≠ i → k ≠ j → c k = c' k
  · rw [ite_eq_left h, ite_eq_left (fun k hj hi => h k hi hj), mul_comm]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h fun k hi hj => h' k hj hi)]

theorem siteOperator_mul_siteOperator (A C : Matrix (Fin 2) (Fin 2) ℂ) {i j : Fin n}
    (hij : i ≠ j) : siteOperator A i * siteOperator C j = pairOperator (A ⊗ₖ C) i j := by
  funext c c'
  rw [siteOperator_mul_left_apply]
  simp only [pairOperator, kronecker_apply]
  by_cases hcc : ∀ k, k ≠ i → k ≠ j → c k = c' k
  · rw [ite_eq_left hcc, Finset.sum_eq_single (c' i)]
    · have h1 : ∀ k, k ≠ j → update c i (c' i) k = c' k := by
        intro k hkj
        by_cases hki : k = i
        · rw [hki, update_self]
        · rw [update_of_ne hki]
          exact hcc k hki hkj
      rw [show siteOperator C j (update c i (c' i)) c' =
          C (update c i (c' i) j) (c' j) from ite_eq_left h1, update_of_ne hij.symm]
    · intro a _ ha
      have h1 : ¬ ∀ k, k ≠ j → update c i a k = c' k := by
        intro h'
        apply ha
        have h2 := h' i hij
        rwa [update_self] at h2
      rw [show siteOperator C j (update c i a) c' = 0 from ite_eq_right h1, mul_zero]
    · simp
  · rw [ite_eq_right hcc]
    refine Finset.sum_eq_zero fun a _ => ?_
    have h1 : ¬ ∀ k, k ≠ j → update c i a k = c' k := by
      intro h'
      apply hcc
      intro k hki hkj
      have h2 := h' k hkj
      rwa [update_of_ne hki] at h2
    rw [show siteOperator C j (update c i a) c' = 0 from ite_eq_right h1, mul_zero]

theorem siteOperator_commute (A C : Matrix (Fin 2) (Fin 2) ℂ) {i j : Fin n} (hij : i ≠ j) :
    siteOperator A i * siteOperator C j = siteOperator C j * siteOperator A i := by
  rw [siteOperator_mul_siteOperator A C hij, siteOperator_mul_siteOperator C A hij.symm,
    pairOperator_kronecker_swap]

theorem hamiltonian_kronecker (P B : Matrix (Fin 2) (Fin 2) ℂ) (w : Matrix (Fin n) (Fin n) ℝ) :
    hamiltonian (P ⊗ₖ B) w =
      ∑ i, siteOperator P i * ∑ j, (if i ≠ j then (w i j : ℂ) • siteOperator B j else 0) := by
  unfold hamiltonian
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hij
  · rw [mul_smul_comm, siteOperator_mul_siteOperator P B hij]
  · rw [mul_zero]

theorem exists_eq_conjTranspose_mul_self {m : Type} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.PosSemidef) : ∃ a : Matrix m m ℂ, A = aᴴ * a := by
  set U : Matrix m m ℂ := (hA.1.eigenvectorUnitary : Matrix m m ℂ)
  set S : Matrix m m ℂ := diagonal fun k => ((Real.sqrt (hA.1.eigenvalues k) : ℝ) : ℂ) with hSd
  refine ⟨S * star U, ?_⟩
  have hS : Sᴴ = S := by
    rw [hSd, diagonal_conjTranspose]
    congr 1
    funext k
    simp
  have hSS : S * S = diagonal (RCLike.ofReal ∘ hA.1.eigenvalues) := by
    rw [hSd, diagonal_mul_diagonal]
    congr 1
    funext k
    rw [Function.comp_apply, ← Complex.ofReal_mul, Real.mul_self_sqrt (hA.eigenvalues_nonneg k)]
    rfl
  have hstar : (star U)ᴴ = U := by rw [star_eq_conjTranspose, conjTranspose_conjTranspose]
  have hP : A = U * diagonal (RCLike.ofReal ∘ hA.1.eigenvalues) * star U :=
    hA.1.spectral_theorem.trans rfl
  rw [conjTranspose_mul, hstar, hS]
  rw [hP, ← hSS]
  simp only [mul_assoc]

theorem posSemidef_siteOperator_mul {P : Matrix (Fin 2) (Fin 2) ℂ} (hP : P.PosSemidef)
    (i : Fin n) {X : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hX : X.PosSemidef)
    (hc : ∀ A : Matrix (Fin 2) (Fin 2) ℂ, siteOperator A i * X = X * siteOperator A i) :
    (siteOperator P i * X).PosSemidef := by
  obtain ⟨a, rfl⟩ := exists_eq_conjTranspose_mul_self hP
  rw [← siteOperator_mul_siteOperator_same, ← conjTranspose_siteOperator, mul_assoc, hc a,
    ← mul_assoc]
  exact hX.conjTranspose_mul_mul_same _

end

end B0173
