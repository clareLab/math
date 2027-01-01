module

public import B0077.Determinant.ChoiPermutation

@[expose] public section

namespace B0077

open Finset Matrix Equiv

section Separated

variable {n : ℕ}

theorem exists_separatedSet (π : Perm (Fin n)) :
    ∃ S : Finset (Fin n), S ⊆ movedSet π ∧ (∀ i ∈ S, π i ∉ S) ∧
      (movedSet π).card ≤ 3 * S.card := by
  set 𝒮 := (movedSet π).powerset.filter fun S => ∀ i ∈ S, π i ∉ S
  have hne : 𝒮.Nonempty := ⟨∅, by simp [𝒮]⟩
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image 𝒮 Finset.card hne
  simp only [𝒮, Finset.mem_filter, Finset.mem_powerset] at hS
  obtain ⟨hSM, hsep⟩ := hS
  have hmov : ∀ j, j ∈ movedSet π ↔ π j ≠ j := fun j => by simp [movedSet]
  refine ⟨S, hSM, hsep, ?_⟩
  have hcover : movedSet π ⊆ S ∪ S.image π.symm ∪ S.image π := by
    intro j hj
    by_contra hc
    simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hc
    obtain ⟨⟨hjS, hj1⟩, hj2⟩ := hc
    have hπj : π j ∉ S := fun h => hj1 (π j) h (by simp)
    have hπj' : ∀ i ∈ S, π i ≠ j := fun i hi h => hj2 i hi h
    have hnew : insert j S ∈ 𝒮 := by
      simp only [𝒮, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.insert_subset hj hSM, fun i hi => ?_⟩
      rw [Finset.mem_insert] at hi ⊢
      rcases hi with rfl | hi
      · exact fun h => h.elim (fun h' => (hmov i).mp hj h') hπj
      · exact fun h => h.elim (fun h' => hπj' i hi h') (hsep i hi)
    have := hmax _ hnew
    rw [Finset.card_insert_of_notMem hjS] at this
    omega
  calc (movedSet π).card ≤ (S ∪ S.image π.symm ∪ S.image π).card := Finset.card_le_card hcover
    _ ≤ (S ∪ S.image π.symm).card + (S.image π).card := Finset.card_union_le _ _
    _ ≤ S.card + (S.image π.symm).card + (S.image π).card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ S.card + S.card + S.card :=
        Nat.add_le_add (Nat.add_le_add_left Finset.card_image_le _) Finset.card_image_le
    _ = 3 * S.card := by ring

theorem card_freeSet_add_le (π : Perm (Fin n)) {S : Finset (Fin n)} (hS : ∀ i ∈ S, π i ∉ S) :
    (freeSet π S).card + 2 * S.card ≤ n := by
  have hdisj : Disjoint S (S.image π.symm) := by
    rw [Finset.disjoint_left]
    intro i hi himg
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp himg
    exact hS _ hi (by simpa using hk)
  have hcard : (S ∪ S.image π.symm).card = 2 * S.card := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ π.symm.injective]
    ring
  have hsub : freeSet π S ⊆ (S ∪ S.image π.symm)ᶜ := by
    intro i hi
    simp only [freeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
    refine ⟨hi.1, fun k hk h => hi.2 ?_⟩
    rw [← h, Equiv.apply_symm_apply]
    exact hk
  have h := Finset.card_le_card hsub
  rw [Finset.card_compl, Fintype.card_fin, hcard] at h
  have h2 : 2 * S.card ≤ n := by
    have := Finset.card_le_univ (S ∪ S.image π.symm)
    rw [hcard, Fintype.card_fin] at this
    exact this
  omega

end Separated

section SeparatedSet

variable {r K n : ℕ} (hn : K * (r * r) + K = n)

theorem schmidtRankLE_operatorFunction (A : Finset (Fin n)) :
    SchmidtRankLE A (operatorFunction (r := r) hn) (K * (2 * r).choose r) := by
  rw [← one_mul (K * (2 * r).choose r)]
  exact ((SchmidtRankLE.prod_apply (controlIndicator hn)).mul
    (SchmidtRankLE.sum fun l => schmidtRankLE_term hn A l)).congr fun _ => rfl

theorem sum_star_mul_eq_sum_choiVector (P W : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    ∑ y, ∑ x, star (P y x) * W y x =
      2 ^ n * ∑ w, star (choiVector P w) * choiVector W w := by
  have hc : ((Real.sqrt (2 ^ n) : ℝ) : ℂ) * (Real.sqrt (2 ^ n) : ℂ) = 2 ^ n := by
    exact_mod_cast ofReal_sqrt_pow_mul_self 2 n
  have hc0 : ((Real.sqrt (2 ^ n) : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    positivity
  rw [← (Equiv.sumArrowEquivProdArrow (Fin n) (Fin n) (Fin 2)).symm.sum_comp,
    Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [choiVector, Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_symm_mk, Sum.elim_inl,
    Sum.elim_inr, star_div₀, Complex.star_def, Complex.conj_ofReal]
  rw [← hc]
  field_simp
  rfl

theorem sum_choiVector_eq_matricization (ψ φ : (Fin n ⊕ Fin n → Fin 2) → ℂ)
    (A : Finset (Fin n ⊕ Fin n)) :
    ∑ w, star (ψ w) * φ w = ∑ u, ∑ v, star (matricization (D := fun _ => 2) ψ A u v) *
      matricization (D := fun _ => 2) φ A u v := by
  rw [← (Equiv.piEquivPiSubtypeProd (· ∈ A) (fun _ : Fin n ⊕ Fin n => Fin 2)).symm.sum_comp,
    Fintype.sum_prod_type]
  rfl

theorem norm_sum_star_permutation_mul_le (π : Perm (Fin n))
    (V : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (hV : ∀ i, V i ∈ unitaryGroup (Fin 2) ℂ)
    {S : Finset (Fin n)} (hS : ∀ i ∈ S, π i ∉ S) :
    ‖∑ y, ∑ x, star ((permutationOperator (q := 2) π * productOperator V) y x) *
      determinantOperator (r := r) hn y x‖ ≤
      2 ^ n * (Real.sqrt (((K * (2 * r).choose r : ℕ) : ℝ)) *
        Real.sqrt ((2 : ℝ) ^ (freeSet π S).card / 2 ^ n) *
        (frobeniusNorm (determinantOperator (r := r) hn) / Real.sqrt (2 ^ n))) := by
  rw [sum_star_mul_eq_sum_choiVector, sum_choiVector_eq_matricization _ _ (S.disjSum S),
    norm_mul]
  have h2 : ‖(2 : ℂ) ^ n‖ = 2 ^ n := by simp
  rw [h2]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hB := matricization_mul_conjTranspose π V S hV hS
  have hA := rank_matricization_choiVector_le (q := 2) two_pos (determinantOperator (r := r) hn)
    S (schmidtRankLE_operatorFunction hn S) (determinantOperator_eq hn)
  have h := norm_sum_star_mul_le _ _ hB hA
  rw [frobeniusNorm_matricization, euclideanNorm_choiVector] at h
  exact h

end SeparatedSet

end B0077
