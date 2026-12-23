module

public import B0077.Determinant.ProductOverlap

@[expose] public section

namespace B0077

open Finset Matrix Equiv

theorem norm_apply_le_one_of_mem_unitaryGroup {m : Type*} [Fintype m] [DecidableEq m]
    {V : Matrix m m ℂ} (hV : V ∈ unitaryGroup m ℂ) (a b : m) : ‖V a b‖ ≤ 1 := by
  have h' : ∑ c, ‖V c b‖ ^ 2 = 1 := sum_norm_sq_of_conjTranspose_mul_eq_one
    (by simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hV) b
  have hle : ‖V a b‖ ^ 2 ≤ 1 := h' ▸ Finset.single_le_sum (fun c _ => sq_nonneg ‖V c b‖)
    (Finset.mem_univ a)
  nlinarith [norm_nonneg (V a b)]

section Expansion

variable {n : ℕ}

def movedSet (π : Perm (Fin n)) : Finset (Fin n) := univ.filter fun i => π i ≠ i

def permutationFactor (π : Perm (Fin n)) (V : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (z : Fin n → Fin 2) (q : Fin n) : Matrix (Fin 2) (Fin 2) ℂ := fun a b =>
  if q ∈ movedSet π then (if a = z (π.symm q) then V q (z q) b else 0) else V q a b

def movedConfigurations (π : Perm (Fin n)) : Finset (Fin n → Fin 2) :=
  Fintype.piFinset fun q => if q ∈ movedSet π then univ else {0}

theorem card_movedConfigurations (π : Perm (Fin n)) :
    (movedConfigurations π).card = 2 ^ (movedSet π).card := by
  rw [movedConfigurations, Fintype.card_piFinset]
  have : ∀ q, (if q ∈ movedSet π then (univ : Finset (Fin 2)) else {0}).card =
      if q ∈ movedSet π then 2 else 1 := fun q => by split_ifs <;> simp
  simp only [this]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  congr 1
  simp

theorem permutationOperator_mul_productOperator_apply (π : Perm (Fin n))
    (V : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (y x : Fin n → Fin 2) :
    (permutationOperator (q := 2) π * productOperator V) y x = ∏ i, V i (y (π i)) (x i) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (y ∘ π)]
  · simp [permutationOperator, productOperator]
  · intro z _ hz
    simp [permutationOperator, hz]
  · simp

theorem permutationOperator_mul_productOperator_eq_sum (π : Perm (Fin n))
    (V : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (y x : Fin n → Fin 2) :
    (permutationOperator (q := 2) π * productOperator V) y x =
      ∑ z ∈ movedConfigurations π, productOperator (permutationFactor π V z) y x := by
  rw [permutationOperator_mul_productOperator_apply]
  set z₀ : Fin n → Fin 2 := fun i => if i ∈ movedSet π then y (π i) else 0
  have hmem : ∀ i, i ∈ movedSet π ↔ π i ≠ i := fun i => by simp [movedSet]
  have hmemπ : ∀ i, π i ∈ movedSet π ↔ i ∈ movedSet π := by
    intro i
    rw [hmem, hmem]
    exact ⟨fun h h' => h (by rw [h', h']), fun h h' => h (π.injective h')⟩
  have hz₀ : z₀ ∈ movedConfigurations π := by
    simp only [movedConfigurations, Fintype.mem_piFinset]
    intro q
    by_cases hq : q ∈ movedSet π <;> simp [z₀, hq]
  rw [Finset.sum_eq_single_of_mem (f := fun z => productOperator (permutationFactor π V z) y x)
    z₀ hz₀]
  · simp only [productOperator, permutationFactor]
    refine Finset.prod_congr rfl fun q _ => ?_
    by_cases hq : q ∈ movedSet π
    · have hq' : π.symm q ∈ movedSet π := by
        rw [← hmemπ, Equiv.apply_symm_apply]
        exact hq
      simp [hq, z₀, hq']
    · have : π q = q := by
        by_contra h
        exact hq ((hmem q).mpr h)
      simp [hq, this]
  · intro z hz hne
    obtain ⟨i, hi⟩ : ∃ i, z i ≠ z₀ i := not_forall.mp fun h => hne (funext h)
    have hiM : i ∈ movedSet π := by
      by_contra hiM
      have h1 : z i = 0 := by
        have := Fintype.mem_piFinset.mp hz i
        simpa [hiM] using this
      exact hi (by simp [z₀, hiM, h1])
    have hne' : z i ≠ y (π i) := by simpa [z₀, hiM] using hi
    refine Finset.prod_eq_zero (Finset.mem_univ (π i)) ?_
    simp only [permutationFactor, (hmemπ i).mpr hiM, ↓reduceIte, Equiv.symm_apply_apply]
    rw [ite_eq_right (Ne.symm hne')]

end Expansion

section FewMovedSites

variable {r K n : ℕ} (hn : K * (r * r) + K = n)

theorem norm_sum_star_permutation_mul_determinantOperator_le (hK : 0 < K) (π : Perm (Fin n))
    (V : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (hV : ∀ i, V i ∈ unitaryGroup (Fin 2) ℂ) :
    ‖∑ y, ∑ x, star ((permutationOperator (q := 2) π * productOperator V) y x) *
      determinantOperator (r := r) hn y x‖ ≤
      2 ^ (movedSet π).card * (2 ^ n * Real.sqrt K / Real.sqrt r.factorial) := by
  have e : ∑ y, ∑ x, star ((permutationOperator (q := 2) π * productOperator V) y x) *
      determinantOperator (r := r) hn y x = ∑ z ∈ movedConfigurations π,
        ∑ y, ∑ x, star (productOperator (permutationFactor π V z) y x) *
          determinantOperator (r := r) hn y x := by
    simp only [permutationOperator_mul_productOperator_eq_sum, star_sum, Finset.sum_mul]
    exact (Finset.sum_congr rfl fun y _ => Finset.sum_comm).trans Finset.sum_comm
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  have hb : ∀ z ∈ movedConfigurations π, ‖∑ y, ∑ x, star (productOperator
      (permutationFactor π V z) y x) * determinantOperator (r := r) hn y x‖ ≤
      2 ^ n * Real.sqrt K / Real.sqrt r.factorial := by
    intro z _
    refine norm_sum_star_productOperator_mul_determinantOperator_le hn hK _ fun q a b => ?_
    simp only [permutationFactor]
    split_ifs
    · exact norm_apply_le_one_of_mem_unitaryGroup (hV q) _ _
    · simp
    · exact norm_apply_le_one_of_mem_unitaryGroup (hV q) _ _
  refine (Finset.sum_le_sum hb).trans ?_
  rw [Finset.sum_const, card_movedConfigurations, nsmul_eq_mul]
  push_cast
  rfl

end FewMovedSites

end B0077
