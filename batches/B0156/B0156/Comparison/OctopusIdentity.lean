module

public import B0156.Comparison.GroupRingPositivity
public import B0156.Comparison.InjectiveSum

@[expose] public section

namespace B0156

open Matrix Equiv Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {ι : Type*} [Fintype ι] [DecidableEq ι]

section Transpositions

variable (ρ : Perm V →* Matrix ι ι ℂ)

omit [Fintype V] in
lemma rep_swap_mul_self (y z : V) : ρ (swap y z) * ρ (swap y z) = 1 := by
  rw [← map_mul, swap_mul_self, map_one]

omit [Fintype V] in
lemma rep_swap_comm (y z : V) : ρ (swap y z) = ρ (swap z y) := by
  rw [swap_comm]

omit [Fintype V] in
lemma swap_mul_swap_cyclic {p q r : V} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    swap p q * swap q r = swap q r * swap r p := by
  ext y
  by_cases h1 : y = p
  · subst h1
    simp [swap_apply_of_ne_of_ne, hpq, hpr]
  by_cases h2 : y = q
  · subst h2
    simp [swap_apply_of_ne_of_ne, hqr, hpq.symm, hpr.symm, hqr.symm]
  by_cases h3 : y = r
  · subst h3
    simp [swap_apply_of_ne_of_ne, hpq, hpr]
  simp [swap_apply_of_ne_of_ne, h1, h2, h3]

omit [Fintype V] in
lemma rep_swap_mul_swap_cyclic {p q r : V} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ρ (swap p q) * ρ (swap q r) = ρ (swap q r) * ρ (swap r p) := by
  rw [← map_mul, ← map_mul, swap_mul_swap_cyclic hpq hpr hqr]

omit [Fintype V] in
lemma representationSum_fourSetList_expand (a b c d : V) :
    representationSum ρ (fourSetList a b c d) =
      (2 : ℂ) • (1 : Matrix ι ι ℂ) +
        (2 : ℂ) • (ρ (swap a b) * ρ (swap c d) + ρ (swap a c) * ρ (swap b d) +
          ρ (swap a d) * ρ (swap b c)) -
        (ρ (swap a b) * ρ (swap b c) + ρ (swap a c) * ρ (swap c b) +
          ρ (swap a b) * ρ (swap b d) + ρ (swap a d) * ρ (swap d b) +
          ρ (swap a c) * ρ (swap c d) + ρ (swap a d) * ρ (swap d c) +
          ρ (swap b c) * ρ (swap c d) + ρ (swap b d) * ρ (swap d c)) := by
  simp only [fourSetList, representationSum_cons, representationSum_nil, map_one, map_mul]
  push_cast
  module

end Transpositions

section Split

lemma sum_sum_offDiag_split {N : Type*} [AddCommMonoid N] {i j : V} (hij : i ≠ j)
    (F : V → V → N) :
    ∑ k, ∑ l, (if k = l then 0 else F k l) =
      F i j + F j i + ∑ l, (if l = i ∨ l = j then 0 else F i l) +
        ∑ l, (if l = i ∨ l = j then 0 else F j l) +
        ∑ k, (if k = i ∨ k = j then 0 else F k i) +
        ∑ k, (if k = i ∨ k = j then 0 else F k j) +
        ∑ k, ∑ l, (if k = i ∨ k = j ∨ l = i ∨ l = j ∨ k = l then 0 else F k l) := by
  have key : ∀ k l, (if k = l then 0 else F k l) =
      (if k = i then (if l = j then F k l else 0) else 0) +
      (if k = j then (if l = i then F k l else 0) else 0) +
      (if k = i then (if l = i ∨ l = j then 0 else F k l) else 0) +
      (if k = j then (if l = i ∨ l = j then 0 else F k l) else 0) +
      (if l = i then (if k = i ∨ k = j then 0 else F k l) else 0) +
      (if l = j then (if k = i ∨ k = j then 0 else F k l) else 0) +
      (if k = i ∨ k = j ∨ l = i ∨ l = j ∨ k = l then 0 else F k l) := by
    intro k l
    by_cases h1 : k = i <;> by_cases h2 : k = j <;> by_cases h3 : l = i <;>
      by_cases h4 : l = j <;> by_cases h5 : k = l <;> simp_all
  have e1 : ∑ k, ∑ l, (if k = i then (if l = j then F k l else 0) else 0) = F i j := by
    rw [sum_comm]
    simp
  have e2 : ∑ k, ∑ l, (if k = j then (if l = i then F k l else 0) else 0) = F j i := by
    rw [sum_comm]
    simp
  have e3 : ∑ k, ∑ l, (if k = i then (if l = i ∨ l = j then 0 else F k l) else 0) =
      ∑ l, (if l = i ∨ l = j then 0 else F i l) := by
    rw [sum_comm]
    simp
  have e4 : ∑ k, ∑ l, (if k = j then (if l = i ∨ l = j then 0 else F k l) else 0) =
      ∑ l, (if l = i ∨ l = j then 0 else F j l) := by
    rw [sum_comm]
    simp
  have e5 : ∑ k, ∑ l, (if l = i then (if k = i ∨ k = j then 0 else F k l) else 0) =
      ∑ k, (if k = i ∨ k = j then 0 else F k i) := by
    simp
  have e6 : ∑ k, ∑ l, (if l = j then (if k = i ∨ k = j then 0 else F k l) else 0) =
      ∑ k, (if k = i ∨ k = j then 0 else F k j) := by
    simp
  simp only [key, sum_add_distrib]
  rw [e1, e2, e3, e4, e5, e6]

end Split

section Expansion

variable (ρ : Perm V →* Matrix ι ι ℂ) (c : V → ℂ)

lemma pairSum_mul_self :
    (∑ i, ∑ j, if i = j then 0 else (c i * c j) • ρ (swap i j)) *
        (∑ i, ∑ j, if i = j then 0 else (c i * c j) • ρ (swap i j)) =
      (∑ i, ∑ j, if i = j then 0 else (2 * c i ^ 2 * c j ^ 2) • (1 : Matrix ι ι ℂ)) +
        (∑ i, ∑ j, ∑ l, if i = j ∨ l = i ∨ l = j then 0 else
          (c i * c j * c l) • ((2 * c i) • (ρ (swap i j) * ρ (swap i l)) +
            (2 * c j) • (ρ (swap i j) * ρ (swap j l)))) +
        ∑ i, ∑ j, ∑ k, ∑ l, if i = j ∨ k = i ∨ k = j ∨ l = i ∨ l = j ∨ k = l then 0 else
          (c i * c j * c k * c l) • (ρ (swap i j) * ρ (swap k l)) := by
  simp_rw [sum_mul]
  simp_rw [mul_sum]
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · simp [hij]
  have hF : ∀ k l, (if i = j then 0 else (c i * c j) • ρ (swap i j)) *
      (if k = l then 0 else (c k * c l) • ρ (swap k l)) =
      if k = l then 0 else (c i * c j * c k * c l) • (ρ (swap i j) * ρ (swap k l)) := by
    intro k l
    rw [ite_eq_right hij]
    split_ifs
    · simp
    · rw [smul_mul_smul_comm, show c i * c j * (c k * c l) = c i * c j * c k * c l by ring]
  simp only [hF]
  rw [sum_sum_offDiag_split hij
    (fun k l => (c i * c j * c k * c l) • (ρ (swap i j) * ρ (swap k l)))]
  simp only [hij, false_or, ↓reduceIte]
  have hd : (c i * c j * c i * c j) • (ρ (swap i j) * ρ (swap i j)) +
      (c i * c j * c j * c i) • (ρ (swap i j) * ρ (swap j i)) =
      (2 * c i ^ 2 * c j ^ 2) • (1 : Matrix ι ι ℂ) := by
    rw [rep_swap_comm ρ j i, rep_swap_mul_self]
    module
  have hs : ∑ l, (if l = i ∨ l = j then 0 else
        (c i * c j * c i * c l) • (ρ (swap i j) * ρ (swap i l))) +
      ∑ l, (if l = i ∨ l = j then 0 else
        (c i * c j * c j * c l) • (ρ (swap i j) * ρ (swap j l))) +
      ∑ k, (if k = i ∨ k = j then 0 else
        (c i * c j * c k * c i) • (ρ (swap i j) * ρ (swap k i))) +
      ∑ k, (if k = i ∨ k = j then 0 else
        (c i * c j * c k * c j) • (ρ (swap i j) * ρ (swap k j))) =
      ∑ l, (if l = i ∨ l = j then 0 else
        (c i * c j * c l) • ((2 * c i) • (ρ (swap i j) * ρ (swap i l)) +
          (2 * c j) • (ρ (swap i j) * ρ (swap j l)))) := by
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    split_ifs
    · simp
    · rw [rep_swap_comm ρ l i, rep_swap_comm ρ l j]
      module
  rw [hd, ← hs]
  abel

end Expansion

section Reindex

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {k : ℕ} (c : V → ℂ)

lemma injectiveSum_reindex (σ : Perm (Fin k)) {G G' : (Fin k → V) → M}
    (h : ∀ f, G (f ∘ σ) = G' f) :
    injectiveSum (fun f => ∏ i, c (f i)) G' = injectiveSum (fun f => ∏ i, c (f i)) G := by
  rw [← injectiveSum_comp σ (fun f => ∏ i, c (f i)) G]
  refine injectiveSum_congr fun f _ => ?_
  simp only [h f, Function.comp_apply]
  rw [Equiv.prod_comp σ (fun i => c (f i))]

end Reindex

section Identity

variable (ρ : Perm V →* Matrix ι ι ℂ) (c : V → ℂ)

lemma injectiveSum_fourSetList :
    injectiveSum (fun f : Fin 4 → V => ∏ i, c (f i))
        (fun f => representationSum ρ (fourSetList (f 0) (f 1) (f 2) (f 3))) =
      (2 : ℂ) • injectiveSum (fun f : Fin 4 → V => ∏ i, c (f i)) (fun _ => (1 : Matrix ι ι ℂ)) +
        (6 : ℂ) • injectiveSum (fun f : Fin 4 → V => ∏ i, c (f i))
          (fun f => ρ (swap (f 0) (f 1)) * ρ (swap (f 2) (f 3))) -
        (8 : ℂ) • injectiveSum (fun f : Fin 4 → V => ∏ i, c (f i))
          (fun f => ρ (swap (f 1) (f 2)) * ρ (swap (f 2) (f 3))) := by
  simp only [representationSum_fourSetList_expand, injectiveSum_add, injectiveSum_sub,
    injectiveSum_smul]
  have r1 := injectiveSum_reindex c (swap (1 : Fin 4) 2)
    (G := fun f => ρ (swap (f 0) (f 1)) * ρ (swap (f 2) (f 3)))
    (G' := fun f => ρ (swap (f 0) (f 2)) * ρ (swap (f 1) (f 3)))
    (fun f => by simp +decide [swap_apply_def])
  have r2 := injectiveSum_reindex c (swap (1 : Fin 4) 2 * swap 1 3)
    (G := fun f => ρ (swap (f 0) (f 1)) * ρ (swap (f 2) (f 3)))
    (G' := fun f => ρ (swap (f 0) (f 3)) * ρ (swap (f 1) (f 2)))
    (fun f => by simp +decide [swap_apply_def])
  have z1 := injectiveSum_reindex c (swap (0 : Fin 4) 1 * swap 0 2 * swap 0 3)
    (G := fun f => ρ (swap (f 1) (f 2)) * ρ (swap (f 2) (f 3)))
    (G' := fun f => ρ (swap (f 0) (f 1)) * ρ (swap (f 1) (f 2)))
    (fun f => by simp +decide [swap_apply_def])
  have z2 := injectiveSum_reindex c (swap (0 : Fin 4) 1 * swap 0 3)
    (G := fun f => ρ (swap (f 1) (f 2)) * ρ (swap (f 2) (f 3)))
    (G' := fun f => ρ (swap (f 0) (f 2)) * ρ (swap (f 2) (f 1)))
    (fun f => by simp +decide [swap_apply_def])
  have z3 := injectiveSum_reindex c (swap (0 : Fin 4) 1 * swap 0 2)
    (G := fun f => ρ (swap (f 1) (f 2)) * ρ (swap (f 2) (f 3)))
    (G' := fun f => ρ (swap (f 0) (f 1)) * ρ (swap (f 1) (f 3)))
    (fun f => by simp +decide [swap_apply_def])
  have z4 := injectiveSum_reindex c (swap (0 : Fin 4) 1 * swap 0 3 * swap 0 2)
    (G := fun f => ρ (swap (f 1) (f 2)) * ρ (swap (f 2) (f 3)))
    (G' := fun f => ρ (swap (f 0) (f 3)) * ρ (swap (f 3) (f 1)))
    (fun f => by simp +decide [swap_apply_def])
  have z5 := injectiveSum_reindex c (swap (0 : Fin 4) 1)
    (G := fun f => ρ (swap (f 1) (f 2)) * ρ (swap (f 2) (f 3)))
    (G' := fun f => ρ (swap (f 0) (f 2)) * ρ (swap (f 2) (f 3)))
    (fun f => by simp +decide [swap_apply_def])
  have z6 := injectiveSum_reindex c (swap (0 : Fin 4) 1 * swap 2 3)
    (G := fun f => ρ (swap (f 1) (f 2)) * ρ (swap (f 2) (f 3)))
    (G' := fun f => ρ (swap (f 0) (f 3)) * ρ (swap (f 3) (f 2)))
    (fun f => by simp +decide [swap_apply_def])
  have z7 := injectiveSum_reindex c (swap (2 : Fin 4) 3)
    (G := fun f => ρ (swap (f 1) (f 2)) * ρ (swap (f 2) (f 3)))
    (G' := fun f => ρ (swap (f 1) (f 3)) * ρ (swap (f 3) (f 2)))
    (fun f => by simp +decide [swap_apply_def])
  rw [r1, r2, z1, z2, z3, z4, z5, z6, z7]
  module

lemma injectiveSum_overlap (hc : ∑ t, c t = 0) :
    injectiveSum (fun f : Fin 3 → V => ∏ i, c (f i))
        (fun f => (2 * c (f 0)) • (ρ (swap (f 0) (f 1)) * ρ (swap (f 0) (f 2))) +
          (2 * c (f 1)) • (ρ (swap (f 0) (f 1)) * ρ (swap (f 1) (f 2)))) =
      (-(4 / 3) : ℂ) • injectiveSum (fun f : Fin 4 → V => ∏ i, c (f i))
        (fun f => ρ (swap (f 1) (f 2)) * ρ (swap (f 2) (f 3))) := by
  have h0 : injectiveSum (fun f : Fin 3 → V => ∏ i, c (f i))
        (fun f => (2 * c (f 0)) • (ρ (swap (f 0) (f 1)) * ρ (swap (f 0) (f 2))) +
          (2 * c (f 1)) • (ρ (swap (f 0) (f 1)) * ρ (swap (f 1) (f 2)))) =
      (2 : ℂ) • injectiveSum (fun f : Fin 3 → V => ∏ i, c (f i))
          (fun f => c (f 0) • (ρ (swap (f 1) (f 0)) * ρ (swap (f 0) (f 2)))) +
        (2 : ℂ) • injectiveSum (fun f : Fin 3 → V => ∏ i, c (f i))
          (fun f => c (f 1) • (ρ (swap (f 0) (f 1)) * ρ (swap (f 1) (f 2)))) := by
    rw [← injectiveSum_smul, ← injectiveSum_smul, ← injectiveSum_add]
    refine injectiveSum_congr fun f _ => ?_
    rw [rep_swap_comm ρ (f 1) (f 0)]
    module
  have h1 := injectiveSum_reindex c (swap (0 : Fin 3) 1)
    (G := fun f => c (f 1) • (ρ (swap (f 0) (f 1)) * ρ (swap (f 1) (f 2))))
    (G' := fun f => c (f 0) • (ρ (swap (f 1) (f 0)) * ρ (swap (f 0) (f 2))))
    (fun f => by simp +decide [swap_apply_def])
  have h2 : injectiveSum (fun f : Fin 3 → V => ∏ i, c (f i))
        (fun f => c (f 1) • (ρ (swap (f 0) (f 1)) * ρ (swap (f 1) (f 2)))) =
      injectiveSum (fun f : Fin 3 → V => ∏ i, c (f i))
        (fun f => c (f 0) • (ρ (swap (f 0) (f 1)) * ρ (swap (f 1) (f 2)))) := by
    rw [← injectiveSum_reindex c (swap (0 : Fin 3) 1 * swap 1 2)
      (G := fun f => c (f 0) • (ρ (swap (f 0) (f 1)) * ρ (swap (f 1) (f 2))))
      (G' := fun f => c (f 1) • (ρ (swap (f 1) (f 2)) * ρ (swap (f 2) (f 0))))
      (fun f => by simp +decide [swap_apply_def])]
    refine injectiveSum_congr fun f hf => ?_
    rw [rep_swap_mul_swap_cyclic ρ (hf.ne (by decide)) (hf.ne (by decide)) (hf.ne (by decide))]
  have h3 : injectiveSum (fun f : Fin 3 → V => ∏ i, c (f i))
        (fun f => c (f 2) • (ρ (swap (f 0) (f 1)) * ρ (swap (f 1) (f 2)))) =
      injectiveSum (fun f : Fin 3 → V => ∏ i, c (f i))
        (fun f => c (f 0) • (ρ (swap (f 0) (f 1)) * ρ (swap (f 1) (f 2)))) := by
    rw [← injectiveSum_reindex c (swap (0 : Fin 3) 2 * swap 1 2)
      (G := fun f => c (f 0) • (ρ (swap (f 0) (f 1)) * ρ (swap (f 1) (f 2))))
      (G' := fun f => c (f 2) • (ρ (swap (f 2) (f 0)) * ρ (swap (f 0) (f 1))))
      (fun f => by simp +decide [swap_apply_def])]
    refine injectiveSum_congr fun f hf => ?_
    rw [rep_swap_mul_swap_cyclic ρ (hf.ne (by decide)) (hf.ne (by decide)) (hf.ne (by decide)),
      rep_swap_mul_swap_cyclic ρ (hf.ne (by decide)) (hf.ne (by decide)) (hf.ne (by decide))]
  have h4 : injectiveSum (fun f : Fin 3 → V => ∏ i, c (f i))
        (fun f => c (f 0) • (ρ (swap (f 0) (f 1)) * ρ (swap (f 1) (f 2)))) +
      injectiveSum (fun f : Fin 3 → V => ∏ i, c (f i))
        (fun f => c (f 1) • (ρ (swap (f 0) (f 1)) * ρ (swap (f 1) (f 2)))) +
      injectiveSum (fun f : Fin 3 → V => ∏ i, c (f i))
        (fun f => c (f 2) • (ρ (swap (f 0) (f 1)) * ρ (swap (f 1) (f 2)))) =
      -injectiveSum (fun f : Fin 4 → V => ∏ i, c (f i))
        (fun f => ρ (swap (f 1) (f 2)) * ρ (swap (f 2) (f 3))) := by
    rw [← injectiveSum_add, ← injectiveSum_add]
    have := injectiveSum_tail c hc
      (fun g : Fin 3 → V => ρ (swap (g 0) (g 1)) * ρ (swap (g 1) (g 2)))
    rw [show (fun f : Fin 4 → V => ρ (swap (f 1) (f 2)) * ρ (swap (f 2) (f 3))) =
      fun f => ρ (swap (Fin.tail f 0) (Fin.tail f 1)) * ρ (swap (Fin.tail f 1) (Fin.tail f 2))
      from rfl, this, neg_neg]
    refine injectiveSum_congr fun f _ => ?_
    rw [Fin.sum_univ_three, add_smul, add_smul]
  rw [h0, h1]
  have h5 : (3 : ℂ) • injectiveSum (fun f : Fin 3 → V => ∏ i, c (f i))
        (fun f => c (f 1) • (ρ (swap (f 0) (f 1)) * ρ (swap (f 1) (f 2)))) =
      -injectiveSum (fun f : Fin 4 → V => ∏ i, c (f i))
        (fun f => ρ (swap (f 1) (f 2)) * ρ (swap (f 2) (f 3))) := by
    rw [← h4, h3, ← h2]
    module
  have h6 : injectiveSum (fun f : Fin 3 → V => ∏ i, c (f i))
        (fun f => c (f 1) • (ρ (swap (f 0) (f 1)) * ρ (swap (f 1) (f 2)))) =
      (1 / 3 : ℂ) • -injectiveSum (fun f : Fin 4 → V => ∏ i, c (f i))
        (fun f => ρ (swap (f 1) (f 2)) * ρ (swap (f 2) (f 3))) := by
    rw [← h5, smul_smul]
    norm_num
  rw [h6]
  module

omit [Fintype ι] in
lemma injectiveSum_four_one (hc : ∑ t, c t = 0) :
    injectiveSum (fun f : Fin 4 → V => ∏ i, c (f i)) (fun _ => (1 : Matrix ι ι ℂ)) =
      (3 * (∑ i, ∑ j, if i = j then 0 else c i ^ 2 * c j ^ 2) - 3 * ∑ t, c t ^ 4) •
        (1 : Matrix ι ι ℂ) := by
  have s1 := injectiveSum_tail c hc (fun _ : Fin 3 → V => (1 : Matrix ι ι ℂ))
  have s2a := injectiveSum_reindex c (swap (0 : Fin 3) 2)
    (G := fun g => c (g 2) • (1 : Matrix ι ι ℂ)) (G' := fun g => c (g 0) • (1 : Matrix ι ι ℂ))
    (fun f => by simp +decide)
  have s2b := injectiveSum_reindex c (swap (1 : Fin 3) 2)
    (G := fun g => c (g 2) • (1 : Matrix ι ι ℂ)) (G' := fun g => c (g 1) • (1 : Matrix ι ι ℂ))
    (fun f => by simp +decide)
  have s2 : injectiveSum (fun g : Fin 3 → V => ∏ i, c (g i))
        (fun g => (∑ i, c (g i)) • (1 : Matrix ι ι ℂ)) =
      (3 : ℂ) • injectiveSum (fun g : Fin 3 → V => ∏ i, c (g i))
        (fun g => c (g 2) • (1 : Matrix ι ι ℂ)) := by
    have e : injectiveSum (fun g : Fin 3 → V => ∏ i, c (g i))
        (fun g => (∑ i, c (g i)) • (1 : Matrix ι ι ℂ)) =
        injectiveSum (fun g : Fin 3 → V => ∏ i, c (g i))
          (fun g => c (g 0) • (1 : Matrix ι ι ℂ)) +
        injectiveSum (fun g : Fin 3 → V => ∏ i, c (g i))
          (fun g => c (g 1) • (1 : Matrix ι ι ℂ)) +
        injectiveSum (fun g : Fin 3 → V => ∏ i, c (g i))
          (fun g => c (g 2) • (1 : Matrix ι ι ℂ)) := by
      rw [← injectiveSum_add, ← injectiveSum_add]
      refine injectiveSum_congr fun g _ => ?_
      rw [Fin.sum_univ_three, add_smul, add_smul]
    rw [e, s2a, s2b]
    module
  have s3 := injectiveSum_tail c hc (fun h : Fin 2 → V => c (h 1) • (1 : Matrix ι ι ℂ))
  have s4 : injectiveSum (fun h : Fin 2 → V => ∏ i, c (h i))
        (fun h => (∑ i, c (h i)) • c (h 1) • (1 : Matrix ι ι ℂ)) =
      injectiveSum (fun h : Fin 2 → V => ∏ i, c (h i))
          (fun h => (c (h 0) * c (h 1)) • (1 : Matrix ι ι ℂ)) +
        injectiveSum (fun h : Fin 2 → V => ∏ i, c (h i))
          (fun h => (c (h 1) ^ 2) • (1 : Matrix ι ι ℂ)) := by
    rw [← injectiveSum_add]
    refine injectiveSum_congr fun h _ => ?_
    rw [Fin.sum_univ_two]
    module
  have s5 := injectiveSum_tail c hc (fun g : Fin 1 → V => (c (g 0) ^ 2) • (1 : Matrix ι ι ℂ))
  have s6 : injectiveSum (fun g : Fin 1 → V => ∏ i, c (g i))
        (fun g => (∑ i, c (g i)) • (c (g 0) ^ 2) • (1 : Matrix ι ι ℂ)) =
      (∑ t, c t ^ 4) • (1 : Matrix ι ι ℂ) := by
    rw [injectiveSum_one, sum_smul]
    refine sum_congr rfl fun t _ => ?_
    simp only [Fin.prod_univ_one, Fin.sum_univ_one, Matrix.cons_val_zero, smul_smul]
    ring_nf
  have s7 : injectiveSum (fun h : Fin 2 → V => ∏ i, c (h i))
        (fun h => (c (h 0) * c (h 1)) • (1 : Matrix ι ι ℂ)) =
      (∑ i, ∑ j, if i = j then 0 else c i ^ 2 * c j ^ 2) • (1 : Matrix ι ι ℂ) := by
    rw [injectiveSum_two, sum_smul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_smul]
    refine sum_congr rfl fun j _ => ?_
    split_ifs
    · simp
    · simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, smul_smul]
      ring_nf
  have t1 : injectiveSum (fun f : Fin 4 → V => ∏ i, c (f i)) (fun _ => (1 : Matrix ι ι ℂ)) =
      -injectiveSum (fun g : Fin 3 → V => ∏ i, c (g i))
        (fun g => (∑ i, c (g i)) • (1 : Matrix ι ι ℂ)) := s1
  have t2 : injectiveSum (fun g : Fin 3 → V => ∏ i, c (g i))
        (fun g => c (g 2) • (1 : Matrix ι ι ℂ)) =
      -injectiveSum (fun h : Fin 2 → V => ∏ i, c (h i))
        (fun h => (∑ i, c (h i)) • c (h 1) • (1 : Matrix ι ι ℂ)) := s3
  have t3 : injectiveSum (fun h : Fin 2 → V => ∏ i, c (h i))
        (fun h => (c (h 1) ^ 2) • (1 : Matrix ι ι ℂ)) =
      -injectiveSum (fun g : Fin 1 → V => ∏ i, c (g i))
        (fun g => (∑ i, c (g i)) • (c (g 0) ^ 2) • (1 : Matrix ι ι ℂ)) := s5
  rw [t1, s2, t2, s4, t3, s6, s7]
  module

theorem octopus_identity (hc : ∑ t, c t = 0) :
    ((∑ t, c t ^ 2) ^ 2) • (1 : Matrix ι ι ℂ) -
        (∑ i, ∑ j, if i = j then 0 else (c i * c j) • ρ (swap i j)) *
          (∑ i, ∑ j, if i = j then 0 else (c i * c j) • ρ (swap i j)) =
      (-(1 / 6) : ℂ) • injectiveSum (fun f : Fin 4 → V => ∏ i, c (f i))
        (fun f => representationSum ρ (fourSetList (f 0) (f 1) (f 2) (f 3))) := by
  set q : ℂ := ∑ i, ∑ j, if i = j then 0 else c i ^ 2 * c j ^ 2 with hq
  have p1 : (∑ i, ∑ j, if i = j then 0 else (2 * c i ^ 2 * c j ^ 2) • (1 : Matrix ι ι ℂ)) =
      (2 * q) • (1 : Matrix ι ι ℂ) := by
    rw [hq, mul_sum, sum_smul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, sum_smul]
    refine sum_congr rfl fun j _ => ?_
    split_ifs
    · simp
    · module
  have p2 : (∑ i, ∑ j, ∑ l, if i = j ∨ l = i ∨ l = j then 0 else
          (c i * c j * c l) • ((2 * c i) • (ρ (swap i j) * ρ (swap i l)) +
            (2 * c j) • (ρ (swap i j) * ρ (swap j l)))) =
      injectiveSum (fun f : Fin 3 → V => ∏ i, c (f i))
        (fun f => (2 * c (f 0)) • (ρ (swap (f 0) (f 1)) * ρ (swap (f 0) (f 2))) +
          (2 * c (f 1)) • (ρ (swap (f 0) (f 1)) * ρ (swap (f 1) (f 2)))) := by
    rw [injectiveSum_three]
    simp [Fin.prod_univ_three]
  have p3 : (∑ i, ∑ j, ∑ k, ∑ l, if i = j ∨ k = i ∨ k = j ∨ l = i ∨ l = j ∨ k = l then 0 else
          (c i * c j * c k * c l) • (ρ (swap i j) * ρ (swap k l))) =
      injectiveSum (fun f : Fin 4 → V => ∏ i, c (f i))
        (fun f => ρ (swap (f 0) (f 1)) * ρ (swap (f 2) (f 3))) := by
    rw [injectiveSum_four]
    simp [Fin.prod_univ_four]
  have hP : (∑ t, c t ^ 2) ^ 2 = ∑ t, c t ^ 4 + q := by
    rw [sq, sum_mul_sum, hq, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have e : ∀ j, c i ^ 2 * c j ^ 2 =
        (if i = j then c i ^ 4 else 0) + (if i = j then 0 else c i ^ 2 * c j ^ 2) := by
      intro j
      split_ifs with h
      · subst h
        ring
      · ring
    rw [sum_congr rfl fun j _ => e j, sum_add_distrib, sum_ite_eq]
    simp only [mem_univ, ↓reduceIte]
  rw [pairSum_mul_self, p1, p2, p3, injectiveSum_overlap ρ c hc, injectiveSum_fourSetList,
    injectiveSum_four_one c hc, hP]
  module

end Identity

end B0156
