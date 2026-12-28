module

public import B0173.Comparison.BiasedEnergy
public import B0167.Reduction.EliminationExpectation

@[expose] public section

namespace B0173

open B0167

open Finset B0118

noncomputable section

variable {n : ℕ}

def configSupport (c : Fin n → Fin 2) : Finset (Fin n) :=
  univ.filter fun x => c x = 1

def exteriorSupport (i j : Fin n) (c : Fin n → Fin 2) : Finset (Fin n) :=
  univ.filter fun x => x ≠ i ∧ x ≠ j ∧ c x = 1

def fieldRestriction (t : Fin n → ℝ) (ψ : (Fin n → Fin 2) → ℂ) (B : Finset (Fin n))
    (c : Fin n → Fin 2) : ℂ :=
  if configSupport c ⊆ B then ((∏ x ∈ configSupport c, t x : ℝ) : ℂ) * ψ c else 0

def kronReduction (w : Matrix (Fin n) (Fin n) ℝ) (B : Finset (Fin n)) :
    Fin n → Fin n → ℝ :=
  eliminateList w ((List.finRange n).filter (· ∉ B))

theorem mem_filter_finRange_iff (B : Finset (Fin n)) (x : Fin n) :
    x ∈ (List.finRange n).filter (· ∉ B) ↔ x ∉ B := by
  simp [List.mem_filter]

theorem subset_toFinset_finRange (V : Finset (Fin n)) : V ⊆ (List.finRange n).toFinset := by
  rw [List.toFinset_finRange]
  exact subset_univ V

theorem configSupport_eq_insert {c : Fin n → Fin 2} {i j : Fin n} (hci : c i = 1)
    (hcj : c j = 0) : configSupport c = insert i (exteriorSupport i j c) := by
  ext x
  simp only [configSupport, exteriorSupport, mem_filter, mem_univ, true_and, mem_insert]
  by_cases hxi : x = i
  · subst hxi
    simp [hci]
  · by_cases hxj : x = j
    · subst hxj
      simp [hxi, hcj]
    · simp [hxi, hxj]

theorem configSupport_comp_swap {c : Fin n → Fin 2} {i j : Fin n} (hij : i ≠ j)
    (hci : c i = 1) (hcj : c j = 0) :
    configSupport (c ∘ Equiv.swap i j) = insert j (exteriorSupport i j c) := by
  ext x
  simp only [configSupport, exteriorSupport, mem_filter, mem_univ, true_and, mem_insert,
    Function.comp_apply]
  by_cases hxi : x = i
  · subst hxi
    simp [hcj, hij]
  · by_cases hxj : x = j
    · subst hxj
      simp [hci]
    · simp [Equiv.swap_apply_of_ne_of_ne hxi hxj, hxi, hxj]

theorem ne_of_biasedTerm_valid {c : Fin n → Fin 2} {i j : Fin n} (hci : c i = 1)
    (hcj : c j = 0) : i ≠ j := by
  intro h
  rw [h, hcj] at hci
  exact absurd hci (by decide)

theorem ite_mem_biasedTerm_fieldRestriction (s t : Fin n → ℝ) (ψ : (Fin n → Fin 2) → ℂ)
    (B : Finset (Fin n)) (i j : Fin n) (c : Fin n → Fin 2) :
    (if i ∈ B ∧ j ∈ B then biasedTerm s (fieldRestriction t ψ B) i j c else 0) =
      if insert i (insert j (exteriorSupport i j c)) ⊆ B then
        (∏ x ∈ exteriorSupport i j c, t x ^ 2) * biasedTerm (s * t) ψ i j c else 0 := by
  by_cases hc : c i = 1 ∧ c j = 0
  swap
  · simp only [biasedTerm, ite_eq_right hc, mul_zero, ite_self]
  obtain ⟨hci, hcj⟩ := hc
  have hij := ne_of_biasedTerm_valid hci hcj
  have h1 := configSupport_eq_insert hci hcj
  have h2 := configSupport_comp_swap hij hci hcj
  set U := exteriorSupport i j c with hU
  have hiU : i ∉ U := by simp [hU, exteriorSupport]
  have hjU : j ∉ U := by simp [hU, exteriorSupport]
  by_cases hB : insert i (insert j U) ⊆ B
  · have hiB : i ∈ B := hB (mem_insert_self _ _)
    have hjB : j ∈ B := hB (mem_insert_of_mem (mem_insert_self _ _))
    have hUB : U ⊆ B := fun x hx => hB (mem_insert_of_mem (mem_insert_of_mem hx))
    have hs1 : configSupport c ⊆ B := by
      rw [h1]
      exact insert_subset hiB hUB
    have hs2 : configSupport (c ∘ Equiv.swap i j) ⊆ B := by
      rw [h2]
      exact insert_subset hjB hUB
    rw [ite_eq_left ⟨hiB, hjB⟩, ite_eq_left hB]
    unfold biasedTerm fieldRestriction
    rw [ite_eq_left (show c i = 1 ∧ c j = 0 from ⟨hci, hcj⟩),
      ite_eq_left (show c i = 1 ∧ c j = 0 from ⟨hci, hcj⟩), ite_eq_left hs1, ite_eq_left hs2,
          h1, h2,
      prod_insert hiU,
      prod_insert hjU]
    have e : ∀ a b : ℂ, (s i : ℂ) * (((t i * ∏ x ∈ U, t x : ℝ) : ℂ) * a) -
        (s j : ℂ) * (((t j * ∏ x ∈ U, t x : ℝ) : ℂ) * b) =
          ((∏ x ∈ U, t x : ℝ) : ℂ) * ((((s * t) i : ℝ) : ℂ) * a - (((s * t) j : ℝ) : ℂ) * b) := by
      intro a b
      simp only [Pi.mul_apply]
      push_cast
      ring
    rw [e, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, prod_pow]
  · rw [ite_eq_right hB]
    by_cases hij' : i ∈ B ∧ j ∈ B
    · rw [ite_eq_left hij']
      have hUB : ¬ U ⊆ B := fun h => hB (insert_subset hij'.1 (insert_subset hij'.2 h))
      have hs1 : ¬ configSupport c ⊆ B := by
        rw [h1]
        exact fun h => hUB ((subset_insert _ _).trans h)
      have hs2 : ¬ configSupport (c ∘ Equiv.swap i j) ⊆ B := by
        rw [h2]
        exact fun h => hUB ((subset_insert _ _).trans h)
      unfold biasedTerm fieldRestriction
      rw [ite_eq_left (show c i = 1 ∧ c j = 0 from ⟨hci, hcj⟩), ite_eq_right hs1, ite_eq_right hs2]
      simp
    · rw [ite_eq_right hij']

theorem prod_sq_mul_prod_eq {t p : Fin n → ℝ} (hpt : ∀ x, p x * t x ^ 2 = 1)
    {c : Fin n → Fin 2} {i j : Fin n} (hci : c i = 1) (hcj : c j = 0) :
    (∏ x ∈ exteriorSupport i j c, t x ^ 2) *
        ∏ x ∈ insert i (insert j (exteriorSupport i j c)), p x = p i * p j := by
  have hij := ne_of_biasedTerm_valid hci hcj
  have hiU : i ∉ exteriorSupport i j c := by simp [exteriorSupport]
  have hjU : j ∉ exteriorSupport i j c := by simp [exteriorSupport]
  have hi : i ∉ insert j (exteriorSupport i j c) := by
    rw [mem_insert, not_or]
    exact ⟨hij, hiU⟩
  rw [prod_insert hi, prod_insert hjU]
  have h1 : (∏ x ∈ exteriorSupport i j c, t x ^ 2) * ∏ x ∈ exteriorSupport i j c, p x = 1 := by
    rw [← prod_mul_distrib]
    exact prod_eq_one fun x _ => by rw [mul_comm]; exact hpt x
  calc (∏ x ∈ exteriorSupport i j c, t x ^ 2) *
        (p i * (p j * ∏ x ∈ exteriorSupport i j c, p x))
      = p i * p j * ((∏ x ∈ exteriorSupport i j c, t x ^ 2) *
          ∏ x ∈ exteriorSupport i j c, p x) := by ring
    _ = p i * p j := by rw [h1, mul_one]

theorem prod_mul_biasedTerm_eq {s t p : Fin n → ℝ} (hpt : ∀ x, p x * t x ^ 2 = 1)
    (ψ : (Fin n → Fin 2) → ℂ) (i j : Fin n) (c : Fin n → Fin 2) :
    (∏ x ∈ insert i (insert j (exteriorSupport i j c)), p x) *
        ((∏ x ∈ exteriorSupport i j c, t x ^ 2) * biasedTerm s ψ i j c) =
      p i * p j * biasedTerm s ψ i j c := by
  by_cases hc : c i = 1 ∧ c j = 0
  · rw [← prod_sq_mul_prod_eq hpt hc.1 hc.2]
    ring
  · simp only [biasedTerm, ite_eq_right hc, mul_zero]

theorem bernoulliExpectation_ite_biasedEnergy {s t p : Fin n → ℝ}
    (hpt : ∀ x, p x * t x ^ 2 = 1) (ψ : (Fin n → Fin 2) → ℂ) (i j : Fin n) :
    bernoulliExpectation p (List.finRange n) (fun B =>
        if i ∈ B ∧ j ∈ B then biasedEnergy s (fieldRestriction t ψ B) i j else 0) =
      p i * p j * biasedEnergy (s * t) ψ i j := by
  have h1 : ∀ B : Finset (Fin n), (if i ∈ B ∧ j ∈ B then
      biasedEnergy s (fieldRestriction t ψ B) i j else 0) =
        ∑ c, if insert i (insert j (exteriorSupport i j c)) ⊆ B then
          (∏ x ∈ exteriorSupport i j c, t x ^ 2) * biasedTerm (s * t) ψ i j c else 0 := by
    intro B
    rw [← Finset.sum_congr rfl fun c _ => ite_mem_biasedTerm_fieldRestriction s t ψ B i j c]
    by_cases h : i ∈ B ∧ j ∈ B
    · rw [ite_eq_left h, biasedEnergy_eq_sum]
      exact Finset.sum_congr rfl fun c _ => (ite_eq_left h).symm
    · rw [ite_eq_right h]
      exact (Finset.sum_eq_zero fun c _ => ite_eq_right h).symm
  rw [bernoulliExpectation_congr p _ fun B _ => h1 B, bernoulliExpectation_sum,
    biasedEnergy_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← prod_mul_biasedTerm_eq hpt ψ i j c]
  calc bernoulliExpectation p (List.finRange n) (fun B =>
        if insert i (insert j (exteriorSupport i j c)) ⊆ B then
          (∏ x ∈ exteriorSupport i j c, t x ^ 2) * biasedTerm (s * t) ψ i j c else 0)
      = (∏ x ∈ insert i (insert j (exteriorSupport i j c)), p x) *
          bernoulliExpectation p (List.finRange n) (fun _ =>
            (∏ x ∈ exteriorSupport i j c, t x ^ 2) * biasedTerm (s * t) ψ i j c) :=
        bernoulliExpectation_ite_subset p (List.nodup_finRange n)
          (subset_toFinset_finRange _) _
    _ = _ := by rw [bernoulliExpectation_const]

theorem kronReduction_eq_zero {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w)
    {B : Finset (Fin n)} {i j : Fin n} (h : ¬ (i ∈ B ∧ j ∈ B)) : kronReduction w B i j = 0 := by
  apply eliminateList_eq_zero_of_mem hw
  rw [mem_filter_finRange_iff, mem_filter_finRange_iff]
  by_contra hc
  exact h ⟨not_not.1 fun hi => hc (Or.inl hi), not_not.1 fun hj => hc (Or.inr hj)⟩

theorem kronReduction_le_of_subset {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w)
    {B B' : Finset (Fin n)} (h : B ⊆ B') {i j : Fin n} (hi : i ∈ B) (hj : j ∈ B) :
    kronReduction w B' i j ≤ kronReduction w B i j := by
  apply eliminateList_le_of_subset hw
  · intro x hx
    rw [mem_filter_finRange_iff] at hx ⊢
    exact fun h' => hx (h h')
  · rw [mem_filter_finRange_iff]
    exact not_not.2 hi
  · rw [mem_filter_finRange_iff]
    exact not_not.2 hj

theorem kronReduction_nonneg {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w)
    (B : Finset (Fin n)) (i j : Fin n) : 0 ≤ kronReduction w B i j :=
  (isWeight_eliminateList hw _).2.2 i j

theorem bernoulliExpectation_nonneg {p : Fin n → ℝ} (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1)
    (l : List (Fin n)) {F : Finset (Fin n) → ℝ} (h : ∀ B, 0 ≤ F B) :
    0 ≤ bernoulliExpectation p l F := by
  have := bernoulliExpectation_mono hp l (F := fun _ => 0) h
  rwa [bernoulliExpectation_const] at this

theorem bernoulliExpectation_mul_right (p : Fin n → ℝ) (l : List (Fin n)) (c : ℝ)
    (F : Finset (Fin n) → ℝ) :
    bernoulliExpectation p l (fun B => F B * c) = bernoulliExpectation p l F * c := by
  rw [mul_comm, ← bernoulliExpectation_mul_left]
  exact bernoulliExpectation_congr p l fun B _ => mul_comm _ _

theorem bernoulliExpectation_kronReduction_eq {p : Fin n → ℝ} {w : Matrix (Fin n) (Fin n) ℝ}
    (hw : IsWeight w) {i j : Fin n} (hij : i ≠ j) :
    bernoulliExpectation p (List.finRange n) (fun B => kronReduction w B i j) =
      p i * p j * bernoulliExpectation p (List.finRange n)
        (fun B => kronReduction w (B ∪ insert i {j}) i j) := by
  have h1 : ∀ B, B ⊆ (List.finRange n).toFinset → kronReduction w B i j =
      if insert i {j} ⊆ B then kronReduction w B i j else 0 := by
    intro B _
    split_ifs with h
    · rfl
    · apply kronReduction_eq_zero hw
      intro h'
      exact h (insert_subset h'.1 (singleton_subset_iff.2 h'.2))
  rw [bernoulliExpectation_congr p _ h1]
  rw [bernoulliExpectation_ite_subset p (List.nodup_finRange n) (subset_toFinset_finRange _),
    prod_insert (by simpa using hij), prod_singleton]

theorem term_le {s t p : Fin n → ℝ} (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1)
    (hpt : ∀ x, p x * t x ^ 2 = 1) {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w)
    (ψ : (Fin n → Fin 2) → ℂ) (i j : Fin n) (c : Fin n → Fin 2) :
    (∏ x ∈ insert i (insert j (exteriorSupport i j c)), p x) *
        (bernoulliExpectation p (List.finRange n) (fun B =>
          kronReduction w (B ∪ insert i (insert j (exteriorSupport i j c))) i j) *
        ((∏ x ∈ exteriorSupport i j c, t x ^ 2) * biasedTerm (s * t) ψ i j c)) ≤
      bernoulliExpectation p (List.finRange n) (fun B => kronReduction w B i j) *
        biasedTerm (s * t) ψ i j c := by
  by_cases hc : c i = 1 ∧ c j = 0
  swap
  · simp only [biasedTerm, ite_eq_right hc, mul_zero, le_refl]
  have hij := ne_of_biasedTerm_valid hc.1 hc.2
  rw [← mul_assoc, mul_comm (∏ x ∈ insert i (insert j (exteriorSupport i j c)), p x),
    mul_assoc, prod_mul_biasedTerm_eq hpt ψ i j c, bernoulliExpectation_kronReduction_eq hw hij]
  have hmono : bernoulliExpectation p (List.finRange n) (fun B =>
        kronReduction w (B ∪ insert i (insert j (exteriorSupport i j c))) i j) ≤
      bernoulliExpectation p (List.finRange n)
        (fun B => kronReduction w (B ∪ insert i {j}) i j) := by
    refine bernoulliExpectation_mono hp _ fun B => kronReduction_le_of_subset hw ?_ ?_ ?_
    · refine union_subset_union Subset.rfl (insert_subset (mem_insert_self _ _) ?_)
      exact singleton_subset_iff.2 (mem_insert_of_mem (mem_insert_self _ _))
    · exact mem_union_right _ (mem_insert_self _ _)
    · exact mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))
  have hb := biasedTerm_nonneg (s * t) ψ i j c
  have hpp : 0 ≤ p i * p j := mul_nonneg (hp i).1 (hp j).1
  have := mul_le_mul_of_nonneg_right hmono (mul_nonneg hpp hb)
  nlinarith

theorem bernoulliExpectation_weightedPairSum_fieldRestriction_le {s t p : Fin n → ℝ}
    (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (hpt : ∀ x, p x * t x ^ 2 = 1)
    {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w) (ψ : (Fin n → Fin 2) → ℂ) :
    bernoulliExpectation p (List.finRange n) (fun B =>
        weightedPairSum (kronReduction w B) (biasedEnergy s (fieldRestriction t ψ B))) ≤
      bernoulliExpectation p (List.finRange n) (fun B =>
        weightedPairSum (kronReduction w B) (biasedEnergy (s * t) ψ)) := by
  have h1 : ∀ B : Finset (Fin n), weightedPairSum (kronReduction w B)
      (biasedEnergy s (fieldRestriction t ψ B)) =
        ∑ i, ∑ j, ∑ c, if insert i (insert j (exteriorSupport i j c)) ⊆ B then
          kronReduction w B i j * ((∏ x ∈ exteriorSupport i j c, t x ^ 2) *
            biasedTerm (s * t) ψ i j c) else 0 := by
    intro B
    unfold weightedPairSum
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have h2 : kronReduction w B i j * biasedEnergy s (fieldRestriction t ψ B) i j =
        kronReduction w B i j * (if i ∈ B ∧ j ∈ B then
          biasedEnergy s (fieldRestriction t ψ B) i j else 0) := by
      split_ifs with h
      · rfl
      · rw [kronReduction_eq_zero hw h, zero_mul, zero_mul]
    rw [h2]
    have h3 : (if i ∈ B ∧ j ∈ B then biasedEnergy s (fieldRestriction t ψ B) i j else 0) =
        ∑ c, if insert i (insert j (exteriorSupport i j c)) ⊆ B then
          (∏ x ∈ exteriorSupport i j c, t x ^ 2) * biasedTerm (s * t) ψ i j c else 0 := by
      rw [← Finset.sum_congr rfl fun c _ => ite_mem_biasedTerm_fieldRestriction s t ψ B i j c]
      by_cases h : i ∈ B ∧ j ∈ B
      · rw [ite_eq_left h, biasedEnergy_eq_sum]
        exact Finset.sum_congr rfl fun c _ => (ite_eq_left h).symm
      · rw [ite_eq_right h]
        exact (Finset.sum_eq_zero fun c _ => ite_eq_right h).symm
    rw [h3, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_ite, mul_zero]
  rw [bernoulliExpectation_congr p _ fun B _ => h1 B]
  simp only [weightedPairSum, bernoulliExpectation_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have h4 : bernoulliExpectation p (List.finRange n) (fun B => kronReduction w B i j *
      biasedEnergy (s * t) ψ i j) =
        ∑ c, bernoulliExpectation p (List.finRange n) (fun B => kronReduction w B i j) *
          biasedTerm (s * t) ψ i j c := by
    rw [← Finset.mul_sum]
    simp only [mul_comm _ (biasedEnergy (s * t) ψ i j), bernoulliExpectation_mul_left]
    rw [biasedEnergy_eq_sum, mul_comm]
  rw [h4]
  refine Finset.sum_le_sum fun c _ => ?_
  refine le_trans (le_of_eq ?_) (term_le hp hpt hw ψ i j c)
  rw [bernoulliExpectation_ite_subset p (List.nodup_finRange n) (subset_toFinset_finRange _)]
  congr 1
  exact bernoulliExpectation_mul_right _ _ _ _

theorem isWeight_restrictWeight {u : Matrix (Fin n) (Fin n) ℝ} (hu : IsWeight u)
    (l : List (Fin n)) : IsWeight (restrictWeight u l) := by
  refine ⟨?_, fun i => ?_, fun i j => ?_⟩
  · ext i j
    simp only [Matrix.transpose_apply, restrictWeight]
    by_cases hi : i ∈ l <;> by_cases hj : j ∈ l <;> simp [hi, hj, hu.1.apply i j]
  · simp [restrictWeight, hu.2.1 i]
  · unfold restrictWeight
    split_ifs
    · exact hu.2.2 i j
    · exact le_rfl

theorem restrictWeight_filter_apply (u : Matrix (Fin n) (Fin n) ℝ) (B : Finset (Fin n))
    (i j : Fin n) :
    restrictWeight u ((List.finRange n).filter (· ∉ B)) i j =
      if i ∈ B ∧ j ∈ B then u i j else 0 := by
  unfold restrictWeight
  by_cases hi : i ∈ B <;> by_cases hj : j ∈ B <;> simp [hi, hj]

def FieldComparison (s : Fin n → ℝ) (C : ℝ) : Prop :=
  ∀ u w : Matrix (Fin n) (Fin n) ℝ, IsWeight u → IsWeight w →
    (∀ g, dirichletEnergy u g ≤ dirichletEnergy w g) → ∀ ψ : (Fin n → Fin 2) → ℂ,
      weightedPairSum u (biasedEnergy s ψ) ≤ C * weightedPairSum w (biasedEnergy s ψ)

theorem fieldComparison_mul {s t p : Fin n → ℝ} {C K r : ℝ} (hC : FieldComparison s C)
    (hC0 : 0 ≤ C) (hK : 1 ≤ K) (hs : ∀ x, 1 ≤ (s * t) x ∧ (s * t) x ≤ K)
    (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (hpt : ∀ x, p x * t x ^ 2 = 1) (hr : 0 < r)
    (hpr : ∀ x, r ≤ p x) (hq : ∀ x, 1 - p x ≤ 1 / (4 * (2 * K ^ 2))) :
    FieldComparison (s * t) (2 * C / r ^ 2) := by
  intro u w hu hw huw ψ
  have hΓ : 1 ≤ 2 * K ^ 2 := by nlinarith
  have hdn : ∀ i j, 0 ≤ biasedEnergy (s * t) ψ i j := biasedEnergy_nonneg _ ψ
  have step1 : ∀ i j, u i j * biasedEnergy (s * t) ψ i j ≤ (1 / r ^ 2) *
      bernoulliExpectation p (List.finRange n) (fun B =>
        restrictWeight u ((List.finRange n).filter (· ∉ B)) i j *
          biasedEnergy s (fieldRestriction t ψ B) i j) := by
    intro i j
    have e : bernoulliExpectation p (List.finRange n) (fun B =>
        restrictWeight u ((List.finRange n).filter (· ∉ B)) i j *
          biasedEnergy s (fieldRestriction t ψ B) i j) =
          u i j * (p i * p j * biasedEnergy (s * t) ψ i j) := by
      rw [← bernoulliExpectation_ite_biasedEnergy hpt ψ i j, ← bernoulliExpectation_mul_left]
      refine bernoulliExpectation_congr p _ fun B _ => ?_
      rw [restrictWeight_filter_apply]
      split_ifs <;> ring
    rw [e]
    have hpp : r ^ 2 ≤ p i * p j := by
      rw [sq]
      exact mul_le_mul (hpr i) (hpr j) hr.le (hp i).1
    have hud := mul_nonneg (hu.2.2 i j) (hdn i j)
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (pow_pos hr 2)]
    nlinarith [mul_le_mul_of_nonneg_left hpp hud]
  have step2 : weightedPairSum u (biasedEnergy (s * t) ψ) ≤ (1 / r ^ 2) *
      bernoulliExpectation p (List.finRange n) (fun B =>
        weightedPairSum (restrictWeight u ((List.finRange n).filter (· ∉ B)))
          (biasedEnergy s (fieldRestriction t ψ B))) := by
    unfold weightedPairSum
    simp only [bernoulliExpectation_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => step1 i j
  have step3 : bernoulliExpectation p (List.finRange n) (fun B =>
        weightedPairSum (restrictWeight u ((List.finRange n).filter (· ∉ B)))
          (biasedEnergy s (fieldRestriction t ψ B))) ≤
      C * bernoulliExpectation p (List.finRange n) (fun B =>
        weightedPairSum (kronReduction w B) (biasedEnergy s (fieldRestriction t ψ B))) := by
    rw [← bernoulliExpectation_mul_left]
    exact bernoulliExpectation_mono hp _ fun B => hC _ _ (isWeight_restrictWeight hu _)
      (isWeight_eliminateList hw _)
      (fun g => dirichletEnergy_restrictWeight_le_eliminateList hu hw huw _ g) _
  have step4 := bernoulliExpectation_weightedPairSum_fieldRestriction_le (s := s) hp hpt hw ψ
  have step5 : bernoulliExpectation p (List.finRange n) (fun B =>
        weightedPairSum (kronReduction w B) (biasedEnergy (s * t) ψ)) ≤
      2 * weightedPairSum w (biasedEnergy (s * t) ψ) :=
    bernoulliExpectation_weightedPairSum_le_two_mul hp
      (fun i j => (biasedEnergy_comm _ ψ i j).symm) hdn
      (fun i j k hij hik hjk => biasedEnergy_le_three_point hs ψ hij hik hjk) hΓ hq w hw
  have h1 := mul_le_mul_of_nonneg_left step4 hC0
  have h2 := mul_le_mul_of_nonneg_left step5 hC0
  have h3 := mul_le_mul_of_nonneg_left (step3.trans (h1.trans h2))
    (show 0 ≤ 1 / r ^ 2 by positivity)
  have e : 1 / r ^ 2 * (C * (2 * weightedPairSum w (biasedEnergy (s * t) ψ))) =
      2 * C / r ^ 2 * weightedPairSum w (biasedEnergy (s * t) ψ) := by ring
  linarith

end

end B0173
