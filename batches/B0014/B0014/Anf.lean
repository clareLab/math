module

public import B0014.Defs

@[expose] public section

namespace B0014

open Finset Module Statements

variable {n : ℕ}

def flipAt (i : Fin n) (t : Finset (Fin n)) : Finset (Fin n) :=
  if i ∈ t then t.erase i else insert i t

theorem mem_flipAt {i j : Fin n} {t : Finset (Fin n)} :
    j ∈ flipAt i t ↔ (j = i ∧ i ∉ t) ∨ (j ≠ i ∧ j ∈ t) := by
  unfold flipAt
  by_cases hi : i ∈ t <;> by_cases hj : j = i <;> simp [hi, hj]

theorem flipAt_flipAt (i : Fin n) (t : Finset (Fin n)) : flipAt i (flipAt i t) = t := by
  unfold flipAt
  by_cases hi : i ∈ t
  · rw [ite_eq_left hi, ite_eq_right (notMem_erase i t), insert_erase hi]
  · rw [ite_eq_right hi, ite_eq_left (mem_insert_self i t), erase_insert hi]

theorem flipAt_ne (i : Fin n) (t : Finset (Fin n)) : flipAt i t ≠ t := by
  intro h
  have h' : i ∈ flipAt i t ↔ i ∈ t := by rw [h]
  rw [mem_flipAt] at h'
  by_cases hi : i ∈ t
  · exact (h'.2 hi).elim (fun h => h.2 hi) (fun h => h.1 rfl)
  · exact hi (h'.1 (Or.inl ⟨rfl, hi⟩))

theorem zmod_two_add_self (x : ZMod 2) : x + x = 0 := by
  revert x
  decide

theorem zmod_two_eq_one_of_ne_zero : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide

theorem zmod_two_eq_zero_of_ne_one : ∀ a : ZMod 2, a ≠ 1 → a = 0 := by decide

theorem zmod_two_eq_one_of_one_add : ∀ a : ZMod 2, 1 + a = 0 → a = 1 := by decide

theorem zmod_two_one_add_mul_self : ∀ a b : ZMod 2, (1 + a) * (a * b) = 0 := by decide

theorem zmod_two_eq_one_of_mul_eq_one : ∀ a b : ZMod 2, a * b = 1 → a = 1 := by decide

theorem zmod_two_eq_zero_of_add_one_eq_one : ∀ a : ZMod 2, a + 1 = 1 → a = 0 := by decide

theorem zmod_two_split : ∀ p q : ZMod 2, p = p * q + (1 + q) * p := by decide

theorem zmod_two_eq_zero_of_one_add_ne_zero : ∀ q : ZMod 2, 1 + q ≠ 0 → q = 0 := by decide

theorem zmod_two_mul_eq_of_add_mul_eq_zero :
    ∀ p q y : ZMod 2, (p + q) * y = 0 → y * p = y * q := by decide

theorem sum_eq_zero_of_flipAt (s : Finset (Finset (Fin n))) (i : Fin n)
    (F : Finset (Fin n) → ZMod 2) (hs : ∀ t ∈ s, flipAt i t ∈ s)
    (hF : ∀ t ∈ s, F (flipAt i t) = F t) : ∑ t ∈ s, F t = 0 := by
  refine sum_involution (fun t _ => flipAt i t) ?_ ?_ hs (fun t _ => flipAt_flipAt i t)
  · intro t ht
    rw [hF t ht]
    exact zmod_two_add_self _
  · intro t _ _
    exact flipAt_ne i t

theorem sum_between (t u : Finset (Fin n)) :
    (∑ A, if t ⊆ A ∧ A ⊆ u then (1 : ZMod 2) else 0) = if t = u then 1 else 0 := by
  by_cases htu : t = u
  · subst htu
    rw [ite_eq_left rfl, Finset.sum_eq_single t]
    · simp
    · intro A _ hA
      rw [ite_eq_right]
      exact fun h => hA (subset_antisymm h.2 h.1)
    · intro h
      exact absurd (mem_univ t) h
  rw [ite_eq_right htu]
  by_cases hsub : t ⊆ u
  · obtain ⟨i, hiu, hit⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hsub, htu⟩)
    refine sum_eq_zero_of_flipAt univ i _ (fun _ _ => mem_univ _) ?_
    intro A _
    have h1 : t ⊆ flipAt i A ↔ t ⊆ A := by
      simp only [subset_iff, mem_flipAt]
      constructor
      · intro h j hj
        rcases h hj with ⟨rfl, _⟩ | ⟨_, h'⟩
        · exact absurd hj hit
        · exact h'
      · intro h j hj
        exact Or.inr ⟨fun e => hit (e ▸ hj), h hj⟩
    have h2 : flipAt i A ⊆ u ↔ A ⊆ u := by
      simp only [subset_iff, mem_flipAt]
      constructor
      · intro h j hj
        by_cases hji : j = i
        · rw [hji]
          exact hiu
        · exact h (Or.inr ⟨hji, hj⟩)
      · intro h j hj
        rcases hj with ⟨rfl, _⟩ | ⟨_, h'⟩
        · exact hiu
        · exact h h'
    simp only [h1, h2]
  · refine sum_eq_zero fun A _ => ?_
    rw [ite_eq_right]
    exact fun h => hsub (h.1.trans h.2)

theorem sum_powerset_eq (s : Finset (Fin n)) (g : Finset (Fin n) → ZMod 2) :
    ∑ t ∈ s.powerset, g t = ∑ t, if t ⊆ s then g t else 0 := by
  rw [← sum_filter]
  congr 1
  ext t
  simp

theorem mono_pointOf (A t : Finset (Fin n)) :
    mono A (pointOf t) = if A ⊆ t then 1 else 0 := by
  simp only [mono]
  by_cases h : A ⊆ t
  · rw [ite_eq_left h]
    exact ite_eq_left fun i hi => by simpa [pointOf] using h hi
  · rw [ite_eq_right h]
    exact ite_eq_right fun h' => h fun i hi => by simpa [pointOf] using h' i hi

theorem pointOf_filter (x : Point n) : pointOf (univ.filter fun i => x i = true) = x := by
  funext i
  simp [pointOf]

theorem anfCoeff_add (f g : BoolFun n) (A : Finset (Fin n)) :
    anfCoeff (f + g) A = anfCoeff f A + anfCoeff g A := by
  simp only [anfCoeff, Pi.add_apply, sum_add_distrib]

theorem anfCoeff_smul (c : ZMod 2) (f : BoolFun n) (A : Finset (Fin n)) :
    anfCoeff (c • f) A = c * anfCoeff f A := by
  simp only [anfCoeff, Pi.smul_apply, smul_eq_mul, mul_sum]

theorem anfCoeff_zero (A : Finset (Fin n)) : anfCoeff (0 : BoolFun n) A = 0 := by
  simp [anfCoeff]

theorem anfCoeff_sum {ι : Type} (s : Finset ι) (F : ι → BoolFun n) (A : Finset (Fin n)) :
    anfCoeff (∑ i ∈ s, F i) A = ∑ i ∈ s, anfCoeff (F i) A := by
  simp only [anfCoeff, Finset.sum_apply]
  exact sum_comm

theorem anfCoeff_mono (A B : Finset (Fin n)) :
    anfCoeff (mono A) B = if A = B then 1 else 0 := by
  unfold anfCoeff
  rw [sum_powerset_eq, ← sum_between A B]
  refine sum_congr rfl fun t _ => ?_
  rw [mono_pointOf]
  by_cases h1 : t ⊆ B <;> by_cases h2 : A ⊆ t <;> simp [h1, h2]

theorem anfCoeff_sum_smul_mono (c : Finset (Fin n) → ZMod 2) (B : Finset (Fin n)) :
    anfCoeff (∑ A, c A • mono A) B = c B := by
  simp only [anfCoeff_sum, anfCoeff_smul, anfCoeff_mono, mul_ite, mul_one, mul_zero]
  simp

theorem eq_sum_anfCoeff_pointOf (f : BoolFun n) (u : Finset (Fin n)) :
    f (pointOf u) = ∑ A, anfCoeff f A * mono A (pointOf u) := by
  have hA : ∀ A, anfCoeff f A * mono A (pointOf u) =
      ∑ t, (if t ⊆ A ∧ A ⊆ u then f (pointOf t) else 0) := by
    intro A
    rw [anfCoeff, sum_powerset_eq, mono_pointOf, sum_mul]
    refine sum_congr rfl fun t _ => ?_
    by_cases h1 : t ⊆ A <;> by_cases h2 : A ⊆ u <;> simp [h1, h2]
  have ht : ∀ t, ∑ A, (if t ⊆ A ∧ A ⊆ u then f (pointOf t) else 0) =
      if t = u then f (pointOf t) else 0 := by
    intro t
    calc ∑ A, (if t ⊆ A ∧ A ⊆ u then f (pointOf t) else 0)
        = f (pointOf t) * ∑ A, (if t ⊆ A ∧ A ⊆ u then (1 : ZMod 2) else 0) := by
          rw [mul_sum]
          refine sum_congr rfl fun A _ => ?_
          split_ifs <;> simp
      _ = _ := by
          rw [sum_between]
          split_ifs <;> simp
  simp only [hA]
  rw [sum_comm]
  simp only [ht]
  simp

theorem eq_sum_anfCoeff (f : BoolFun n) : f = ∑ A, anfCoeff f A • mono A := by
  funext x
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  have h := eq_sum_anfCoeff_pointOf f (univ.filter fun i => x i = true)
  rwa [pointOf_filter] at h

theorem ext_anfCoeff {f g : BoolFun n} (h : ∀ A, anfCoeff f A = anfCoeff g A) : f = g :=
  calc f = ∑ A, anfCoeff f A • mono A := eq_sum_anfCoeff f
    _ = ∑ A, anfCoeff g A • mono A := by simp only [h]
    _ = g := (eq_sum_anfCoeff g).symm

theorem linearIndependent_mono :
    LinearIndependent (ZMod 2) (mono : Finset (Fin n) → BoolFun n) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc B
  have h := anfCoeff_sum_smul_mono c B
  rw [hc, anfCoeff_zero] at h
  exact h.symm

theorem mono_mul (A B : Finset (Fin n)) : mono A * mono B = mono (A ∪ B) := by
  funext x
  simp only [Pi.mul_apply, mono, forall_mem_union]
  by_cases ha : ∀ i ∈ A, x i = true
  · by_cases hb : ∀ i ∈ B, x i = true
    · rw [ite_eq_left ha, ite_eq_left hb, ite_eq_left ⟨ha, hb⟩, mul_one]
    · rw [ite_eq_left ha, ite_eq_right hb, ite_eq_right fun h => hb h.2, mul_zero]
  · rw [ite_eq_right ha, zero_mul, ite_eq_right fun h : _ ∧ _ => ha h.1]

theorem le_degree {f : BoolFun n} {A : Finset (Fin n)} (h : anfCoeff f A ≠ 0) :
    A.card ≤ degree f := by
  unfold degree
  exact Finset.le_sup (mem_filter.2 ⟨mem_univ _, h⟩)

theorem degree_le_iff {f : BoolFun n} {k : ℕ} :
    degree f ≤ k ↔ ∀ A, anfCoeff f A ≠ 0 → A.card ≤ k := by
  unfold degree
  rw [Finset.sup_le_iff]
  simp

theorem degree_zero : degree (0 : BoolFun n) = 0 :=
  Nat.le_zero.1 (degree_le_iff.2 fun A h => absurd (anfCoeff_zero A) h)

theorem degree_add_le (f g : BoolFun n) : degree (f + g) ≤ max (degree f) (degree g) := by
  rw [degree_le_iff]
  intro A hA
  rw [anfCoeff_add] at hA
  by_cases hf : anfCoeff f A = 0
  · rw [hf, zero_add] at hA
    exact (le_degree hA).trans (le_max_right _ _)
  · exact (le_degree hf).trans (le_max_left _ _)

theorem degree_smul_le (c : ZMod 2) (f : BoolFun n) : degree (c • f) ≤ degree f :=
  degree_le_iff.2 fun _ hA => le_degree (right_ne_zero_of_mul (by rwa [anfCoeff_smul] at hA))

theorem mul_eq_sum (f g : BoolFun n) :
    f * g = ∑ A, ∑ B, (anfCoeff f A * anfCoeff g B) • mono (A ∪ B) := by
  calc f * g = (∑ A, anfCoeff f A • mono A) * ∑ B, anfCoeff g B • mono B := by
        rw [← eq_sum_anfCoeff f, ← eq_sum_anfCoeff g]
    _ = _ := by
        rw [Fintype.sum_mul_sum]
        refine sum_congr rfl fun A _ => sum_congr rfl fun B _ => ?_
        rw [smul_mul_smul_comm, mono_mul]

theorem degree_mul_le (f g : BoolFun n) : degree (f * g) ≤ degree f + degree g := by
  rw [degree_le_iff]
  intro C hC
  rw [mul_eq_sum, anfCoeff_sum] at hC
  obtain ⟨A, -, hA⟩ := exists_ne_zero_of_sum_ne_zero hC
  rw [anfCoeff_sum] at hA
  obtain ⟨B, -, hB⟩ := exists_ne_zero_of_sum_ne_zero hA
  rw [anfCoeff_smul, anfCoeff_mono] at hB
  by_cases hABC : A ∪ B = C
  · rw [ite_eq_left hABC, mul_one] at hB
    have ha : anfCoeff f A ≠ 0 := left_ne_zero_of_mul hB
    have hb : anfCoeff g B ≠ 0 := right_ne_zero_of_mul hB
    rw [← hABC]
    exact (card_union_le A B).trans (Nat.add_le_add (le_degree ha) (le_degree hb))
  · rw [ite_eq_right hABC, mul_zero] at hB
    exact absurd rfl hB

theorem const_eq_smul_mono (c : ZMod 2) : (fun _ : Point n => c) = c • mono ∅ := by
  funext x
  simp [mono]

theorem degree_const (c : ZMod 2) : degree (fun _ : Point n => c) = 0 := by
  refine Nat.le_zero.1 (degree_le_iff.2 fun A hA => ?_)
  rw [const_eq_smul_mono, anfCoeff_smul, anfCoeff_mono] at hA
  by_cases h : (∅ : Finset (Fin n)) = A
  · subst h
    simp
  · rw [ite_eq_right h, mul_zero] at hA
    exact absurd rfl hA

theorem degree_mono (A : Finset (Fin n)) : degree (mono A) = A.card := by
  refine le_antisymm (degree_le_iff.2 fun B hB => ?_) (le_degree ?_)
  · rw [anfCoeff_mono] at hB
    by_cases h : A = B
    · exact le_of_eq (congrArg card h.symm)
    · rw [ite_eq_right h] at hB
      exact absurd rfl hB
  · rw [anfCoeff_mono, ite_eq_left rfl]
    exact one_ne_zero

theorem anfCoeff_subset_of_depends {f : BoolFun n} (U : Finset (Fin n))
    (h : ∀ x y : Point n, (∀ i ∈ U, x i = y i) → f x = f y) {A : Finset (Fin n)}
    (hA : anfCoeff f A ≠ 0) : A ⊆ U := by
  by_contra hAU
  obtain ⟨i, hiA, hiU⟩ := Finset.not_subset.1 hAU
  apply hA
  unfold anfCoeff
  refine sum_eq_zero_of_flipAt _ i _ ?_ ?_
  · intro t ht
    rw [mem_powerset] at ht ⊢
    intro j hj
    rw [mem_flipAt] at hj
    rcases hj with ⟨rfl, _⟩ | ⟨_, hj⟩
    · exact hiA
    · exact ht hj
  · intro t _
    apply h
    intro j hj
    have hji : j ≠ i := fun e => hiU (e ▸ hj)
    have hmem : j ∈ flipAt i t ↔ j ∈ t := by
      rw [mem_flipAt]
      simp [hji]
    simp only [pointOf, hmem]

theorem degree_le_of_depends {f : BoolFun n} (U : Finset (Fin n))
    (h : ∀ x y : Point n, (∀ i ∈ U, x i = y i) → f x = f y) : degree f ≤ U.card :=
  degree_le_iff.2 fun _ hA => card_le_card (anfCoeff_subset_of_depends U h hA)

theorem degree_clauseAxiom (s : Finset (Fin n)) (w : Point n) :
    degree (clauseAxiom s w) ≤ s.card := by
  refine degree_le_of_depends s fun x y hxy => ?_
  have hiff : (∀ v ∈ s, x v = w v) ↔ ∀ v ∈ s, y v = w v :=
    ⟨fun h v hv => (hxy v hv).symm.trans (h v hv), fun h v hv => (hxy v hv).trans (h v hv)⟩
  simp only [clauseAxiom, hiff]

theorem mem_degLE {f : BoolFun n} {k : ℕ} : f ∈ degLE n k ↔ degree f ≤ k := by
  constructor
  · intro hf
    unfold degLE at hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      rw [degree_mono]
      exact hA
    | zero =>
      rw [degree_zero]
      exact Nat.zero_le k
    | add x y _ _ hx hy => exact (degree_add_le x y).trans (max_le hx hy)
    | smul c x _ hx => exact (degree_smul_le c x).trans hx
  · intro hf
    rw [eq_sum_anfCoeff f]
    refine Submodule.sum_mem _ fun A _ => ?_
    by_cases hA : anfCoeff f A = 0
    · rw [hA, zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨A, (le_degree hA).trans hf, rfl⟩)

theorem card_filter_card_le (n k : ℕ) :
    (univ.filter fun A : Finset (Fin n) => A.card ≤ k).card = binomSum n k := by
  rw [card_eq_sum_card_fiberwise (f := card) (t := range (k + 1))]
  · unfold binomSum
    refine sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hi)
    have hfib : ((univ.filter fun A : Finset (Fin n) => A.card ≤ k).filter
        fun A => A.card = i) = powersetCard i univ := by
      ext A
      simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨by omega, h⟩
    rw [hfib, card_powersetCard, card_univ, Fintype.card_fin]
  · intro A hA
    rw [mem_coe, mem_filter] at hA
    rw [mem_coe, mem_range]
    exact Nat.lt_succ_of_le hA.2

theorem finrank_degLE (n k : ℕ) : finrank (ZMod 2) (degLE n k) = binomSum n k := by
  have hrange : Set.range (fun A : {A : Finset (Fin n) // A.card ≤ k} => mono A.1) =
      mono '' {A | A.card ≤ k} := by
    ext f
    constructor
    · rintro ⟨⟨A, hA⟩, rfl⟩
      exact ⟨A, hA, rfl⟩
    · rintro ⟨A, hA, rfl⟩
      exact ⟨⟨A, hA⟩, rfl⟩
  have hli : LinearIndependent (ZMod 2)
      (fun A : {A : Finset (Fin n) // A.card ≤ k} => mono A.1) :=
    linearIndependent_mono.comp _ Subtype.val_injective
  unfold degLE
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_subtype, card_filter_card_le]

end B0014
