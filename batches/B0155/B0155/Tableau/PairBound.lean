module

public import B0155.Tableau.ContentBound

@[expose] public section

namespace B0155

open Finset

open Classical

noncomputable section

variable {k : ℕ}

def supportSet (w : Fin k → ℕ) : Finset (Fin k) := univ.filter fun m => w m ≠ 0

def reduceWord (j : ℕ) (w : Fin k → ℕ) : Fin j → ℕ := fun i =>
  if h : (supportSet w).card = j then w ((supportSet w).orderEmbOfFin h i) - 1 else 0

theorem sum_orderEmbOfFin {M : Type*} [AddCommMonoid M] (A : Finset (Fin k)) {j : ℕ}
    (h : A.card = j) (G : Fin k → M) :
    ∑ i : Fin j, G (A.orderEmbOfFin h i) = ∑ m ∈ A, G m := by
  conv_rhs => rw [← Finset.map_orderEmbOfFin_univ A h]
  rw [Finset.sum_map]
  rfl

theorem sum_supportSet {M : Type*} [AddCommMonoid M] (w : Fin k → ℕ) (G : Fin k → M)
    (hG : ∀ m, w m = 0 → G m = 0) : ∑ m ∈ supportSet w, G m = ∑ m, G m := by
  unfold supportSet
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs with h
  · rfl
  · exact (hG m (not_not.1 h)).symm

theorem prefixCount_reduceWord {j : ℕ} (w : Fin k → ℕ) (h : (supportSet w).card = j) (s : ℕ)
    (i : Fin j) :
    prefixCount (reduceWord j w) s i.val =
      prefixCount w (s + 1) ((supportSet w).orderEmbOfFin h i).val := by
  unfold prefixCount reduceWord
  simp only [dite_eq_left h]
  have h1 : ∀ i' : Fin j,
      (if i'.val < i.val ∧ w ((supportSet w).orderEmbOfFin h i') - 1 = s then 1 else 0) =
      (fun m : Fin k => if m.val < ((supportSet w).orderEmbOfFin h i).val ∧ w m = s + 1
        then 1 else 0) ((supportSet w).orderEmbOfFin h i') := by
    intro i'
    have hmem := Finset.orderEmbOfFin_mem (supportSet w) h i'
    have hne : w ((supportSet w).orderEmbOfFin h i') ≠ 0 := (Finset.mem_filter.1 hmem).2
    have hlt : i'.val < i.val ↔
        ((supportSet w).orderEmbOfFin h i').val < ((supportSet w).orderEmbOfFin h i).val := by
      rw [← Fin.lt_def, ← Fin.lt_def]
      exact ((supportSet w).orderEmbOfFin h).lt_iff_lt.symm
    have h2 : w ((supportSet w).orderEmbOfFin h i') - 1 = s ↔
        w ((supportSet w).orderEmbOfFin h i') = s + 1 := by omega
    simp only [hlt, h2]
  rw [Finset.sum_congr rfl fun i' _ => h1 i', sum_orderEmbOfFin (supportSet w) h
    (fun m : Fin k => if m.val < ((supportSet w).orderEmbOfFin h i).val ∧ w m = s + 1
      then 1 else 0), sum_supportSet]
  intro m hm
  simp [hm]

theorem shape_reduceWord {j : ℕ} (w : Fin k → ℕ) (h : (supportSet w).card = j) (s : ℕ) :
    shape (reduceWord j w) s = shape w (s + 1) := by
  unfold shape prefixCount reduceWord
  simp only [dite_eq_left h]
  have h1 : ∀ i' : Fin j,
      (if i'.val < j ∧ w ((supportSet w).orderEmbOfFin h i') - 1 = s then 1 else 0) =
      (fun m : Fin k => if m.val < k ∧ w m = s + 1 then 1 else 0)
        ((supportSet w).orderEmbOfFin h i') := by
    intro i'
    have hmem := Finset.orderEmbOfFin_mem (supportSet w) h i'
    have hne : w ((supportSet w).orderEmbOfFin h i') ≠ 0 := (Finset.mem_filter.1 hmem).2
    have h2 : w ((supportSet w).orderEmbOfFin h i') - 1 = s ↔
        w ((supportSet w).orderEmbOfFin h i') = s + 1 := by omega
    simp [h2, i'.isLt, ((supportSet w).orderEmbOfFin h i').isLt]
  rw [Finset.sum_congr rfl fun i' _ => h1 i', sum_orderEmbOfFin (supportSet w) h
    (fun m : Fin k => if m.val < k ∧ w m = s + 1 then 1 else 0), sum_supportSet]
  intro m hm
  simp [hm]

theorem isYamanouchi_reduceWord {j : ℕ} {w : Fin k → ℕ} (hw : IsYamanouchi w)
    (h : (supportSet w).card = j) : IsYamanouchi (reduceWord j w) := by
  rw [isYamanouchi_iff] at hw ⊢
  intro i t ht
  rw [prefixCount_reduceWord w h, prefixCount_reduceWord w h]
  apply hw
  have hmem := Finset.orderEmbOfFin_mem _ h i
  have hne : w ((supportSet w).orderEmbOfFin h i) ≠ 0 := (Finset.mem_filter.1 hmem).2
  unfold reduceWord at ht
  rw [dite_eq_left h] at ht
  omega

theorem orderEmbOfFin_congr {A B : Finset (Fin k)} (hAB : A = B) {j : ℕ} (hA : A.card = j)
    (hB : B.card = j) : A.orderEmbOfFin hA = B.orderEmbOfFin hB := by
  subst hAB
  rfl

theorem eq_of_reduceWord_eq {j : ℕ} {w v : Fin k → ℕ} (hA : supportSet w = supportSet v)
    (h : (supportSet w).card = j) (hr : reduceWord j w = reduceWord j v) : w = v := by
  have h' : (supportSet v).card = j := hA ▸ h
  funext m
  by_cases hm : m ∈ supportSet w
  · have hmv : m ∈ supportSet v := hA ▸ hm
    have hrange := Finset.range_orderEmbOfFin (supportSet w) h
    have : m ∈ Set.range ((supportSet w).orderEmbOfFin h) := by rw [hrange]; exact hm
    obtain ⟨i, hi⟩ := this
    have e1 := congrFun hr i
    unfold reduceWord at e1
    rw [dite_eq_left h, dite_eq_left h'] at e1
    have hv : (supportSet v).orderEmbOfFin h' i = m := by
      rw [orderEmbOfFin_congr hA.symm h' h, hi]
    rw [hi, hv] at e1
    have h1 : w m ≠ 0 := (Finset.mem_filter.1 hm).2
    have h2 : v m ≠ 0 := (Finset.mem_filter.1 hmv).2
    omega
  · have hmv : m ∉ supportSet v := hA ▸ hm
    have h1 : w m = 0 := by simpa [supportSet] using hm
    have h2 : v m = 0 := by simpa [supportSet] using hmv
    rw [h1, h2]

theorem card_supportSet (w : Fin k → ℕ) : (supportSet w).card + shape w 0 = k := by
  have h : shape w 0 = (univ.filter fun m : Fin k => w m = 0).card := by
    unfold shape prefixCount
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [m.isLt]
  rw [h]
  unfold supportSet
  have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin k)))
    (fun m => w m = 0)
  simp only [Finset.card_univ, Fintype.card_fin] at this
  simp only [ne_eq] at this ⊢
  omega

def sameShapePairs (k : ℕ) : Finset ((Fin k → ℕ) × (Fin k → ℕ)) :=
  (latticeWords k ×ˢ latticeWords k).filter fun p => shape p.1 = shape p.2

theorem card_sameShapePairs (k : ℕ) : (sameShapePairs k).card = k.factorial := by
  rw [← samePairs_eq]
  unfold sameShapePairs samePairs tableauCount
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases h : shape w = shape v
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

theorem card_sameShapePairs_filter_le (j : ℕ) :
    ((sameShapePairs k).filter fun p => k - shape p.2 0 = j).card ≤
      k.choose j * k.choose j * j.factorial := by
  have htarget : ((powersetCard j (univ : Finset (Fin k)) ×ˢ
      powersetCard j (univ : Finset (Fin k))) ×ˢ
      sameShapePairs j).card = k.choose j * k.choose j * j.factorial := by
    rw [Finset.card_product, Finset.card_product, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, card_sameShapePairs]
  rw [← htarget]
  refine Finset.card_le_card_of_injOn
    (fun p => ((supportSet p.1, supportSet p.2), (reduceWord j p.1, reduceWord j p.2)))
    ?_ ?_
  · intro p hp
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, sameShapePairs,
      Finset.mem_filter,
      Finset.mem_product] at hp
    obtain ⟨⟨⟨h1, h2⟩, hs⟩, hj⟩ := hp
    have hY1 := mem_latticeWords.1 h1
    have hY2 := mem_latticeWords.1 h2
    have c1 := card_supportSet p.1
    have c2 := card_supportSet p.2
    have hs0 : shape p.1 0 = shape p.2 0 := by rw [hs]
    have hA1 : (supportSet p.1).card = j := by omega
    have hA2 : (supportSet p.2).card = j := by omega
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, sameShapePairs, Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨hA1, hA2⟩, ⟨mem_latticeWords.2 (isYamanouchi_reduceWord hY1 hA1),
      mem_latticeWords.2 (isYamanouchi_reduceWord hY2 hA2)⟩, ?_⟩
    funext s
    rw [shape_reduceWord _ hA1, shape_reduceWord _ hA2, hs]
  · intro p hp q hq hpq
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, sameShapePairs,
      Finset.mem_filter,
      Finset.mem_product] at hp hq
    simp only [Prod.mk.injEq] at hpq
    obtain ⟨⟨hA1, hA2⟩, hr1, hr2⟩ := hpq
    have c1 := card_supportSet p.1
    have c2 := card_supportSet p.2
    have hs0 : shape p.1 0 = shape p.2 0 := by rw [hp.1.2]
    have hj := hp.2
    have hc1 : (supportSet p.1).card = j := by omega
    have hc2 : (supportSet p.2).card = j := by omega
    exact Prod.ext (eq_of_reduceWord_eq hA1 hc1 hr1) (eq_of_reduceWord_eq hA2 hc2 hr2)

theorem choose_sq_mul_factorial_le (k j : ℕ) :
    ((k.choose j : ℝ) * k.choose j * j.factorial) ≤ ((k : ℝ) ^ 2) ^ j / j.factorial := by
  have hf : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  have hd : ((k.choose j * j.factorial : ℕ) : ℝ) ≤ (k : ℝ) ^ j := by
    have := Nat.descFactorial_le_pow k j
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm] at this
    exact_mod_cast this
  have hd0 : (0 : ℝ) ≤ ((k.choose j * j.factorial : ℕ) : ℝ) := by positivity
  rw [le_div_iff₀ hf]
  push_cast at hd hd0
  have : ((k.choose j : ℝ) * j.factorial) ^ 2 ≤ ((k : ℝ) ^ j) ^ 2 :=
    pow_le_pow_left₀ hd0 hd 2
  calc (k.choose j : ℝ) * k.choose j * j.factorial * j.factorial =
      ((k.choose j : ℝ) * j.factorial) ^ 2 := by ring
    _ ≤ ((k : ℝ) ^ j) ^ 2 := this
    _ = ((k : ℝ) ^ 2) ^ j := by ring

theorem sum_exp_sameShapePairs_le (u : ℝ) (hu : 0 ≤ u) :
    ∑ p ∈ sameShapePairs k, Real.exp (-(transpositionEigenvalue p.2 * u)) ≤
      Real.exp (k ^ 2 * Real.exp (-(u * k / 2))) := by
  set x := Real.exp (-(u * k / 2)) with hx
  have hx0 : 0 ≤ x := (Real.exp_pos _).le
  have step1 : ∀ p ∈ sameShapePairs k,
      Real.exp (-(transpositionEigenvalue p.2 * u)) ≤ x ^ (k - shape p.2 0) := by
    intro p hp
    have hY := mem_latticeWords.1 (Finset.mem_product.1 (Finset.mem_filter.1 hp).1).2
    have hκ := eigenvalue_ge p.2 hY
    have hle : shape p.2 0 ≤ k := by have := card_supportSet p.2; omega
    rw [hx, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    rw [Nat.cast_sub hle]
    nlinarith
  calc ∑ p ∈ sameShapePairs k, Real.exp (-(transpositionEigenvalue p.2 * u))
      ≤ ∑ p ∈ sameShapePairs k, x ^ (k - shape p.2 0) := Finset.sum_le_sum step1
    _ = ∑ j ∈ range (k + 1), ∑ p ∈ (sameShapePairs k).filter (fun p => k - shape p.2 0 = j),
          x ^ (k - shape p.2 0) := by
        rw [Finset.sum_fiberwise_of_maps_to]
        intro p _
        rw [Finset.mem_range]
        omega
    _ = ∑ j ∈ range (k + 1),
          (((sameShapePairs k).filter (fun p => k - shape p.2 0 = j)).card : ℝ) * x ^ j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hc : ∀ p ∈ (sameShapePairs k).filter (fun p => k - shape p.2 0 = j),
            x ^ (k - shape p.2 0) = x ^ j := fun p hp => by rw [(Finset.mem_filter.1 hp).2]
        rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ range (k + 1), ((k : ℝ) ^ 2 * x) ^ j / j.factorial := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hc : (((sameShapePairs k).filter (fun p => k - shape p.2 0 = j)).card : ℝ) ≤
            (k.choose j : ℝ) * k.choose j * j.factorial := by
          exact_mod_cast card_sameShapePairs_filter_le j
        calc (((sameShapePairs k).filter (fun p => k - shape p.2 0 = j)).card : ℝ) * x ^ j
            ≤ ((k.choose j : ℝ) * k.choose j * j.factorial) * x ^ j :=
              mul_le_mul_of_nonneg_right hc (pow_nonneg hx0 j)
          _ ≤ (((k : ℝ) ^ 2) ^ j / j.factorial) * x ^ j :=
              mul_le_mul_of_nonneg_right (choose_sq_mul_factorial_le k j) (pow_nonneg hx0 j)
          _ = ((k : ℝ) ^ 2 * x) ^ j / j.factorial := by rw [mul_pow]; ring
    _ ≤ Real.exp ((k : ℝ) ^ 2 * x) := Real.sum_le_exp_of_nonneg (by positivity) _

end

end B0155
