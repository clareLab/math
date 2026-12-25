module

public import B0117.Bias
public import B0117.TwoBlockRank
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Central
public import B0117.Statements.Main

@[expose] public section

namespace B0117

open B0055

open Finset Function Statements B0055.Statements

open scoped Classical

def weightedSum {I : Type} [Fintype I] (w : I → ZMod 2) : (I → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun v := ∑ i, w i * v i
  map_add' u v := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

noncomputable def monomialSum {I : Type} [Fintype I] {d n : ℕ} (w : I → ZMod 2)
    (c : I → Fin d → Fin n) : (Fin d → Fin n → ZMod 2) →ₘₗ[ZMod 2] ZMod 2 :=
  (weightedSum w).compMultilinearMap (MultilinearMap.pi fun i =>
    (MultilinearMap.mkPiAlgebra (ZMod 2) (Fin d) (ZMod 2)).compLinearMap
      fun l => LinearMap.proj (c i l))

theorem monomialSum_apply {I : Type} [Fintype I] {d n : ℕ} (w : I → ZMod 2)
    (c : I → Fin d → Fin n) (x : Fin d → Fin n → ZMod 2) :
    monomialSum w c x = ∑ i, w i * ∏ l, x l (c i l) := rfl

noncomputable def diagonalForm (k n : ℕ) : (Fin k → Fin n → ZMod 2) →ₘₗ[ZMod 2] ZMod 2 :=
  monomialSum (I := Fin n) (fun _ => 1) fun u _ => u

theorem diagonalForm_apply (k n : ℕ) (v : Fin k → Fin n → ZMod 2) :
    diagonalForm k n v = ∑ u, ∏ j, v j u := by
  simp only [diagonalForm, monomialSum_apply, one_mul]

theorem diagonalForm_comp_perm (k n : ℕ) (π : Equiv.Perm (Fin k)) (v : Fin k → Fin n → ZMod 2) :
    diagonalForm k n (v ∘ π) = diagonalForm k n v := by
  rw [diagonalForm_apply, diagonalForm_apply]
  exact Finset.sum_congr rfl fun u _ => Equiv.prod_comp π fun j => v j u

theorem signTwo_add (a b : ZMod 2) : signTwo (a + b) = signTwo a * signTwo b := by
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl <;> decide

theorem signTwo_sum {n : ℕ} (f : Fin n → ZMod 2) : signTwo (∑ u, f u) = ∏ u, signTwo (f u) := by
  induction n with
  | zero => simp [signTwo]
  | succ n ih => rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc, signTwo_add, ih]

theorem signTwo_prod_eq (k : ℕ) (z : Fin k → ZMod 2) :
    signTwo (∏ j, z j) = 1 - 2 * (if z = fun _ => 1 then 1 else 0) := by
  split_ifs with h
  · subst h; simp [signTwo]
  · have : ∃ j, z j = 0 := by
      by_contra hn
      exact h (funext fun j => (zmod_two_cases (z j)).resolve_left fun h0 => hn ⟨j, h0⟩)
    obtain ⟨j, hj⟩ := this
    rw [Finset.prod_eq_zero (mem_univ j) hj]
    simp [signTwo]

theorem sum_signTwo_prod (k : ℕ) : ∑ z : Fin k → ZMod 2, signTwo (∏ j, z j) = 2 ^ k - 2 := by
  simp only [signTwo_prod_eq, Finset.sum_sub_distrib, sum_const, card_univ, Fintype.card_fun,
    ZMod.card, Fintype.card_fin, ← Finset.mul_sum, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
  push_cast
  ring

theorem sum_signTwo_diagonalForm (k n : ℕ) :
    ∑ x, signTwo (diagonalForm k n x) = (2 ^ k - 2) ^ n := by
  simp only [diagonalForm_apply, signTwo_sum]
  rw [← (Equiv.piComm fun (_ : Fin n) (_ : Fin k) => ZMod 2).sum_comp]
  have e : ∀ y : Fin n → Fin k → ZMod 2,
      ∏ u, signTwo (∏ j, (Equiv.piComm fun (_ : Fin n) (_ : Fin k) => ZMod 2) y j u) =
        ∏ u, signTwo (∏ j, y u j) := fun y => rfl
  simp only [e]
  calc ∑ y : Fin n → Fin k → ZMod 2, ∏ u, signTwo (∏ j, y u j) =
        ∏ u : Fin n, ∑ z : Fin k → ZMod 2, signTwo (∏ j, z j) := by
        rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    _ = (2 ^ k - 2) ^ n := by
        simp only [sum_signTwo_prod, prod_const, card_univ, Fintype.card_fin]

theorem two_mul_pow_self_le (a : ℕ) : 2 * a ^ (a + 1) ≤ (a + 1) ^ (a + 1) := by
  have aux : ∀ j : ℕ, a ^ j * (a + j) ≤ (a + 1) ^ j * a := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      calc a ^ (j + 1) * (a + (j + 1)) = a ^ j * (a * (a + j + 1)) := by ring
        _ ≤ a ^ j * ((a + j) * (a + 1)) := Nat.mul_le_mul_left _ (by nlinarith)
        _ = a ^ j * (a + j) * (a + 1) := by ring
        _ ≤ (a + 1) ^ j * a * (a + 1) := Nat.mul_le_mul_right _ ih
        _ = (a + 1) ^ (j + 1) * a := by ring
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · have h := aux (a + 1)
    refine Nat.le_of_mul_le_mul_left ?_ ha
    have e : a * (2 * a ^ (a + 1)) + a ^ (a + 1) = a ^ (a + 1) * (a + (a + 1)) := by ring
    calc a * (2 * a ^ (a + 1)) ≤ a ^ (a + 1) * (a + (a + 1)) := by omega
      _ ≤ (a + 1) ^ (a + 1) * a := h
      _ = a * (a + 1) ^ (a + 1) := by ring

theorem lt_of_pow_le_two_pow_mul (M s n : ℕ) (hM : 1 ≤ M)
    (h : M ^ n ≤ 2 ^ s * (M - 1) ^ n) : n < M * (s + 1) := by
  by_contra hn
  rw [not_lt] at hn
  obtain ⟨a, rfl⟩ : ∃ a, M = a + 1 := ⟨M - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h
  have hq : 2 ^ (s + 1) * a ^ ((a + 1) * (s + 1)) ≤ (a + 1) ^ ((a + 1) * (s + 1)) := by
    rw [pow_mul, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (two_mul_pow_self_le a) _
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hn
  have h1 : 2 ^ (s + 1) * a ^ n ≤ (a + 1) ^ n := by
    rw [hr, pow_add a, pow_add (a + 1)]
    calc 2 ^ (s + 1) * (a ^ ((a + 1) * (s + 1)) * a ^ r) =
          (2 ^ (s + 1) * a ^ ((a + 1) * (s + 1))) * a ^ r := by ring
      _ ≤ (a + 1) ^ ((a + 1) * (s + 1)) * (a + 1) ^ r :=
          Nat.mul_le_mul hq (Nat.pow_le_pow_left (by omega) _)
  have h2 : 2 ^ (s + 1) * a ^ n ≤ 2 ^ s * a ^ n := h1.trans h
  have h3 : a ^ n = 0 := by
    have hX : 2 ^ s * a ^ n = 0 := by
      have : 2 ^ (s + 1) * a ^ n = 2 * (2 ^ s * a ^ n) := by ring
      omega
    exact (Nat.mul_eq_zero.1 hX).resolve_left (by positivity)
  have hn0 : 0 < n := lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) hn
  have ha : a = 0 := (pow_eq_zero_iff (by omega)).1 h3
  subst ha
  simp only [zero_add, one_pow] at h
  rw [zero_pow (by omega), mul_zero] at h
  omega

def pairProd {m n : ℕ} (x : Fin (2 * m + 2) → Fin n → ZMod 2) (J : Finset (Fin (2 * m + 2)))
    (a b : Fin n) : ZMod 2 :=
  ∏ l, x l (if l ∈ J then a else b)

def ltPairs (n : ℕ) : Finset (Fin n × Fin n) := univ.filter fun p => p.1 < p.2

def avoiding (m : ℕ) (j : Fin (2 * m + 2)) : Finset (Finset (Fin (2 * m + 2))) :=
  (univ.powersetCard (m + 1)).filter fun J => j ∉ J

def separating (m : ℕ) (i j : Fin (2 * m + 2)) : Finset (Finset (Fin (2 * m + 2))) :=
  (univ.powersetCard (m + 1)).filter fun J => i ∈ J ∧ j ∉ J

noncomputable def evenPrimitive (m n : ℕ) :
    (Fin (2 * m + 2) → Fin n → ZMod 2) →ₘₗ[ZMod 2] ZMod 2 :=
  monomialSum (I := (Fin n × Fin n) × Finset (Fin (2 * m + 2)))
    (fun q => if q.1 ∈ ltPairs n ∧ q.2 ∈ avoiding m (lastPos m) then 1 else 0)
    fun q l => if l ∈ q.2 then q.1.1 else q.1.2

theorem evenPrimitive_apply {m n : ℕ} (x : Fin (2 * m + 2) → Fin n → ZMod 2) :
    evenPrimitive m n x = ∑ p ∈ ltPairs n, ∑ J ∈ avoiding m (lastPos m), pairProd x J p.1 p.2 := by
  simp only [evenPrimitive, monomialSum_apply, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter, ← Finset.sum_product']
  refine Finset.sum_congr ?_ fun q _ => rfl
  ext q
  simp [mem_product]

theorem pairProd_comp_perm {m n : ℕ} (x : Fin (2 * m + 2) → Fin n → ZMod 2)
    (π : Equiv.Perm (Fin (2 * m + 2))) (J : Finset (Fin (2 * m + 2))) (a b : Fin n) :
    pairProd (x ∘ π) J a b = pairProd x (J.map π.toEmbedding) a b := by
  unfold pairProd
  rw [← Equiv.prod_comp π fun l => x l (if l ∈ J.map π.toEmbedding then a else b)]
  simp only [comp_apply, mem_map_equiv, Equiv.symm_apply_apply]

theorem pairProd_swap {m n : ℕ} (x : Fin (2 * m + 2) → Fin n → ZMod 2)
    (J : Finset (Fin (2 * m + 2))) (a b : Fin n) : pairProd x J b a = pairProd x Jᶜ a b := by
  unfold pairProd
  refine Finset.prod_congr rfl fun l _ => ?_
  by_cases hl : l ∈ J <;> simp [hl]

theorem pairProd_self {m n : ℕ} (x : Fin (2 * m + 2) → Fin n → ZMod 2)
    (J : Finset (Fin (2 * m + 2))) (a : Fin n) : pairProd x J a a = ∏ l, x l a := by
  simp [pairProd]

theorem prod_mul_prod_compl_eq_pairProd {m n : ℕ} (x : Fin (2 * m + 2) → Fin n → ZMod 2)
    (J : Finset (Fin (2 * m + 2))) (a b : Fin n) :
    (∏ l ∈ J, x l a) * ∏ l ∈ Jᶜ, x l b = pairProd x J a b := by
  unfold pairProd
  rw [show (∏ l, x l (if l ∈ J then a else b)) = ∏ l, (if l ∈ J then x l a else x l b) from
    Finset.prod_congr rfl fun l _ => apply_ite (x l) _ _ _, Finset.prod_ite]
  congr 2 <;> ext l <;> simp

theorem blockVal_diagonalForm {m n : ℕ} {J : Finset (Fin (2 * m + 2))} (hJ : J.card = m + 1)
    (x : Fin (2 * m + 2) → Fin n → ZMod 2) :
    blockVal (diagonalForm (m + 1) n) J x = ∑ a, ∏ l ∈ J, x l a := by
  simp only [blockVal, hJ, ↓reduceDIte, diagonalForm_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.prod_coe_sort J]
  exact Fintype.prod_equiv (J.orderIsoOfFin hJ).toEquiv _ _ fun i => rfl

theorem twoBlockProduct_diagonalForm {m n : ℕ} {J : Finset (Fin (2 * m + 2))}
    (hJ : J.card = m + 1) (x : Fin (2 * m + 2) → Fin n → ZMod 2) :
    blockVal (diagonalForm (m + 1) n) J x * blockVal (diagonalForm (m + 1) n) Jᶜ x =
      ∑ a, ∑ b, pairProd x J a b := by
  rw [blockVal_diagonalForm hJ, blockVal_diagonalForm (card_compl_half hJ), Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    prod_mul_prod_compl_eq_pairProd x J a b

theorem sum_sum_eq_ltPairs {n : ℕ} (g : Fin n → Fin n → ZMod 2) :
    ∑ a, ∑ b, g a b = ∑ p ∈ ltPairs n, (g p.1 p.2 + g p.2 p.1) + ∑ a, g a a := by
  rw [← Finset.sum_product', univ_product_univ,
    ← Finset.sum_filter_add_sum_filter_not univ (fun p : Fin n × Fin n => p.1 < p.2),
    ← Finset.sum_filter_add_sum_filter_not (univ.filter fun p : Fin n × Fin n => ¬p.1 < p.2)
      (fun p => p.2 < p.1)]
  have hB : ∑ p ∈ (univ.filter fun p : Fin n × Fin n => ¬p.1 < p.2).filter (fun p => p.2 < p.1),
      g p.1 p.2 = ∑ p ∈ ltPairs n, g p.2 p.1 := by
    refine Finset.sum_nbij' Prod.swap Prod.swap (fun p hp => ?_) (fun p hp => ?_)
      (fun p _ => rfl) (fun p _ => rfl) (fun p _ => rfl)
    · simp only [ltPairs, mem_filter, mem_univ, true_and, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact hp.2
    · simp only [ltPairs, mem_filter, mem_univ, true_and, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨not_lt.2 hp.le, hp⟩
  have hC : ∑ p ∈ (univ.filter fun p : Fin n × Fin n => ¬p.1 < p.2).filter
      (fun p => ¬p.2 < p.1), g p.1 p.2 = ∑ a, g a a := by
    refine Finset.sum_nbij' (fun p => p.1) (fun a => (a, a)) (fun p _ => mem_univ _)
      (fun a _ => ?_) (fun p hp => ?_) (fun a _ => rfl) (fun p hp => ?_)
    · simp
    · simp only [mem_filter, mem_univ, true_and, not_lt] at hp
      exact Prod.ext rfl (le_antisymm hp.2 hp.1)
    · simp only [mem_filter, mem_univ, true_and, not_lt] at hp
      rw [le_antisymm hp.2 hp.1]
  rw [hB, hC, Finset.sum_add_distrib]
  simp only [ltPairs]
  ring

theorem separating_self (m : ℕ) (i : Fin (2 * m + 2)) : separating m i i = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro J hJ
  have := (mem_filter.1 hJ).2
  exact this.2 this.1

theorem card_separating_of_ne {m : ℕ} {i : Fin (2 * m + 2)} (hi : i ≠ lastPos m) :
    (separating m i (lastPos m)).card = (2 * m).choose m := by
  let R := (univ.erase i).erase (lastPos m)
  have hR : R.card = 2 * m := by
    rw [card_erase_of_mem (mem_erase.2 ⟨Ne.symm hi, mem_univ _⟩), card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_fin]
    omega
  have hRi : i ∉ R := by simp [R]
  have hRl : lastPos m ∉ R := by simp [R]
  rw [show (2 * m).choose m = (powersetCard m R).card by rw [card_powersetCard, hR]]
  refine Finset.card_nbij' (fun J => J.erase i) (fun J => insert i J) (fun J hJ => ?_)
    (fun J hJ => ?_) (fun J hJ => ?_) (fun J hJ => ?_)
  · simp only [separating, mem_coe, mem_filter, mem_powersetCard, subset_univ, true_and] at hJ
    simp only [mem_coe, mem_powersetCard]
    refine ⟨fun l hl => ?_, ?_⟩
    · simp only [R, mem_erase, mem_univ, and_true]
      exact ⟨fun h => hJ.2.2 (h ▸ mem_of_mem_erase hl), ne_of_mem_erase hl⟩
    · rw [card_erase_of_mem hJ.2.1, hJ.1]; rfl
  · simp only [mem_coe, mem_powersetCard] at hJ
    have hiJ : i ∉ J := fun h => hRi (hJ.1 h)
    simp only [separating, mem_coe, mem_filter, mem_powersetCard, subset_univ, true_and]
    refine ⟨by rw [card_insert_of_notMem hiJ, hJ.2], mem_insert_self _ _, fun h => ?_⟩
    rcases mem_insert.1 h with h | h
    · exact hi h.symm
    · exact hRl (hJ.1 h)
  · simp only [separating, mem_coe, mem_filter] at hJ
    exact insert_erase hJ.2.1
  · simp only [mem_coe, mem_powersetCard] at hJ
    exact erase_insert fun h => hRi (hJ.1 h)

theorem card_separating_le {m : ℕ} (i : Fin (2 * m + 2)) :
    (separating m i (lastPos m)).card ≤ (2 * m).choose m := by
  by_cases hi : i = lastPos m
  · rw [hi, separating_self, card_empty]
    exact Nat.zero_le _
  · exact (card_separating_of_ne hi).le

theorem card_separating_cast {m : ℕ} (hm : 1 ≤ m) (i : Fin (2 * m + 2)) :
    ((separating m i (lastPos m)).card : ZMod 2) = 0 := by
  by_cases hi : i = lastPos m
  · rw [hi, separating_self, card_empty, Nat.cast_zero]
  · rw [card_separating_of_ne hi, ← Nat.centralBinom_eq_two_mul_choose]
    obtain ⟨c, hc⟩ := Nat.two_dvd_centralBinom_of_one_le hm
    rw [hc, Nat.cast_mul]
    exact zero_mul _

theorem twoBlockSum_eq_separating {K V : Type} [Field K] [AddCommGroup V] [Module K V] {m : ℕ}
    (σ : (Fin (m + 1) → V) →ₘₗ[K] K) (i j : Fin (2 * m + 2))
    (h : Fin (2 * m + 2) → V) :
    twoBlockSum σ i j h = ∑ J ∈ separating m i j, blockVal σ J h * blockVal σ Jᶜ h := rfl

theorem twoBlockSum_decompOn {K V : Type} [Field K] [AddCommGroup V] [Module K V] {m : ℕ}
    (σ : (Fin (m + 1) → V) →ₘₗ[K] K) (i : Fin (2 * m + 2)) :
    DecompOn Set.univ univ (twoBlockSum σ i (lastPos m)) ((2 * m).choose m) := by
  have hS : ∀ J ∈ separating m i (lastPos m), J.card = m + 1 :=
    fun J hJ => (mem_powersetCard.1 (mem_filter.1 hJ).1).2
  refine ⟨separating m i (lastPos m), inferInstance, fun J => twoBlockTerm σ J.1, ?_,
    fun J => twoBlockTerm_isValid σ (hS J.1 J.2), fun h _ => ?_⟩
  · rw [Fintype.card_coe]; exact card_separating_le i
  · rw [twoBlockSum_eq_separating, ← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun J _ => (twoBlockTerm_eval σ (hS J.1 J.2) h).symm

theorem evenPrimitive_add_comp {m n : ℕ} (hm : 1 ≤ m) (π : Equiv.Perm (Fin (2 * m + 2)))
    (x : Fin (2 * m + 2) → Fin n → ZMod 2) :
    evenPrimitive m n x + evenPrimitive m n (x ∘ π) =
      twoBlockSum (diagonalForm (m + 1) n) (π (lastPos m)) (lastPos m) x := by
  have h1 : evenPrimitive m n (x ∘ π) =
      ∑ p ∈ ltPairs n, ∑ J ∈ avoiding m (π (lastPos m)), pairProd x J p.1 p.2 := by
    rw [evenPrimitive_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [pairProd_comp_perm]
    refine Finset.sum_nbij' (fun J => J.map π.toEmbedding) (fun J => J.map π.symm.toEmbedding)
      (fun J hJ => ?_) (fun J hJ => ?_) (fun J _ => Term.map_map_symm J π) (fun J _ => ?_)
      (fun J _ => rfl)
    · simp only [avoiding, mem_filter, mem_powersetCard, subset_univ, true_and, card_map,
        mem_map_equiv, Equiv.symm_apply_apply] at hJ ⊢
      exact hJ
    · simp only [avoiding, mem_filter, mem_powersetCard, subset_univ, true_and, card_map,
        mem_map_equiv, Equiv.symm_symm] at hJ ⊢
      exact hJ
    · have := Term.map_map_symm J π.symm
      rwa [Equiv.symm_symm] at this
  have h2 : ∀ p : Fin n × Fin n,
      ∑ J ∈ avoiding m (lastPos m), pairProd x J p.1 p.2 +
        ∑ J ∈ avoiding m (π (lastPos m)), pairProd x J p.1 p.2 =
      ∑ J ∈ separating m (π (lastPos m)) (lastPos m),
        (pairProd x J p.1 p.2 + pairProd x Jᶜ p.1 p.2) := by
    intro p
    rw [← Finset.sum_filter_add_sum_filter_not (avoiding m (lastPos m))
        (fun J => π (lastPos m) ∈ J),
      ← Finset.sum_filter_add_sum_filter_not (avoiding m (π (lastPos m)))
        (fun J => lastPos m ∈ J)]
    have e1 : (avoiding m (lastPos m)).filter (fun J => π (lastPos m) ∈ J) =
        separating m (π (lastPos m)) (lastPos m) := by
      ext J; simp only [avoiding, separating, mem_filter]; tauto
    have e2 : (avoiding m (lastPos m)).filter (fun J => π (lastPos m) ∉ J) =
        (avoiding m (π (lastPos m))).filter (fun J => lastPos m ∉ J) := by
      ext J; simp only [avoiding, mem_filter]; tauto
    have e3 : (avoiding m (π (lastPos m))).filter (fun J => lastPos m ∈ J) =
        separating m (lastPos m) (π (lastPos m)) := by
      ext J; simp only [avoiding, separating, mem_filter]; tauto
    have e4 : ∑ J ∈ separating m (lastPos m) (π (lastPos m)), pairProd x J p.1 p.2 =
        ∑ J ∈ separating m (π (lastPos m)) (lastPos m), pairProd x Jᶜ p.1 p.2 := by
      refine Finset.sum_nbij' (fun J => Jᶜ) (fun J => Jᶜ) (fun J hJ => ?_) (fun J hJ => ?_)
        (fun J _ => compl_compl J) (fun J _ => compl_compl J) (fun J _ => by rw [compl_compl])
      · simp only [separating, mem_filter, mem_powersetCard, subset_univ, true_and,
          mem_compl] at hJ ⊢
        exact ⟨card_compl_half hJ.1, hJ.2.2, not_not.2 hJ.2.1⟩
      · simp only [separating, mem_filter, mem_powersetCard, subset_univ, true_and,
          mem_compl] at hJ ⊢
        exact ⟨card_compl_half hJ.1, hJ.2.2, not_not.2 hJ.2.1⟩
    rw [e1, e2, e3, e4, Finset.sum_add_distrib]
    have := CharTwo.add_self_eq_zero
      (∑ J ∈ (avoiding m (π (lastPos m))).filter (fun J => lastPos m ∉ J), pairProd x J p.1 p.2)
    linear_combination this
  have h3 : twoBlockSum (diagonalForm (m + 1) n) (π (lastPos m)) (lastPos m) x =
      ∑ p ∈ ltPairs n, ∑ J ∈ separating m (π (lastPos m)) (lastPos m),
        (pairProd x J p.1 p.2 + pairProd x Jᶜ p.1 p.2) +
      (separating m (π (lastPos m)) (lastPos m)).card • ∑ a, ∏ l, x l a := by
    rw [twoBlockSum_eq_separating]
    have e : ∀ J ∈ separating m (π (lastPos m)) (lastPos m),
        blockVal (diagonalForm (m + 1) n) J x * blockVal (diagonalForm (m + 1) n) Jᶜ x =
        ∑ p ∈ ltPairs n, (pairProd x J p.1 p.2 + pairProd x Jᶜ p.1 p.2) + ∑ a, ∏ l, x l a := by
      intro J hJ
      rw [twoBlockProduct_diagonalForm (mem_powersetCard.1 (mem_filter.1 hJ).1).2,
        sum_sum_eq_ltPairs]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun p _ => by rw [pairProd_swap x J p.1 p.2])
        (Finset.sum_congr rfl fun a _ => pairProd_self x J a)
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_comm, sum_const]
  rw [evenPrimitive_apply x, h1, ← Finset.sum_add_distrib, h3, nsmul_eq_mul,
    card_separating_cast hm, zero_mul, add_zero]
  exact Finset.sum_congr rfl fun p _ => h2 p

theorem evenOrderCounterexamples : Statements.EvenOrderCounterexamples := by
  intro k hk hev
  obtain ⟨r, hr⟩ := hev
  obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 2 := ⟨r - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  obtain ⟨C₀, hC₀⟩ := partitionRankLE_of_twoBlock m hm
  refine ⟨2 ^ m * (1 + C₀) + 2 ^ m + (1 + C₀), fun n =>
    ⟨evenPrimitive m n, fun π => ?_, fun S D hS hD => ?_⟩⟩
  · have e1 : 2 * m + 2 - 2 = 2 * m := by omega
    have e2 : (2 * m + 2) / 2 - 1 = m := by omega
    rw [e1, e2]
    refine partitionRankLE_of_decompOn (by omega)
      ((twoBlockSum_decompOn (diagonalForm (m + 1) n) (π (lastPos m))).congr fun h _ => ?_)
    rw [CharTwo.sub_eq_add]
    exact (evenPrimitive_add_comp hm π h).symm
  · have hσ : ∀ (π : Equiv.Perm (Fin (m + 1))) h,
        diagonalForm (m + 1) n (h ∘ π) = diagonalForm (m + 1) n h :=
      fun π h => diagonalForm_comp_perm _ _ π h
    have hTfix : ∀ π : Equiv.Perm (Fin (2 * m + 2)), π (lastPos m) = lastPos m →
        ∀ h, evenPrimitive m n (h ∘ π) = evenPrimitive m n h := by
      intro π hπ h
      have := evenPrimitive_add_comp (n := n) hm π h
      rw [hπ, twoBlockSum_self] at this
      linear_combination this - CharTwo.add_self_eq_zero (evenPrimitive m n h)
    have hβ : ∀ π : Equiv.Perm (Fin (2 * m + 2)), π (lastPos m) = lastPos m →
        ∀ h, (evenPrimitive m n - S) (h ∘ π) = (evenPrimitive m n - S) h := by
      intro π hπ h
      show evenPrimitive m n (h ∘ π) - S (h ∘ π) = evenPrimitive m n h - S h
      rw [hTfix π hπ, hS]
    have hid : ∀ h, (evenPrimitive m n - S) h +
        (evenPrimitive m n - S) (h ∘ Equiv.swap (penultPos m) (lastPos m)) =
        twoBlock (diagonalForm (m + 1) n) h := by
      intro h
      show evenPrimitive m n h - S h +
        (evenPrimitive m n (h ∘ Equiv.swap (penultPos m) (lastPos m)) -
        S (h ∘ Equiv.swap (penultPos m) (lastPos m))) = _
      have := evenPrimitive_add_comp (n := n) hm (Equiv.swap (penultPos m) (lastPos m)) h
      rw [Equiv.swap_apply_right] at this
      rw [twoBlock_eq_twoBlockSum, ← this, hS]
      have := CharTwo.add_self_eq_zero (S h)
      linear_combination -this
    have hrank := hC₀ (ZMod 2) (Fin n → ZMod 2) (diagonalForm (m + 1) n) (evenPrimitive m n - S) D
      hσ hβ hid hD
    have hb := pow_le_bias (diagonalForm (m + 1) n) hrank
    rw [sum_signTwo_diagonalForm] at hb
    set s := C₀ * (1 + D) ^ C₀ with hs
    have hM : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hb' : ((2 ^ m : ℕ) : ℤ) ^ n ≤ 2 ^ s * (((2 ^ m : ℕ) : ℤ) - 1) ^ n := by
      have e3 : (2 : ℤ) ^ (n * (m + 1)) = 2 ^ n * (2 ^ m) ^ n := by
        rw [← pow_mul, ← pow_add]; congr 1; ring
      have e4 : ((2 : ℤ) ^ (m + 1) - 2) ^ n = 2 ^ n * (2 ^ m - 1) ^ n := by
        rw [← mul_pow]; congr 1; ring
      rw [e3, e4] at hb
      push_cast
      have h2n : (0 : ℤ) < 2 ^ n := by positivity
      refine le_of_mul_le_mul_left ?_ h2n
      calc (2 : ℤ) ^ n * (2 ^ m) ^ n ≤ 2 ^ s * (2 ^ n * (2 ^ m - 1) ^ n) := hb
        _ = 2 ^ n * (2 ^ s * (2 ^ m - 1) ^ n) := by ring
    have hnat : (2 ^ m) ^ n ≤ 2 ^ s * (2 ^ m - 1) ^ n := by
      have := hb'
      rw [← Nat.cast_one, ← Nat.cast_sub hM] at this
      exact_mod_cast this
    have hlt := lt_of_pow_le_two_pow_mul (2 ^ m) s n hM hnat
    have hmul : 2 ^ m * (s + 1) ≤ polyBound (2 ^ m * (1 + C₀) + 2 ^ m + (1 + C₀)) D := by
      have h1 : 2 ^ m ≤ polyBound (2 ^ m) D := le_polyBound_const _ _
      have h2 : s + 1 ≤ polyBound (1 + C₀) D := by
        rw [add_comm s 1]
        exact polyBound_add (le_polyBound_const 1 D) le_rfl
      exact polyBound_mul h1 h2
    exact hlt.le.trans hmul

end B0117
