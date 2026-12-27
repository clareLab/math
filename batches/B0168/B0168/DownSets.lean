module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fin.Tuple.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Log
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace B0168

open Finset

def shapeBox {k : ℕ} (q : Fin k → ℕ) : Finset (Fin k → ℕ) :=
  Fintype.piFinset fun i => Icc 1 (q i)

theorem mem_shapeBox {k : ℕ} {q p : Fin k → ℕ} : p ∈ shapeBox q ↔ ∀ i, 1 ≤ p i ∧ p i ≤ q i := by
  simp [shapeBox, Fintype.mem_piFinset]

theorem card_shapeBox {k : ℕ} (q : Fin k → ℕ) : #(shapeBox q) = ∏ i, q i := by
  simp [shapeBox, Fintype.card_piFinset]

theorem sum_piFinset_succ {β : Type*} [AddCommMonoid β] {n : ℕ} (S : Fin (n + 1) → Finset ℕ)
    (F : (Fin (n + 1) → ℕ) → β) :
    ∑ u ∈ Fintype.piFinset S, F u =
      ∑ a ∈ S 0, ∑ v ∈ Fintype.piFinset (fun i => S i.succ), F (Fin.cons a v) := by
  have h := Finset.filter_piFinset_eq_map_consEquiv S (fun _ => True)
  simp only [filter_true] at h
  rw [h, sum_map, sum_product]
  rfl

theorem card_add_prod_le_of_notMem {k : ℕ} {q p : Fin k → ℕ} {S : Finset (Fin k → ℕ)}
    (hS : S ⊆ shapeBox q) (hdown : ∀ u ∈ S, ∀ v ∈ shapeBox q, v ≤ u → v ∈ S)
    (hp : p ∈ shapeBox q) (hpS : p ∉ S) : #S + ∏ i, (q i + 1 - p i) ≤ ∏ i, q i := by
  classical
  have hT : Fintype.piFinset (fun i => Icc (p i) (q i)) ⊆ shapeBox q := fun u hu => by
    rw [Fintype.mem_piFinset] at hu
    exact mem_shapeBox.2 fun i =>
      ⟨(mem_shapeBox.1 hp i).1.trans (mem_Icc.1 (hu i)).1, (mem_Icc.1 (hu i)).2⟩
  have hdisj : Disjoint S (Fintype.piFinset fun i => Icc (p i) (q i)) := by
    rw [Finset.disjoint_left]
    intro u hu huT
    exact hpS (hdown u hu p hp fun i => (mem_Icc.1 (Fintype.mem_piFinset.1 huT i)).1)
  have hcard : #(Fintype.piFinset fun i => Icc (p i) (q i)) = ∏ i, (q i + 1 - p i) := by
    simp [Fintype.card_piFinset]
  rw [← hcard, ← card_union_of_disjoint hdisj, ← card_shapeBox]
  exact card_le_card (union_subset hS hT)

theorem card_Icc_filter_mul_le (q w V : ℕ) (hw : 1 ≤ w) :
    (#{a ∈ Icc 1 q | a * w ≤ V} : ℚ) ≤ V / w := by
  have h : #{a ∈ Icc 1 q | a * w ≤ V} ≤ V / w := by
    calc #{a ∈ Icc 1 q | a * w ≤ V} ≤ #(Icc 1 (V / w)) := card_le_card fun a ha => by
          rw [mem_filter, mem_Icc] at ha
          rw [mem_Icc]
          exact ⟨ha.1.1, (Nat.le_div_iff_mul_le (by omega)).2 ha.2⟩
      _ = V / w := by simp
  calc (#{a ∈ Icc 1 q | a * w ≤ V} : ℚ) ≤ ((V / w : ℕ) : ℚ) := by exact_mod_cast h
    _ ≤ V / w := Nat.cast_div_le

theorem card_filter_prod_le (n : ℕ) (q : Fin (n + 1) → ℕ) (V : ℕ) :
    (#{u ∈ shapeBox q | ∏ i, u i ≤ V} : ℚ) ≤ V * ∏ i : Fin n, harmonic (q i.succ) := by
  rw [card_filter, Nat.cast_sum, shapeBox, sum_piFinset_succ, sum_comm]
  have hin : ∀ v ∈ Fintype.piFinset (fun i : Fin n => Icc 1 (q i.succ)),
      ∑ a ∈ Icc 1 (q 0),
        (((if ∏ i, (Fin.cons a v : Fin (n + 1) → ℕ) i ≤ V then 1 else 0 : ℕ)) : ℚ) ≤
        V * ∏ i, ((v i : ℕ) : ℚ)⁻¹ := by
    intro v hv
    have hw : 0 < ∏ i, v i := Finset.prod_pos fun i _ =>
      (mem_Icc.1 (Fintype.mem_piFinset.1 hv i)).1
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [← Nat.cast_sum, ← card_filter]
    calc (#{a ∈ Icc 1 (q 0) | a * ∏ i, v i ≤ V} : ℚ) ≤ (V : ℚ) / ((∏ i, v i : ℕ) : ℚ) :=
          card_Icc_filter_mul_le _ _ _ hw
      _ = V * ∏ i, ((v i : ℕ) : ℚ)⁻¹ := by
          rw [div_eq_mul_inv, Nat.cast_prod, Finset.prod_inv_distrib]
  calc _ ≤ ∑ v ∈ Fintype.piFinset (fun i : Fin n => Icc 1 (q i.succ)),
        (V : ℚ) * ∏ i, ((v i : ℕ) : ℚ)⁻¹ := sum_le_sum hin
    _ = V * ∏ i : Fin n, harmonic (q i.succ) := by
      rw [← mul_sum]
      congr 1
      simp only [harmonic_eq_sum_Icc]
      rw [Finset.prod_univ_sum]

theorem sum_Icc_inv_two_pow_log_le (t : ℕ) {q : ℕ} (hq : q ≤ 2 ^ t) :
    ∑ a ∈ Icc 1 q, ((1 : ℚ) / 2) ^ Nat.log 2 a ≤ t + 1 := by
  have key : ∀ t : ℕ, ∑ a ∈ Icc 1 (2 ^ t), ((1 : ℚ) / 2) ^ Nat.log 2 a ≤ t + 1 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have h1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
      have h2 : 2 ^ t ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hU : Icc 1 (2 ^ (t + 1)) = Icc 1 (2 ^ t) ∪ Ioc (2 ^ t) (2 ^ (t + 1)) := by
        ext x
        simp only [mem_union, mem_Icc, mem_Ioc]
        omega
      rw [hU, sum_union (Finset.disjoint_left.2 fun x hx hy => by
        rw [mem_Icc] at hx
        rw [mem_Ioc] at hy
        omega)]
      have hb : ∑ a ∈ Ioc (2 ^ t) (2 ^ (t + 1)), ((1 : ℚ) / 2) ^ Nat.log 2 a ≤ 1 := by
        calc ∑ a ∈ Ioc (2 ^ t) (2 ^ (t + 1)), ((1 : ℚ) / 2) ^ Nat.log 2 a ≤
            ∑ a ∈ Ioc (2 ^ t) (2 ^ (t + 1)), ((1 : ℚ) / 2) ^ t := by
              refine sum_le_sum fun a ha => pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
              rw [mem_Ioc] at ha
              exact Nat.le_log_of_pow_le (by norm_num) ha.1.le
          _ = 1 := by
              rw [sum_const, Nat.card_Ioc, nsmul_eq_mul]
              have : 2 ^ (t + 1) - 2 ^ t = 2 ^ t := by rw [pow_succ]; omega
              rw [this, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
              norm_num
      push_cast
      linarith
  exact (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hq)
    fun _ _ _ => by positivity).trans (key t)

theorem card_Icc_filter_log_le (q L m : ℕ) :
    (#{a ∈ Icc 1 q | Nat.log 2 a + L ≤ m} : ℚ) ≤ 2 ^ (m + 1) * ((1 : ℚ) / 2) ^ L := by
  by_cases hL : L ≤ m
  · have h : #{a ∈ Icc 1 q | Nat.log 2 a + L ≤ m} ≤ 2 ^ (m - L + 1) := by
      calc #{a ∈ Icc 1 q | Nat.log 2 a + L ≤ m} ≤ #(range (2 ^ (m - L + 1))) :=
            card_le_card fun a ha => by
              rw [mem_filter] at ha
              rw [mem_range]
              exact (Nat.lt_pow_succ_log_self (by norm_num) a).trans_le
                (Nat.pow_le_pow_right (by norm_num) (by omega))
        _ = 2 ^ (m - L + 1) := card_range _
    calc (#{a ∈ Icc 1 q | Nat.log 2 a + L ≤ m} : ℚ) ≤ ((2 ^ (m - L + 1) : ℕ) : ℚ) := by
          exact_mod_cast h
      _ = 2 ^ (m + 1) * ((1 : ℚ) / 2) ^ L := by
          rw [Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow,
            eq_mul_inv_iff_mul_eq₀ (by positivity), ← pow_add]
          congr 1
          omega
  · have h : #{a ∈ Icc 1 q | Nat.log 2 a + L ≤ m} = 0 :=
      card_eq_zero.2 (filter_eq_empty_iff.2 fun a _ => by omega)
    rw [h, Nat.cast_zero]
    positivity

theorem card_filter_sum_log_le (n : ℕ) (q : Fin (n + 1) → ℕ) (t m : ℕ)
    (hq : ∀ i, q i ≤ 2 ^ t) :
    (#{u ∈ shapeBox q | ∑ i, Nat.log 2 (u i) ≤ m} : ℚ) ≤ 2 * (t + 1) ^ n * 2 ^ m := by
  rw [card_filter, Nat.cast_sum, shapeBox, sum_piFinset_succ, sum_comm]
  have hin : ∀ v ∈ Fintype.piFinset (fun i : Fin n => Icc 1 (q i.succ)),
      ∑ a ∈ Icc 1 (q 0), (((if ∑ i, Nat.log 2 ((Fin.cons a v : Fin (n + 1) → ℕ) i) ≤ m
        then 1 else 0 : ℕ)) : ℚ) ≤ 2 ^ (m + 1) * ∏ i, ((1 : ℚ) / 2) ^ Nat.log 2 (v i) := by
    intro v _
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [← Nat.cast_sum, ← card_filter, prod_pow_eq_pow_sum]
    exact card_Icc_filter_log_le _ _ _
  calc _ ≤ ∑ v ∈ Fintype.piFinset (fun i : Fin n => Icc 1 (q i.succ)),
        (2 : ℚ) ^ (m + 1) * ∏ i, ((1 : ℚ) / 2) ^ Nat.log 2 (v i) := sum_le_sum hin
    _ = 2 ^ (m + 1) * ∏ i : Fin n, ∑ a ∈ Icc 1 (q i.succ), ((1 : ℚ) / 2) ^ Nat.log 2 a := by
      rw [← mul_sum, Finset.prod_univ_sum]
    _ ≤ 2 ^ (m + 1) * ∏ _i : Fin n, ((t : ℚ) + 1) := by
      gcongr with i
      exact sum_Icc_inv_two_pow_log_le t (hq _)
    _ = 2 * (t + 1) ^ n * 2 ^ m := by
      rw [prod_const, card_univ, Fintype.card_fin, pow_succ]
      ring

theorem exists_pow_two_mem_card_le {d t : ℕ} {q : Fin (d + 1) → ℕ} (hq : ∀ i, q i ≤ 2 ^ t)
    {S : Finset (Fin (d + 1) → ℕ)} (hS : S ⊆ shapeBox q)
    (hdown : ∀ u ∈ S, ∀ v ∈ shapeBox q, v ≤ u → v ∈ S) (hne : S.Nonempty) :
    ∃ a : Fin (d + 1) → ℕ, (∀ i, a i ≤ t) ∧ (fun i => 2 ^ a i) ∈ S ∧
      #S ≤ 2 * (t + 1) ^ d * 2 ^ (∑ i, a i) := by
  obtain ⟨p, hp, hmax⟩ := exists_max_image S (fun u => ∑ i, Nat.log 2 (u i)) hne
  have hp1 := mem_shapeBox.1 (hS hp)
  refine ⟨fun i => Nat.log 2 (p i), fun i => ?_, ?_, ?_⟩
  · calc Nat.log 2 (p i) ≤ Nat.log 2 (2 ^ t) := Nat.log_mono_right ((hp1 i).2.trans (hq i))
      _ = t := Nat.log_pow (by norm_num) t
  · refine hdown p hp _ (mem_shapeBox.2 fun i => ⟨Nat.one_le_two_pow, ?_⟩) fun i => ?_
    · exact (Nat.pow_log_le_self 2 (by have := (hp1 i).1; omega)).trans (hp1 i).2
    · exact Nat.pow_log_le_self 2 (by have := (hp1 i).1; omega)
  · have hsub : S ⊆ {u ∈ shapeBox q | ∑ i, Nat.log 2 (u i) ≤ ∑ i, Nat.log 2 (p i)} :=
      fun u hu => mem_filter.2 ⟨hS hu, hmax u hu⟩
    have h1 : (#S : ℚ) ≤ #{u ∈ shapeBox q | ∑ i, Nat.log 2 (u i) ≤ ∑ i, Nat.log 2 (p i)} := by
      exact_mod_cast card_le_card hsub
    have h2 := h1.trans (card_filter_sum_log_le d q t _ hq)
    exact_mod_cast h2

theorem exists_mem_card_le_harmonic {d : ℕ} {q : Fin (d + 1) → ℕ}
    {S : Finset (Fin (d + 1) → ℕ)} (hS : S ⊆ shapeBox q) (hne : S.Nonempty) :
    ∃ p ∈ S, #S ≤ #{u ∈ shapeBox q | ∏ i, u i ≤ ∏ i, p i} ∧
      (#S : ℚ) ≤ (∏ i : Fin d, harmonic (q i.succ)) * ∏ i, (p i : ℚ) := by
  obtain ⟨p, hp, hmax⟩ := exists_max_image S (fun u => ∏ i, u i) hne
  have hsub : S ⊆ {u ∈ shapeBox q | ∏ i, u i ≤ ∏ i, p i} :=
    fun u hu => mem_filter.2 ⟨hS hu, hmax u hu⟩
  refine ⟨p, hp, card_le_card hsub, ?_⟩
  calc (#S : ℚ) ≤ #{u ∈ shapeBox q | ∏ i, u i ≤ ∏ i, p i} := by
        exact_mod_cast card_le_card hsub
    _ ≤ ((∏ i, p i : ℕ) : ℚ) * ∏ i : Fin d, harmonic (q i.succ) := card_filter_prod_le d q _
    _ = (∏ i : Fin d, harmonic (q i.succ)) * ∏ i, (p i : ℚ) := by
      rw [Nat.cast_prod, mul_comm]

def productCount (d s : ℕ) : ℕ :=
  #{u ∈ shapeBox (fun _ : Fin (d + 1) => 2 ^ s) | ∏ i, u i ≤ 2 ^ s}

theorem sum_le_productCount (d s : ℕ) :
    ∑ a ∈ range s, 2 ^ a * productCount d (s - a - 1) ≤ productCount (d + 1) s := by
  have hcard : ∑ a ∈ range s, 2 ^ a * productCount d (s - a - 1) =
      #((range s).sigma fun a => Ico (2 ^ a) (2 ^ (a + 1)) ×ˢ
        {u ∈ shapeBox (fun _ : Fin (d + 1) => 2 ^ (s - a - 1)) |
          ∏ i, u i ≤ 2 ^ (s - a - 1)}) := by
    rw [card_sigma]
    refine sum_congr rfl fun a _ => ?_
    rw [card_product, Nat.card_Ico, productCount]
    congr 1
    rw [pow_succ]
    omega
  rw [hcard, productCount]
  refine card_le_card_of_injOn (fun x => (Fin.cons x.2.1 x.2.2 : Fin (d + 2) → ℕ)) ?_ ?_
  · intro x hx
    simp only [coe_sigma, Set.mem_sigma_iff, coe_range, Set.mem_Iio, coe_product,
      Set.mem_prod, coe_Ico, Set.mem_Ico, coe_filter, Set.mem_ofPred_eq, mem_shapeBox] at hx
    obtain ⟨ha, ⟨h1, h2⟩, hv, hvp⟩ := hx
    refine mem_filter.2 ⟨mem_shapeBox.2 fun i => ?_, ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.cons_zero]
        exact ⟨le_trans Nat.one_le_two_pow h1,
          h2.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))⟩
      · simp only [Fin.cons_succ]
        exact ⟨(hv i).1, (hv i).2.trans (Nat.pow_le_pow_right (by norm_num) (by omega))⟩
    · rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      calc x.2.1 * ∏ i, x.2.2 i ≤ 2 ^ (x.1 + 1) * 2 ^ (s - x.1 - 1) :=
            Nat.mul_le_mul h2.le hvp
        _ = 2 ^ s := by
            rw [← pow_add]
            congr 1
            omega
  · intro x hx y hy hxy
    simp only [coe_sigma, Set.mem_sigma_iff, coe_product, Set.mem_prod, coe_Ico,
      Set.mem_Ico] at hx hy
    have h0 : x.2.1 = y.2.1 := by simpa using congrFun hxy 0
    have h1 : x.2.2 = y.2.2 := funext fun i => by simpa using congrFun hxy i.succ
    have e1 : Nat.log 2 x.2.1 = x.1 := Nat.log_eq_of_pow_le_of_lt_pow hx.2.1.1 hx.2.1.2
    have e2 : Nat.log 2 y.2.1 = y.1 := Nat.log_eq_of_pow_le_of_lt_pow hy.2.1.1 hy.2.1.2
    exact Sigma.ext (by rw [← e1, ← e2, h0]) (heq_of_eq (Prod.ext h0 h1))

theorem sum_range_choose_eq_choose_succ (d : ℕ) :
    ∀ k, ∑ m ∈ range k, m.choose d = k.choose (d + 1)
  | 0 => by simp
  | k + 1 => by
    rw [sum_range_succ, sum_range_choose_eq_choose_succ d k, Nat.choose_succ_succ' k d, add_comm]

theorem sum_range_choose_sub_eq (d s : ℕ) :
    ∑ a ∈ range s, (s - a - 1).choose d = s.choose (d + 1) := by
  rw [← sum_range_choose_eq_choose_succ d s, ← sum_range_reflect (fun m => m.choose d) s]
  refine sum_congr rfl fun a _ => ?_
  show _ = (s - 1 - a).choose d
  congr 1
  omega

theorem choose_mul_le_productCount : ∀ d s : ℕ,
    s.choose d * 2 ^ s ≤ 2 ^ d * productCount d s
  | 0, s => by
    have h : productCount 0 s = 2 ^ s := by
      rw [productCount, filter_true_of_mem fun u hu => ?_, card_shapeBox]
      · simp
      · simpa using (mem_shapeBox.1 hu 0).2
    rw [h]
    simp
  | d + 1, s => by
    have ih := fun a => choose_mul_le_productCount d (s - a - 1)
    calc s.choose (d + 1) * 2 ^ s = (∑ a ∈ range s, (s - a - 1).choose d) * 2 ^ s := by
          rw [sum_range_choose_sub_eq]
      _ = ∑ a ∈ range s, 2 ^ (a + 1) * ((s - a - 1).choose d * 2 ^ (s - a - 1)) := by
          rw [sum_mul]
          refine sum_congr rfl fun a ha => ?_
          rw [mem_range] at ha
          have h2 : 2 ^ s = 2 ^ (a + 1) * 2 ^ (s - a - 1) := by
            rw [← pow_add]
            congr 1
            omega
          rw [h2]
          ring
      _ ≤ ∑ a ∈ range s, 2 ^ (a + 1) * (2 ^ d * productCount d (s - a - 1)) :=
          sum_le_sum fun a _ => Nat.mul_le_mul_left _ (ih a)
      _ = 2 ^ (d + 1) * ∑ a ∈ range s, 2 ^ a * productCount d (s - a - 1) := by
          rw [mul_sum]
          refine sum_congr rfl fun a _ => ?_
          ring
      _ ≤ 2 ^ (d + 1) * productCount (d + 1) s :=
          Nat.mul_le_mul_left _ (sum_le_productCount d s)

theorem choose_pred_mul_le {d s n : ℕ} (h : s.choose d * 2 ^ s ≤ 2 ^ d * n) :
    (s - 1).choose d * 2 ^ s ≤ 2 ^ (d + 1) * n :=
  calc (s - 1).choose d * 2 ^ s ≤ s.choose d * 2 ^ s :=
        Nat.mul_le_mul_right _ (Nat.choose_le_choose d (Nat.sub_le s 1))
    _ ≤ 2 ^ d * n := h
    _ ≤ 2 ^ (d + 1) * n := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem card_filter_fin_eq {k : ℕ} (q : Fin k → ℕ) (P : (Fin k → ℕ) → Prop) [DecidablePred P] :
    #{u : (∀ i, Fin (q i)) | P (fun i => (u i : ℕ) + 1)} = #{v ∈ shapeBox q | P v} := by
  refine card_bij (fun u _ i => (u i : ℕ) + 1) (fun u hu => ?_) (fun u _ w _ h => ?_)
    (fun v hv => ?_)
  · rw [mem_filter] at hu ⊢
    exact ⟨mem_shapeBox.2 fun i => ⟨by omega, (u i).isLt⟩, hu.2⟩
  · funext i
    have := congrFun h i
    exact Fin.ext (by simpa using this)
  · rw [mem_filter, mem_shapeBox] at hv
    have e : (fun i => ((⟨v i - 1, by have := hv.1 i; omega⟩ : Fin (q i)) : ℕ) + 1) = v :=
      funext fun i => by have := (hv.1 i).1; simp only; omega
    refine ⟨fun i => ⟨v i - 1, by have := hv.1 i; omega⟩, mem_filter.2 ⟨mem_univ _, ?_⟩, e⟩
    rw [e]
    exact hv.2

end B0168
