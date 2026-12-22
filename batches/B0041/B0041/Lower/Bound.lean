module

public import B0041.Lower.Shift
public import B0041.Lower.Orbit
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0041

open Finset Statements

variable {d k : ℕ}

theorem update_add_uvec (z : Fin d → ZMod k) (i : Fin d) (c : ZMod k) :
    Function.update z i c + uvec i = Function.update z i (c + 1) := by
  funext j
  simp only [Pi.add_apply, Function.update_apply, uvec, Pi.single_apply]
  split_ifs <;> simp

def stair (x y : Fin d → ZMod k) (m : ℕ) : Fin d → ZMod k :=
  fun j => if (j : ℕ) < m then y j else x j

theorem stair_zero (x y : Fin d → ZMod k) : stair x y 0 = x := by
  funext j
  simp [stair]

theorem stair_top (x y : Fin d → ZMod k) : stair x y d = y := by
  funext j
  simp [stair, j.2]

theorem stair_self (x y : Fin d → ZMod k) (i : Fin d) : stair x y i i = x i := by
  simp [stair]

theorem stair_succ (x y : Fin d → ZMod k) (i : Fin d) :
    stair x y (i + 1) = Function.update (stair x y i) i (y i) := by
  funext j
  by_cases h : j = i
  · subst h
    simp [stair]
  · have hv : (j : ℕ) ≠ i := fun e => h (Fin.ext e)
    simp only [stair, Function.update_apply, h, ↓reduceIte]
    simp only [show ((j : ℕ) < i + 1 ↔ (j : ℕ) < i) by omega]

theorem update_stair_self (x y : Fin d → ZMod k) (i : Fin d) :
    Function.update (stair x y i) i (x i) = stair x y i := by
  conv_rhs => rw [← Function.update_eq_self i (stair x y i)]
  rw [stair_self]

variable [Fact (1 < k)]

section Lines

variable (t : Fin d → Equiv.Perm (Punct d k))

def AgreesOnLine (i : Fin d) (z : Fin d → ZMod k) : Prop :=
  ∀ c : ZMod k, ∃ h : Function.update z i c ≠ 0,
    shift d k i ⟨Function.update z i c, h⟩ = t i ⟨Function.update z i c, h⟩

theorem agreesOnLine_update {i : Fin d} {z : Fin d → ZMod k} (c : ZMod k) :
    AgreesOnLine t i (Function.update z i c) ↔ AgreesOnLine t i z := by
  simp only [AgreesOnLine, Function.update_idem]

theorem agreesOnLine_step {i : Fin d} {z : Fin d → ZMod k} (hz : AgreesOnLine t i z) (w : Punct d k)
    (c : ZMod k) (hw : w.1 = Function.update z i c) :
    (t i w).1 = Function.update z i (c + 1) := by
  obtain ⟨h, he⟩ := hz c
  obtain rfl : w = ⟨Function.update z i c, h⟩ := Subtype.ext hw
  have h1 : Function.update z i c + uvec i ≠ 0 := by
    rw [update_add_uvec]
    exact (hz (c + 1)).1
  rw [← he, shift_val]
  show skipShift i (Function.update z i c) = _
  rw [skipShift_of_ne i h1, update_add_uvec]

theorem agreesOnLine_pow {i : Fin d} {z : Fin d → ZMod k} (hz : AgreesOnLine t i z) (w : Punct d k)
    (c : ZMod k) (hw : w.1 = Function.update z i c) (n : ℕ) :
    ((t i ^ n) w).1 = Function.update z i (c + n) := by
  induction n with
  | zero => simpa using hw
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, agreesOnLine_step t hz _ (c + n) ih]
    congr 1
    push_cast
    ring

theorem agreesOnLine_pow_k {i : Fin d} {x : Punct d k} (hx : AgreesOnLine t i x.1) :
    (t i ^ k) x = x := by
  apply Subtype.ext
  rw [agreesOnLine_pow t hx x (x.1 i) (Function.update_eq_self i x.1).symm k,
      ZMod.natCast_self, add_zero,
    Function.update_eq_self]

variable [NeZero k]

instance (i : Fin d) : DecidablePred (AgreesOnLine t i) := fun z => by
  unfold AgreesOnLine
  infer_instance

theorem card_lines_disagree_le (i : Fin d) :
    ((univ : Finset (Fin d → ZMod k)).filter fun b => ¬ AgreesOnLine t i b ∧ b i = 0).card ≤
      (univ.filter fun x : Punct d k => shift d k i x ≠ t i x).card + 1 := by
  calc _ ≤ (insert 0 ((univ.filter fun x : Punct d k => shift d k i x ≠ t i x).image
        fun x => Function.update x.1 i 0)).card := by
        apply card_le_card
        intro b hb
        simp only [mem_filter, mem_univ, true_and] at hb
        obtain ⟨hb, hb0⟩ := hb
        simp only [AgreesOnLine, not_forall, not_exists] at hb
        obtain ⟨c, hc⟩ := hb
        have hbase : Function.update (Function.update b i c) i 0 = b := by
          rw [Function.update_idem, ← hb0, Function.update_eq_self]
        rw [mem_insert, mem_image]
        by_cases h0 : Function.update b i c = 0
        · left
          rw [← hbase, h0]
          funext j
          simp [Function.update_apply]
        · right
          refine ⟨⟨Function.update b i c, h0⟩, ?_, hbase⟩
          simp only [mem_filter, mem_univ, true_and]
          exact hc h0
    _ ≤ _ := (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1)

theorem card_points_disagree_le (i : Fin d) :
    (univ.filter fun x : Punct d k => ¬ AgreesOnLine t i x.1).card ≤
      k * ((univ.filter fun x : Punct d k => shift d k i x ≠ t i x).card + 1) := by
  calc _ ≤ (((univ : Finset (Fin d → ZMod k)).filter fun b => ¬ AgreesOnLine t i b ∧ b i = 0) ×ˢ
        (univ : Finset (ZMod k))).card := by
        apply card_le_card_of_injOn (fun x : Punct d k => (Function.update x.1 i 0, x.1 i))
        · intro x hx
          have hx' : ¬ AgreesOnLine t i x.1 := (mem_filter.1 (mem_coe.1 hx)).2
          exact mem_coe.2 (mem_product.2 ⟨mem_filter.2 ⟨mem_univ _,
            fun h => hx' ((agreesOnLine_update t 0).1 h), by simp⟩, mem_univ _⟩)
        · intro x _ y _ hxy
          simp only [Prod.mk.injEq] at hxy
          apply Subtype.ext
          calc x.1 = Function.update (Function.update x.1 i 0) i (x.1 i) := by
                rw [Function.update_idem, Function.update_eq_self]
            _ = Function.update (Function.update y.1 i 0) i (y.1 i) := by rw [hxy.1, hxy.2]
            _ = y.1 := by rw [Function.update_idem, Function.update_eq_self]
    _ ≤ _ := by
        rw [card_product, card_univ, ZMod.card]
        calc _ ≤ ((univ.filter fun x : Punct d k => shift d k i x ≠ t i x).card + 1) * k :=
              Nat.mul_le_mul_right _ (card_lines_disagree_le t i)
          _ = _ := by ring

end Lines

variable [NeZero k]

section Stair

variable (t : Fin d → Equiv.Perm (Punct d k)) (ht : PairwiseCommuting t)

theorem stair_mem_orbit (x y : Punct d k) (hc : ∀ i : Fin d, AgreesOnLine t i (stair x.1 y.1 i)) :
    y ∈ orbitFin t ht x := by
  have key : ∀ m : ℕ, m ≤ d → ∃ h : stair x.1 y.1 m ≠ 0,
      (⟨stair x.1 y.1 m, h⟩ : Punct d k) ∈ orbitFin t ht x := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨by rw [stair_zero]; exact x.2, ?_⟩
      convert self_mem_orbitFin t ht x using 1
      exact Subtype.ext (stair_zero x.1 y.1)
    | succ m ih =>
      intro hm
      obtain ⟨h0, hmem⟩ := ih (by omega)
      obtain ⟨i, rfl⟩ : ∃ i : Fin d, (i : ℕ) = m := ⟨⟨m, by omega⟩, rfl⟩
      have hval := agreesOnLine_pow t (hc i) ⟨stair x.1 y.1 i, h0⟩ (x.1 i)
        (update_stair_self x.1 y.1 i).symm (y.1 i - x.1 i).val
      rw [ZMod.natCast_zmod_val, add_sub_cancel, ← stair_succ] at hval
      refine ⟨?_, ?_⟩
      · rw [← hval]
        exact ((t i ^ (y.1 i - x.1 i).val) ⟨stair x.1 y.1 i, h0⟩).2
      · convert pow_mem_orbitFin t ht hmem i (y.1 i - x.1 i).val using 1
        exact Subtype.ext hval.symm
  obtain ⟨h, hmem⟩ := key d le_rfl
  convert hmem using 1
  exact Subtype.ext (stair_top x.1 y.1).symm

theorem card_pairs_disagree_le (i : Fin d) :
    ((univ : Finset (Punct d k × Punct d k)).filter fun p =>
        ¬ AgreesOnLine t i (stair p.1.1 p.2.1 i)).card ≤
      k ^ (d + 1) * ((univ.filter fun x : Punct d k => shift d k i x ≠ t i x).card + 1) := by
  calc _ ≤ (((univ : Finset (Fin d → ZMod k)).filter fun b => ¬ AgreesOnLine t i b ∧ b i = 0) ×ˢ
        ((univ : Finset (Fin d → ZMod k)) ×ˢ (univ : Finset (ZMod k)))).card := by
        apply card_le_card_of_injOn (fun p : Punct d k × Punct d k =>
          (Function.update (stair p.1.1 p.2.1 i) i 0,
            (fun j => if j ≤ i then p.1.1 j else p.2.1 j), p.2.1 i))
        · intro p hp
          have hp' : ¬ AgreesOnLine t i (stair p.1.1 p.2.1 i) := (mem_filter.1 (mem_coe.1 hp)).2
          exact mem_coe.2 (mem_product.2 ⟨mem_filter.2 ⟨mem_univ _,
            fun h => hp' ((agreesOnLine_update t 0).1 h), by simp⟩,
            mem_product.2 ⟨mem_univ _, mem_univ _⟩⟩)
        · intro p _ q _ hpq
          simp only [Prod.mk.injEq] at hpq
          obtain ⟨hA, hB, hC⟩ := hpq
          have hA' := fun j => congrFun hA j
          have hB' := fun j => congrFun hB j
          refine Prod.ext (Subtype.ext (funext fun j => ?_)) (Subtype.ext (funext fun j => ?_))
          · by_cases hj : j ≤ i
            · simpa [hj] using hB' j
            · have hji : j ≠ i := fun e => hj (le_of_eq e)
              have hlt : ¬ (j : ℕ) < i := fun h => hj (le_of_lt h)
              simpa [Function.update_apply, hji, stair, hlt] using hA' j
          · rcases lt_trichotomy j i with hj | hj | hj
            · have hji : j ≠ i := ne_of_lt hj
              have hlt : (j : ℕ) < i := hj
              simpa [Function.update_apply, hji, stair, hlt] using hA' j
            · subst hj
              exact hC
            · have hj' : ¬ j ≤ i := not_le.mpr hj
              simpa [hj'] using hB' j
    _ ≤ _ := by
        rw [card_product, card_product, card_univ, card_univ, Fintype.card_fun, ZMod.card,
          Fintype.card_fin, pow_succ]
        calc _ ≤ ((univ.filter fun x : Punct d k => shift d k i x ≠ t i x).card + 1) *
              (k ^ d * k) := Nat.mul_le_mul_right _ (card_lines_disagree_le t i)
          _ = _ := by ring

theorem pairs_count :
    Fintype.card (Punct d k) * Fintype.card (Punct d k) ≤
      ∑ x : Punct d k, (orbitFin t ht x).card +
      ∑ i : Fin d, ((univ : Finset (Punct d k × Punct d k)).filter fun p =>
        ¬ AgreesOnLine t i (stair p.1.1 p.2.1 i)).card := by
  have hx : ∀ x : Punct d k, Fintype.card (Punct d k) ≤ (orbitFin t ht x).card +
      ∑ i : Fin d,
          (univ.filter fun y : Punct d k => ¬ AgreesOnLine t i (stair x.1 y.1 i)).card := by
    intro x
    calc Fintype.card (Punct d k) = (univ : Finset (Punct d k)).card := card_univ.symm
      _ ≤ (orbitFin t ht x ∪ univ.biUnion fun i : Fin d =>
            univ.filter fun y : Punct d k => ¬ AgreesOnLine t i (stair x.1 y.1 i)).card := by
          apply card_le_card
          intro y _
          by_cases hcl : ∀ i, AgreesOnLine t i (stair x.1 y.1 i)
          · exact mem_union_left _ (stair_mem_orbit t ht x y hcl)
          · push Not at hcl
            obtain ⟨i, hi⟩ := hcl
            exact mem_union_right _ (mem_biUnion.2 ⟨i, mem_univ _, mem_filter.2 ⟨mem_univ _, hi⟩⟩)
      _ ≤ _ := (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)
  calc Fintype.card (Punct d k) * Fintype.card (Punct d k)
      = ∑ _x : Punct d k, Fintype.card (Punct d k) := by rw [sum_const, card_univ, smul_eq_mul]
    _ ≤ ∑ x : Punct d k, ((orbitFin t ht x).card + ∑ i : Fin d,
          (univ.filter fun y : Punct d k => ¬ AgreesOnLine t i (stair x.1 y.1 i)).card) :=
        sum_le_sum fun x _ => hx x
    _ = _ := by
        rw [sum_add_distrib, sum_comm]
        congr 1
        refine sum_congr rfl fun i _ => ?_
        rw [card_filter_prod]

end Stair

theorem two_mul_le_of_dvd_of_lt {a b : ℕ} (h : a ∣ b) (hab : a < b) : 2 * a ≤ b := by
  obtain ⟨c, rfl⟩ := h
  rcases c with _ | _ | c
  · simp at hab
  · simp at hab
  · nlinarith

theorem lower_arith {k d E M A B N : ℕ} (hk : 2 ≤ k) (hE1 : 1 ≤ E)
    (hA : A = k * B) (hA4 : 4 ≤ A) (hN : N + 1 = A) (hlt : 8 * (d + 1) * E < B)
    (hNN : N * N ≤ N * M + k * A * (E + d)) :
    A < 2 * M ∧ k * (E + d) < M := by
  have h1 : 6 * (k * (E + d)) + 1 ≤ A := by
    have h2 : k * (8 * (d + 1) * E + 1) ≤ k * B := Nat.mul_le_mul_left k hlt
    have h3 : k * d ≤ k * d * E := Nat.le_mul_of_pos_right _ hE1
    nlinarith [Nat.zero_le (k * E), Nat.zero_le (k * d)]
  have h5 : 6 * (k * A * (E + d)) ≤ N * A := by
    have : 6 * (k * (E + d)) ≤ N := by omega
    calc 6 * (k * A * (E + d)) = 6 * (k * (E + d)) * A := by ring
      _ ≤ N * A := Nat.mul_le_mul_right A this
  have h4 : N * (6 * N) ≤ N * (6 * M + A) := by nlinarith [hNN, h5]
  have hNpos : 0 < N := by omega
  have h6 : 6 * N ≤ 6 * M + A := Nat.le_of_mul_le_mul_left h4 hNpos
  generalize k * (E + d) = Q at h1 ⊢
  constructor <;> omega

theorem lower_bound (hd : 2 ≤ d) (t : Fin d → Equiv.Perm (Punct d k)) (ht : PairwiseCommuting t) :
    k ^ (d - 1) ≤ 8 * (d + 1) * changeCount (shift d k) t := by
  have hk : 2 ≤ k := (Fact.out : 1 < k)
  set E := changeCount (shift d k) t with hEdef
  have hE : E = ∑ i, (univ.filter fun x : Punct d k => shift d k i x ≠ t i x).card :=
    changeCount_eq_sum _ _
  have hEi : ∀ i, (univ.filter fun x : Punct d k => shift d k i x ≠ t i x).card ≤ E := fun i => by
    rw [hE]
    exact single_le_sum
      (f := fun i => (univ.filter fun x : Punct d k => shift d k i x ≠ t i x).card)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hE1 : 1 ≤ E := by
    by_contra h0
    have hall : ∀ i x, shift d k i x = t i x := by
      intro i x
      by_contra hne
      have h1 : 0 < (univ.filter fun x : Punct d k => shift d k i x ≠ t i x).card :=
        card_pos.2 ⟨x, mem_filter.2 ⟨mem_univ _, hne⟩⟩
      have := hEi i
      omega
    obtain ⟨i0, i1, h01⟩ : ∃ i0 i1 : Fin d, i0 ≠ i1 :=
      ⟨⟨0, by omega⟩, ⟨1, by omega⟩, Fin.ne_of_val_ne (by simp)⟩
    have hc := ht i0 i1
    rw [← Equiv.ext (hall i0), ← Equiv.ext (hall i1)] at hc
    have hx : (-uvec i0 : Fin d → ZMod k) ≠ 0 := neg_ne_zero.mpr (uvec_ne_zero i0)
    have h := congrArg (fun σ : Equiv.Perm (Punct d k) => (σ ⟨-uvec i0, hx⟩).1) hc
    simp only [Equiv.Perm.mul_apply, shift_val] at h
    exact (skipShift_comm_iff h01 _).2 (Or.inl rfl) h
  by_contra hlt
  push Not at hlt
  have hN : Fintype.card (Punct d k) + 1 = k ^ d := by
    rw [Fintype.card_subtype, filter_ne', card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have : 1 ≤ k ^ d := Nat.one_le_pow _ _ (by omega)
    omega
  have hA : k ^ d = k * k ^ (d - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hA4 : 4 ≤ k ^ d := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ k ^ 2 := Nat.pow_le_pow_left hk 2
      _ ≤ k ^ d := Nat.pow_le_pow_right (by omega) hd
  have hne : (univ : Finset (Punct d k)).Nonempty :=
    ⟨⟨uvec ⟨0, by omega⟩, uvec_ne_zero _⟩, mem_univ _⟩
  obtain ⟨x0, -, hx0⟩ := exists_max_image univ (fun x : Punct d k => (orbitFin t ht x).card) hne
  set M := (orbitFin t ht x0).card with hMdef
  have hNN : Fintype.card (Punct d k) * Fintype.card (Punct d k) ≤
      Fintype.card (Punct d k) * M + k * k ^ d * (E + d) := by
    refine (pairs_count t ht).trans (Nat.add_le_add ?_ ?_)
    · calc ∑ x : Punct d k, (orbitFin t ht x).card ≤ ∑ _x : Punct d k, M :=
            sum_le_sum fun x _ => hx0 x (mem_univ x)
        _ = Fintype.card (Punct d k) * M := by rw [sum_const, card_univ, smul_eq_mul]
    · calc _ ≤ ∑ i : Fin d,
            k ^ (d + 1) * ((univ.filter fun x : Punct d k => shift d k i x ≠ t i x).card + 1) :=
            sum_le_sum fun i _ => card_pairs_disagree_le t i
        _ = k * k ^ d * (E + d) := by
            rw [← mul_sum, sum_add_distrib, ← hE, sum_const, card_univ, Fintype.card_fin,
              smul_eq_mul, mul_one, pow_succ, mul_comm (k ^ d) k]
  obtain ⟨hM2, hMlt⟩ := lower_arith hk hE1 hA hA4 hN hlt hNN
  have hfix : ∀ i, (t i ^ k) x0 = x0 := by
    intro i
    have hlt' : (univ.filter fun x : Punct d k => ¬ AgreesOnLine t i x.1).card < M := by
      calc _ ≤ k * ((univ.filter fun x : Punct d k => shift d k i x ≠ t i x).card + 1) :=
            card_points_disagree_le t i
        _ ≤ k * (E + d) := Nat.mul_le_mul_left k (by have := hEi i; omega)
        _ < M := hMlt
    obtain ⟨xi, hxi, hxi'⟩ : ∃ xi ∈ orbitFin t ht x0, AgreesOnLine t i xi.1 := by
      by_contra hno
      push Not at hno
      refine absurd hlt' (not_lt.mpr (card_le_card fun y hy => ?_))
      exact mem_filter.2 ⟨mem_univ _, hno y hy⟩
    have hx0i : x0 ∈ orbitFin t ht xi := by
      rw [orbitFin_eq_of_mem t ht hxi]
      exact self_mem_orbitFin t ht x0
    obtain ⟨m, hm⟩ := (mem_orbitFin t ht).1 hx0i
    rw [← hm, zAct_pow_comm, agreesOnLine_pow_k t hxi']
  have hdvd : M ∣ k ^ d := card_orbitFin_dvd t ht k x0 hfix
  have hMN : M ≤ Fintype.card (Punct d k) := card_le_univ _
  have := two_mul_le_of_dvd_of_lt hdvd (by omega)
  omega

theorem stability_lower : ∀ d k : ℕ, 2 ≤ d → 2 ≤ k →
    ∃ s : Fin d → Equiv.Perm {x : Fin d → ZMod k // x ≠ 0},
      (∀ i x, (s i x).1 = skipShift i x.1) ∧
      defectCount s = 3 * d.choose 2 ∧
      ∀ t : Fin d → Equiv.Perm {x : Fin d → ZMod k // x ≠ 0}, PairwiseCommuting t →
        k ^ (d - 1) ≤ 8 * (d + 1) * changeCount s t := by
  intro d k hd hk
  have : Fact (1 < k) := ⟨hk⟩
  have : NeZero k := ⟨by omega⟩
  exact ⟨shift d k, fun i x => rfl, defect_shift, fun t ht => lower_bound hd t ht⟩

end B0041
