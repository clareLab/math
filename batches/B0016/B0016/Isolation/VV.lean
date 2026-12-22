module

public import B0016.Defs.Isolate
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace B0016

open Finset

def dotB {n : ℕ} (c x : Fin n → Bool) : Bool := ∑ i, (c i && x i)

def SatisfiesLin {n k : ℕ} (c : Fin k → Fin n → Bool) (b : Fin k → Bool) (x : Fin n → Bool) :
    Prop :=
  ∀ j, dotB (c j) x = b j

instance {n k : ℕ} (c : Fin k → Fin n → Bool) (b : Fin k → Bool) (x : Fin n → Bool) :
    Decidable (SatisfiesLin c b x) :=
  inferInstanceAs (Decidable (∀ j, dotB (c j) x = b j))

abbrev LinSystem (n k : ℕ) : Type := (Fin k → Fin n → Bool) × (Fin k → Bool)

theorem bool_add_and (u v w : Bool) : ((u + v) && w) = ((u && w) + (v && w)) := by
  cases u <;> cases v <;> cases w <;> rfl

theorem bool_and_add (u v w : Bool) : (u && (v + w)) = ((u && v) + (u && w)) := by
  cases u <;> cases v <;> cases w <;> rfl

theorem dotB_add_left {n : ℕ} (c e x : Fin n → Bool) :
    dotB (c + e) x = dotB c x + dotB e x := by
  unfold dotB
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => bool_add_and (c i) (e i) (x i)

theorem dotB_add_right {n : ℕ} (c x y : Fin n → Bool) :
    dotB c (x + y) = dotB c x + dotB c y := by
  unfold dotB
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => bool_and_add (c i) (x i) (y i)

theorem dotB_ind {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    dotB (fun j => decide (j = i)) x = x i := by
  unfold dotB
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj, Bool.zero_eq_false]) (by simp)]
  simp

def flipEquiv {n : ℕ} (e : Fin n → Bool) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun c := c + e
  invFun c := c + e
  left_inv c := by
    funext j
    show c j + e j + e j = c j
    rw [add_assoc, BooleanRing.add_self, add_zero]
  right_inv c := by
    funext j
    show c j + e j + e j = c j
    rw [add_assoc, BooleanRing.add_self, add_zero]

theorem card_dotB_false {n : ℕ} (z : Fin n → Bool) (i : Fin n) (hi : z i = true) :
    2 * #(univ.filter fun c : Fin n → Bool => dotB c z = false) = 2 ^ n := by
  have hflip : ∀ c : Fin n → Bool, dotB (c + fun j => decide (j = i)) z = !dotB c z := by
    intro c
    rw [dotB_add_left, dotB_ind, hi]
    cases dotB c z <;> rfl
  have hmap : (univ.filter fun c : Fin n → Bool => ¬ dotB c z = false) =
      (univ.filter fun c : Fin n → Bool => dotB c z = false).map
        (flipEquiv fun j => decide (j = i)).toEmbedding := by
    ext c
    rw [mem_map_equiv]
    simp only [mem_filter, mem_univ, true_and]
    show ¬ dotB c z = false ↔ dotB (c + fun j => decide (j = i)) z = false
    rw [hflip]
    cases dotB c z <;> simp
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n → Bool)))
    (fun c : Fin n → Bool => dotB c z = false)
  rw [hmap, card_map, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
  omega

theorem card_row_one {n : ℕ} (x : Fin n → Bool) :
    #(univ.filter fun r : (Fin n → Bool) × Bool => dotB r.1 x = r.2) = 2 ^ n := by
  rw [card_filter, Fintype.sum_prod_type]
  have h : ∀ c : Fin n → Bool, (∑ b : Bool, if dotB c x = b then 1 else 0) = 1 := by
    intro c
    rw [Fintype.sum_bool]
    cases dotB c x <;> rfl
  simp only [h, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    smul_eq_mul, mul_one]

theorem card_row_two {n : ℕ} (x y : Fin n → Bool) (hxy : x ≠ y) :
    2 * #(univ.filter fun r : (Fin n → Bool) × Bool => dotB r.1 x = r.2 ∧ dotB r.1 y = r.2) =
      2 ^ n := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hxy
  have hzr : (x + y) i = true := by
    show x i + y i = true
    revert hi
    cases x i <;> cases y i <;> decide
  rw [← card_dotB_false (x + y) i hzr]
  congr 1
  rw [card_filter, card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_bool, dotB_add_right]
  cases dotB c x <;> cases dotB c y <;> rfl

theorem card_rowwise {n k : ℕ} (P : (Fin n → Bool) × Bool → Prop) [DecidablePred P]
    (Q : LinSystem n k → Prop) [DecidablePred Q] (hQ : ∀ ω, Q ω ↔ ∀ j, P (ω.1 j, ω.2 j)) :
    #(univ.filter Q) = #(univ.filter P) ^ k := by
  have hmap : univ.filter Q = (Fintype.piFinset fun _ : Fin k => univ.filter P).map
      (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => Fin n → Bool)
        (fun _ => Bool)).toEmbedding := by
    ext ω
    rw [mem_map_equiv, mem_filter, Fintype.mem_piFinset, hQ]
    simp
  rw [hmap, card_map, Fintype.card_piFinset_const]

theorem card_linSystem (n k : ℕ) : Fintype.card (LinSystem n k) = (2 * 2 ^ n) ^ k := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, Fintype.card_fin, mul_pow, mul_comm]

theorem card_satisfiesLin {n k : ℕ} (x : Fin n → Bool) :
    #(univ.filter fun ω : LinSystem n k => SatisfiesLin ω.1 ω.2 x) * 2 ^ k = (2 * 2 ^ n) ^ k := by
  rw [card_rowwise (fun r : (Fin n → Bool) × Bool => dotB r.1 x = r.2)
    (fun ω : LinSystem n k => SatisfiesLin ω.1 ω.2 x) (fun ω => Iff.rfl),
    card_row_one, ← mul_pow, mul_comm]

theorem card_satisfiesLin_pair {n k : ℕ} (x y : Fin n → Bool) (hxy : x ≠ y) :
    #(univ.filter fun ω : LinSystem n k => SatisfiesLin ω.1 ω.2 x ∧ SatisfiesLin ω.1 ω.2 y) *
      4 ^ k =
      (2 * 2 ^ n) ^ k := by
  rw [card_rowwise (fun r : (Fin n → Bool) × Bool => dotB r.1 x = r.2 ∧ dotB r.1 y = r.2)
    (fun ω : LinSystem n k => SatisfiesLin ω.1 ω.2 x ∧ SatisfiesLin ω.1 ω.2 y)
    (fun ω => by simp only [SatisfiesLin, forall_and]), ← mul_pow, ← card_row_two x y hxy]
  ring

theorem card_filter_eq_one_iff {α : Type*} (S : Finset α) (p : α → Prop) [DecidablePred p] :
    #(S.filter p) = 1 ↔ ∃ x ∈ S, p x ∧ ∀ y ∈ S, p y → y = x := by
  rw [card_eq_one]
  constructor
  · rintro ⟨a, ha⟩
    have hmem : a ∈ S.filter p := by
      rw [ha]
      exact mem_singleton_self a
    refine ⟨a, (mem_filter.1 hmem).1, (mem_filter.1 hmem).2, fun y hy hpy => ?_⟩
    have hy' : y ∈ S.filter p := mem_filter.2 ⟨hy, hpy⟩
    rw [ha] at hy'
    exact mem_singleton.1 hy'
  · rintro ⟨a, ha, hpa, huniq⟩
    refine ⟨a, ?_⟩
    ext y
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hy, hpy⟩
      exact huniq y hy hpy
    · rintro rfl
      exact ⟨ha, hpa⟩

theorem le_one_add_offDiag (m : ℕ) : m ≤ (if m = 1 then 1 else 0) + (m * m - m) := by
  rcases Nat.lt_or_ge m 2 with h | h
  · obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · simp
    · simp
  · have h2 : 2 * m ≤ m * m := Nat.mul_le_mul_right m h
    have h1 : m ≠ 1 := by omega
    simp only [h1, ↓reduceIte, zero_add]
    generalize m * m = t at *
    omega

theorem sum_card_satisfiesLin {n k : ℕ} (S : Finset (Fin n → Bool)) :
    (∑ ω : LinSystem n k, #(S.filter (SatisfiesLin ω.1 ω.2))) * 2 ^ k = #S * (2 * 2 ^ n) ^ k := by
  have h : (∑ ω : LinSystem n k, #(S.filter (SatisfiesLin ω.1 ω.2))) =
      ∑ x ∈ S, #(univ.filter fun ω : LinSystem n k => SatisfiesLin ω.1 ω.2 x) := by
    simp only [card_filter]
    exact Finset.sum_comm
  rw [h, sum_mul, sum_congr rfl fun x _ => card_satisfiesLin x, sum_const, smul_eq_mul]

theorem sum_card_satisfiesLin_pairs {n k : ℕ} (S : Finset (Fin n → Bool)) :
    (∑ ω : LinSystem n k, #(S.filter (SatisfiesLin ω.1 ω.2)).offDiag) * 4 ^ k =
      #S.offDiag * (2 * 2 ^ n) ^ k := by
  have hset : ∀ ω : LinSystem n k, (S.filter (SatisfiesLin ω.1 ω.2)).offDiag =
      S.offDiag.filter (fun p => SatisfiesLin ω.1 ω.2 p.1 ∧ SatisfiesLin ω.1 ω.2 p.2) := by
    intro ω
    ext ⟨a, b⟩
    simp only [mem_offDiag, mem_filter]
    tauto
  have h : (∑ ω : LinSystem n k, #(S.filter (SatisfiesLin ω.1 ω.2)).offDiag) =
      ∑ p ∈ S.offDiag,
        #(univ.filter fun ω : LinSystem n k =>
          SatisfiesLin ω.1 ω.2 p.1 ∧ SatisfiesLin ω.1 ω.2 p.2) := by
    simp only [hset, card_filter]
    exact Finset.sum_comm
  rw [h, sum_mul,
    sum_congr rfl fun p hp => card_satisfiesLin_pair p.1 p.2 (mem_offDiag.1 hp).2.2,
    sum_const, smul_eq_mul]

theorem card_isolating {n k : ℕ} (S : Finset (Fin n → Bool)) (hs : 1 ≤ #S)
    (hlo : 2 * #S ≤ 2 ^ k) (hhi : 2 ^ k < 4 * #S) :
    Fintype.card (LinSystem n k) ≤
      8 * #(univ.filter fun ω : LinSystem n k => #(S.filter (SatisfiesLin ω.1 ω.2)) = 1) := by
  rw [card_linSystem]
  have hpt : ∑ ω : LinSystem n k, #(S.filter (SatisfiesLin ω.1 ω.2)) ≤
      #(univ.filter fun ω : LinSystem n k => #(S.filter (SatisfiesLin ω.1 ω.2)) = 1) +
        ∑ ω : LinSystem n k, #(S.filter (SatisfiesLin ω.1 ω.2)).offDiag := by
    rw [card_filter (fun ω : LinSystem n k => #(S.filter (SatisfiesLin ω.1 ω.2)) = 1),
      ← sum_add_distrib]
    refine sum_le_sum fun ω _ => ?_
    rw [offDiag_card]
    exact le_one_add_offDiag _
  have hX := sum_card_satisfiesLin (k := k) S
  have hY := sum_card_satisfiesLin_pairs (k := k) S
  rw [offDiag_card] at hY
  generalize ∑ ω : LinSystem n k, #(S.filter (SatisfiesLin ω.1 ω.2)) = X at hpt hX
  generalize ∑ ω : LinSystem n k, #(S.filter (SatisfiesLin ω.1 ω.2)).offDiag = Y at hpt hY
  generalize #(univ.filter fun ω : LinSystem n k => #(S.filter (SatisfiesLin ω.1 ω.2)) = 1) = U
    at hpt ⊢
  generalize (2 * 2 ^ n) ^ k = T at hX hY ⊢
  have h4 : (4 : ℕ) ^ k = 2 ^ k * 2 ^ k := by
    rw [← mul_pow]
    norm_num
  rw [h4] at hY
  generalize 2 ^ k = q at hlo hhi hX hY
  generalize #S = s at hs hlo hhi hX hY
  have hss : s ≤ s * s := Nat.le_mul_of_pos_left s hs
  have hY' : Y * (q * q) + s * T = s * s * T := by
    rw [hY, ← Nat.add_mul, Nat.sub_add_cancel hss]
  have hq : 0 < q * q := by
    have : 0 < q := by omega
    positivity
  have key : q * q + 8 * (s * s) ≤ 6 * (s * q) := by nlinarith
  have keyT : (q * q + 8 * (s * s)) * T ≤ 6 * (s * q) * T := Nat.mul_le_mul_right T key
  have hpq : X * (q * q) ≤ U * (q * q) + Y * (q * q) := by
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ hpt
  have hXq : X * (q * q) = s * T * q := by
    rw [← mul_assoc, hX]
  apply Nat.le_of_mul_le_mul_right _ hq
  nlinarith

theorem prob_isolating {n k : ℕ} (S : Finset (Fin n → Bool)) (hs : 1 ≤ #S)
    (hlo : 2 * #S ≤ 2 ^ k) (hhi : 2 ^ k < 4 * #S) :
    (1 : ℝ) / 8 ≤
      (#(univ.filter fun ω : LinSystem n k => #(S.filter (SatisfiesLin ω.1 ω.2)) = 1) : ℝ) /
        Fintype.card (LinSystem n k) := by
  have h := card_isolating S hs hlo hhi
  have hpos : (0 : ℝ) < Fintype.card (LinSystem n k) := by
    rw [card_linSystem]
    positivity
  rw [le_div_iff₀ hpos]
  have h' : (Fintype.card (LinSystem n k) : ℝ) ≤
      8 * (#(univ.filter fun ω : LinSystem n k => #(S.filter (SatisfiesLin ω.1 ω.2)) = 1) : ℝ) := by
    exact_mod_cast h
  linarith

theorem exists_level {s n : ℕ} (hs : 1 ≤ s) (hsn : s ≤ 2 ^ n) :
    ∃ k, 1 ≤ k ∧ k ≤ n + 1 ∧ 2 * s ≤ 2 ^ k ∧ 2 ^ k < 4 * s := by
  have hex : ∃ k, 2 * s ≤ 2 ^ k := ⟨n + 1, by rw [pow_succ]; omega⟩
  have hspec := Nat.find_spec hex
  have hmin := Nat.find_min' hex (show 2 * s ≤ 2 ^ (n + 1) by rw [pow_succ]; omega)
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := by
    rcases h : Nat.find hex with _ | m
    · rw [h] at hspec
      simp at hspec
      omega
    · exact ⟨m, rfl⟩
  have hlt := Nat.find_min hex (show m < Nat.find hex by omega)
  refine ⟨Nat.find hex, by omega, hmin, hspec, ?_⟩
  rw [hm, pow_succ]
  omega

end B0016
