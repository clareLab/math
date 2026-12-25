module

public import B0113.BatchedMap
public import B0113.Assignment
public import B0113.Nonadaptive
public import B0113.TwoBatch

@[expose] public section

namespace B0113

open Finset

theorem feasible_one_zero (r : ℕ) : Feasible 1 0 r (2 * r + 1) := by
  have hV : (univ : Finset (Fin (2 * r + 1))).card = 2 * (0 + r) + 1 := by simp
  refine ⟨majority univ (0 + r), ⟨univ, by simp, fun x y hxy => ?_⟩, majority_robust hV⟩
  rw [show x = y from funext fun i => hxy i (mem_univ i)]

theorem many_batch_of_le {h r t : ℕ} (ht : 1 ≤ t) (hh : h ≤ (2 ^ 27 + 2 ^ 20) * t) :
    ∃ N, N ≤ (h + 2 * r + 1) * 2 ^ ((2 ^ 27 + 2 ^ 20) * t) ∧
      Feasible ((h + t - 1) / t + 1) h r N := by
  rcases Nat.eq_zero_or_pos h with rfl | hpos
  · refine ⟨2 * r + 1, ?_, ?_⟩
    · have : 1 ≤ 2 ^ ((2 ^ 27 + 2 ^ 20) * t) := Nat.one_le_two_pow
      nlinarith
    · rw [show (0 + t - 1) / t = 0 from Nat.div_eq_of_lt (by omega)]
      exact feasible_one_zero r
  · refine ⟨h + 2 ^ h * (2 * r + 1), ?_, ?_⟩
    · have h1 : h ≤ 2 ^ h * h := Nat.le_mul_of_pos_left h (by positivity)
      have h2 : 2 ^ h ≤ 2 ^ ((2 ^ 27 + 2 ^ 20) * t) := Nat.pow_le_pow_right (by norm_num) hh
      calc h + 2 ^ h * (2 * r + 1) ≤ 2 ^ h * (h + 2 * r + 1) := by nlinarith
        _ ≤ 2 ^ ((2 ^ 27 + 2 ^ 20) * t) * (h + 2 * r + 1) := Nat.mul_le_mul_right _ h2
        _ = (h + 2 * r + 1) * 2 ^ ((2 ^ 27 + 2 ^ 20) * t) := mul_comm _ _
    · obtain ⟨f, hf, hrob⟩ := two_batch_exists (Ω := Fin (h + 2 ^ h * (2 * r + 1))) (h := h)
        (r := r) (by rw [Fintype.card_fin])
      refine ⟨f, batched_mono ?_ hf, hrob⟩
      rw [Nat.add_sub_cancel, Nat.le_div_iff_mul_le (by omega)]
      omega

theorem card_address (B E : ℕ) : Fintype.card (Address B E) = 2 ^ (B + 2 * E) := by
  simp only [Address, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    Fintype.card_bool]
  ring

theorem mul_le_two_pow {t : ℕ} (ht : 64 ≤ t) : 268435456 * t ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]
    omega

theorem card_cells_add_one_le {m B E t : ℕ} (hm : m + 1 ≤ 2 ^ t) :
    Fintype.card (Fin m × Address B E) + 1 ≤ 2 ^ (t + (B + 2 * E)) := by
  rw [Fintype.card_prod, Fintype.card_fin, card_address, pow_add 2 t (B + 2 * E)]
  have h1 : 1 ≤ 2 ^ (B + 2 * E) := Nat.one_le_two_pow
  calc m * 2 ^ (B + 2 * E) + 1 ≤ m * 2 ^ (B + 2 * E) + 2 ^ (B + 2 * E) := by omega
    _ = (m + 1) * 2 ^ (B + 2 * E) := by ring
    _ ≤ 2 ^ t * 2 ^ (B + 2 * E) := Nat.mul_le_mul_right _ hm

theorem many_batch_upper {h r t : ℕ} (ht : 64 + Nat.clog 2 (h + 2 * r + 2) ≤ t) :
    ∃ N, N ≤ (h + 2 * r + 1) * 2 ^ ((2 ^ 27 + 2 ^ 20) * t) ∧
      Feasible ((h + t - 1) / t + 1) h r N := by
  have ht64 : 64 ≤ t := le_trans (Nat.le_add_right _ _) ht
  rcases Nat.eq_zero_or_pos h with rfl | hpos
  · exact many_batch_of_le (by omega) (Nat.zero_le _)
  have hT : 2 ^ 64 * (h + 2 * r + 2) ≤ 2 ^ t := by
    have h1 : h + 2 * r + 2 ≤ 2 ^ Nat.clog 2 (h + 2 * r + 2) := Nat.le_pow_clog (by norm_num) _
    calc 2 ^ 64 * (h + 2 * r + 2) ≤ 2 ^ 64 * 2 ^ Nat.clog 2 (h + 2 * r + 2) :=
          Nat.mul_le_mul_left _ h1
      _ = 2 ^ (64 + Nat.clog 2 (h + 2 * r + 2)) := by rw [pow_add]
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht
  have hqT : h + (2 * r + 1) + 1 ≤ 2 ^ t := by
    have : h + 2 * r + 2 ≤ 2 ^ 64 * (h + 2 * r + 2) :=
      Nat.le_mul_of_pos_left _ (by norm_num)
    omega
  have h28 := mul_le_two_pow ht64
  have h26 : (2 : ℕ) ^ 26 = 67108864 := by norm_num
  have hLT : t + (2 ^ 20 * t + 2 * (2 ^ 26 * t)) ≤ 2 ^ t := by
    have e : t + (2 ^ 20 * t + 2 * (2 ^ 26 * t)) = (1 + 2 ^ 20 + 2 ^ 27) * t := by ring
    rw [e]
    exact le_trans (Nat.mul_le_mul_right _ (by norm_num)) h28
  have hqL : 1 ≤ (h + (2 * r + 1)) * (t + (2 ^ 20 * t + 2 * (2 ^ 26 * t))) :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hK2 : (h + (2 * r + 1)) * (t + (2 ^ 20 * t + 2 * (2 ^ 26 * t))) ≤ 2 ^ (2 * t) := by
    calc _ ≤ 2 ^ t * 2 ^ t := Nat.mul_le_mul (by omega) hLT
      _ = 2 ^ (2 * t) := by rw [← pow_add, two_mul]
  have hK4 : 2 * ((h + (2 * r + 1)) * (t + (2 ^ 20 * t + 2 * (2 ^ 26 * t)))) ≤ 2 ^ (4 * t) := by
    have h2 : 2 ≤ 2 ^ (2 * t) :=
      le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 1 ≤ 2 * t by omega))
    calc _ ≤ 2 ^ (2 * t) * 2 ^ (2 * t) := Nat.mul_le_mul h2 hK2
      _ = 2 ^ (4 * t) := by rw [← pow_add]; congr 1; omega
  have hKL : ∀ c, c ≤ 3 → c * (h + (2 * r + 1)) * (t + (2 ^ 20 * t + 2 * (2 ^ 26 * t))) <
      4 * t * ((h + (2 * r + 1)) * (t + (2 ^ 20 * t + 2 * (2 ^ 26 * t)))) := by
    intro c hc
    rw [mul_assoc]
    have hM := hqL
    generalize (h + (2 * r + 1)) * (t + (2 ^ 20 * t + 2 * (2 ^ 26 * t))) = M at hM ⊢
    have h4 : 4 * M ≤ 4 * t * M := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hdm := Nat.div_add_mod (h + t - 1) t
  have hml := Nat.mod_lt (h + t - 1) (show t > 0 by omega)
  generalize hs : (h + t - 1) / t = s at hdm ⊢
  have hsle : h ≤ t * s := by
    generalize t * s = u at hdm ⊢
    generalize (h + t - 1) % t = m at hdm hml
    omega
  have hslt : t * s < h + t := by
    generalize t * s = u at hdm ⊢
    generalize (h + t - 1) % t = m at hdm hml
    omega
  have hs1 : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · rw [h0, mul_zero] at hsle
      omega
    · exact h0
  have hsT : s ≤ 2 * 2 ^ t := by
    have : s ≤ t * s := Nat.le_mul_of_pos_left s (by omega)
    omega
  have h3t : 2 * t + 4 ≤ 2 ^ t := by omega
  have hE3 : 3 * t + 5 ≤ 2 ^ 26 * t := by rw [h26]; omega
  have hgr : (2 * t + 4) * s * (4 * (h + (2 * r + 1))) + 16 * (h + (2 * r + 1)) ≤
      2 ^ (2 ^ 26 * t) := by
    calc (2 * t + 4) * s * (4 * (h + (2 * r + 1))) + 16 * (h + (2 * r + 1)) ≤
          2 ^ t * (2 * 2 ^ t) * (4 * 2 ^ t) + 16 * 2 ^ t := by gcongr <;> omega
      _ = 2 ^ (3 * t) * 8 + 2 ^ t * 16 := by ring
      _ ≤ 2 ^ (3 * t) * 8 + 2 ^ (3 * t) * 16 :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _
            (Nat.pow_le_pow_right (by norm_num) (by omega))) _
      _ = 2 ^ (3 * t) * 24 := by ring
      _ ≤ 2 ^ (3 * t) * 2 ^ 5 := Nat.mul_le_mul_left _ (by norm_num)
      _ = 2 ^ (3 * t + 5) := by rw [pow_add]
      _ ≤ 2 ^ (2 ^ 26 * t) := Nat.pow_le_pow_right (by norm_num) hE3
  have hEv : 3 * (2 * r + 1) * h * (h + (2 * r + 1)) * 2 ^ (15 * t) ≤ 2 ^ (2 ^ 26 * t) := by
    calc 3 * (2 * r + 1) * h * (h + (2 * r + 1)) * 2 ^ (15 * t) ≤
          2 ^ 2 * 2 ^ t * 2 ^ t * 2 ^ t * 2 ^ (15 * t) := by
          gcongr <;> omega
      _ = 2 ^ (18 * t + 2) := by ring
      _ ≤ 2 ^ (2 ^ 26 * t) := Nat.pow_le_pow_right (by norm_num) (by rw [h26]; omega)
  obtain ⟨Λ, hΛ⟩ := exists_signatureSeparation (h := h) (w := 2 * r + 1) (t := t)
    (E := 2 ^ 26 * t) (by omega) (by omega) le_rfl
  obtain ⟨σg, hσg⟩ := exists_queryHash (t := t) (B := 2 ^ 20 * t) Λ (s := s)
    (q := h + (2 * r + 1)) (K := (h + (2 * r + 1)) * (t + (2 ^ 20 * t + 2 * (2 ^ 26 * t))))
    (L := t + (2 ^ 20 * t + 2 * (2 ^ 26 * t))) (by omega) hsle hslt hqL hK2 hgr
    (card_cells_add_one_le (by omega)) (hKL 2 (by norm_num))
  obtain ⟨σv, hσv⟩ := exists_majorityHash (t := t) (B := 2 ^ 20 * t) (w := 2 * r + 1) Λ σg
    (q := h + (2 * r + 1)) (K := (h + (2 * r + 1)) * (t + (2 ^ 20 * t + 2 * (2 ^ 26 * t))))
    (L := t + (2 ^ 20 * t + 2 * (2 ^ 26 * t))) (by omega) hEv hK4 hσg
    (card_cells_add_one_le (by omega)) (card_cells_add_one_le (by omega)) (hKL 3 le_rfl)
  have hfeas := feasible_of_assignment (P := Address (2 ^ 20 * t) (2 ^ 26 * t)) (r := r) (s := s)
    (b := fun k => t * k) (by simp) (fun a b hab => Nat.mul_le_mul_left t hab) hsle hs1
    (fun ν x => queryAddress t (2 ^ 20 * t) Λ σg ν x)
    (fun j x => majorityAddress (2 ^ 20 * t) Λ σv j x)
    (fun k ν h1 h2 u u' hu => queryAddress_congr Λ σg ν fun m hm =>
      hu m (by rw [batchStart_eq h1 h2] at hm; exact hm))
    (fun S hS => hasAssignment_of_tables Λ σg σv (by omega) le_rfl (by omega) hΛ hσv S hS)
  refine ⟨_, le_of_eq ?_, hfeas⟩
  rw [card_address]
  ring

end B0113
