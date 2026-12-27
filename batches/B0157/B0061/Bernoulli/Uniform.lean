module

public import B0061.Bernoulli.Basic

@[expose] public section

namespace B0061

open Finset B0061.Statements

section CardDeviation

variable {α : Type*} [DecidableEq α]

omit [DecidableEq α] in
theorem bern_eq_sum_powersetCard (p : ℝ) (Ω : Finset α) (φ : Finset α → ℝ) :
    bern p Ω φ = ∑ r ∈ range (Ω.card + 1),
      p ^ r * (1 - p) ^ (Ω.card - r) * ∑ S ∈ Ω.powersetCard r, φ S := by
  unfold bern
  have hmaps : ∀ S ∈ Ω.powerset, S.card ∈ range (Ω.card + 1) := fun S hS =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hS)))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.powersetCard_eq_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [(Finset.mem_powersetCard.mp hS).2]

private theorem abs_le_half_add_sq_div {u c : ℝ} (hc : 0 < c) :
    |u| ≤ c / 2 + u ^ 2 / (2 * c) := by
  rw [div_add_div _ _ two_ne_zero (mul_pos two_pos hc).ne',
    le_div_iff₀ (mul_pos two_pos (mul_pos two_pos hc))]
  nlinarith [sq_nonneg (|u| - c), sq_abs u, abs_nonneg u]

theorem bern_abs_card_sub_ge_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (Ω : Finset α) {c : ℝ}
    (hc : 0 < c) :
    bern p Ω (fun S => if c ≤ |(S.card : ℝ) - p * Ω.card| then 1 else 0) ≤
      p * (1 - p) * Ω.card / c ^ 2 := by
  have hc2 : 0 < c ^ 2 := pow_pos hc 2
  calc bern p Ω (fun S => if c ≤ |(S.card : ℝ) - p * Ω.card| then 1 else 0)
      ≤ bern p Ω (fun S => ((S.card : ℝ) - p * Ω.card) ^ 2 / c ^ 2) := by
        refine bern_mono hp0 hp1 fun S _ => ?_
        split_ifs with h
        · rw [le_div_iff₀ hc2, one_mul]
          calc c ^ 2 ≤ |(S.card : ℝ) - p * Ω.card| ^ 2 := pow_le_pow_left₀ hc.le h 2
            _ = ((S.card : ℝ) - p * Ω.card) ^ 2 := sq_abs _
        · exact div_nonneg (sq_nonneg _) hc2.le
    _ = p * (1 - p) * Ω.card / c ^ 2 := by
        rw [bern_div_const, bern_card_sub_sq]

theorem bern_abs_card_div_sub_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {Ω : Finset α}
    (hΩ : Ω.Nonempty) {c : ℝ} (hc : 0 < c) :
    bern p Ω (fun S => |(S.card : ℝ) / Ω.card - p|) ≤ c / 2 + 1 / (8 * Ω.card * c) := by
  have hn : (0 : ℝ) < Ω.card := Nat.cast_pos.mpr hΩ.card_pos
  have e : ∀ S : Finset α, ((S.card : ℝ) / Ω.card - p) ^ 2 =
      ((S.card : ℝ) - p * Ω.card) ^ 2 / (Ω.card : ℝ) ^ 2 := fun S => by
    rw [← div_pow, sub_div, mul_div_assoc, div_self hn.ne', mul_one]
  have hvar : bern p Ω (fun S => ((S.card : ℝ) / Ω.card - p) ^ 2) = p * (1 - p) / Ω.card := by
    simp only [e]
    rw [bern_div_const, bern_card_sub_sq, pow_two, div_mul_eq_div_div, mul_div_assoc,
      div_self hn.ne', mul_one]
  have hpq : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  calc bern p Ω (fun S => |(S.card : ℝ) / Ω.card - p|)
      ≤ bern p Ω (fun S => c / 2 + ((S.card : ℝ) / Ω.card - p) ^ 2 / (2 * c)) :=
        bern_mono hp0 hp1 fun S _ => abs_le_half_add_sq_div hc
    _ = c / 2 + p * (1 - p) / Ω.card / (2 * c) := by
        rw [bern_add, bern_const, bern_div_const, hvar]
    _ ≤ c / 2 + 1 / 4 / Ω.card / (2 * c) := by
        have h := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hpq hn.le)
          (mul_pos two_pos hc).le
        linarith
    _ = c / 2 + 1 / (8 * Ω.card * c) := by
        rw [div_div, div_div, show (4 : ℝ) * (Ω.card * (2 * c)) = 8 * Ω.card * c by ring]

end CardDeviation

section Uniform

theorem bernoulliAvg_eq_bern {n : ℕ} (a b : ℝ) (f : Finset (Fin n) → Finset (Fin n) → ℝ) :
    bernoulliAvg a b f = bern a univ (fun I => bern b univ (fun J => f I J)) := by
  unfold bernoulliAvg bern
  rw [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  ring

theorem uniformAvg_mul_choose {n p q : ℕ} (hp : p ≤ n) (hq : q ≤ n)
    (φ : Finset (Fin n) → Finset (Fin n) → ℝ) :
    (n.choose p : ℝ) * n.choose q * uniformAvg p q φ =
      ∑ I ∈ powersetCard p univ, ∑ J ∈ powersetCard q univ, φ I J := by
  have hc : (n.choose p : ℝ) * n.choose q ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos hp).ne')
      (Nat.cast_ne_zero.mpr (Nat.choose_pos hq).ne')
  unfold uniformAvg
  rw [mul_comm, div_mul_cancel₀ _ hc]

theorem bernoulliAvg_eq_sum_uniformAvg {n : ℕ} (a b : ℝ)
    (φ : Finset (Fin n) → Finset (Fin n) → ℝ) :
    bernoulliAvg a b φ = ∑ p ∈ range (n + 1), ∑ q ∈ range (n + 1),
      n.choose p * a ^ p * (1 - a) ^ (n - p) * (n.choose q * b ^ q * (1 - b) ^ (n - q)) *
        uniformAvg p q φ := by
  rw [bernoulliAvg_eq_bern, bern_eq_sum_powersetCard]
  simp only [bern_eq_sum_powersetCard b, Finset.card_univ, Fintype.card_fin]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq' : q ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
  rw [← Finset.mul_sum, ← uniformAvg_mul_choose hp' hq']
  ring

private theorem sum_powersetCard_le_succ {n : ℕ} {ψ : Finset (Fin n) → ℝ} (hψ : Monotone ψ)
    (p : ℕ) :
    ((n - p : ℕ) : ℝ) * ∑ I ∈ powersetCard p (univ : Finset (Fin n)), ψ I ≤
      ((p + 1 : ℕ) : ℝ) * ∑ I ∈ powersetCard (p + 1) (univ : Finset (Fin n)), ψ I := by
  have e1 : ((n - p : ℕ) : ℝ) * ∑ I ∈ powersetCard p (univ : Finset (Fin n)), ψ I =
      ∑ z ∈ (powersetCard p (univ : Finset (Fin n))).sigma (fun I => univ \ I), ψ z.1 := by
    rw [Finset.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I hI => ?_
    show ((n - p : ℕ) : ℝ) * ψ I = ∑ _x ∈ univ \ I, ψ I
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset (Finset.subset_univ I),
      Finset.card_univ, Fintype.card_fin, (Finset.mem_powersetCard.mp hI).2]
  have e2 : ∑ z ∈ (powersetCard (p + 1) (univ : Finset (Fin n))).sigma (fun I => I), ψ z.1 =
      ((p + 1 : ℕ) : ℝ) * ∑ I ∈ powersetCard (p + 1) (univ : Finset (Fin n)), ψ I := by
    rw [Finset.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I hI => ?_
    show ∑ _x ∈ I, ψ I = ((p + 1 : ℕ) : ℝ) * ψ I
    rw [Finset.sum_const, nsmul_eq_mul, (Finset.mem_powersetCard.mp hI).2]
  have e3 : ∑ z ∈ (powersetCard p (univ : Finset (Fin n))).sigma (fun I => univ \ I),
        ψ (insert z.2 z.1) =
      ∑ z ∈ (powersetCard (p + 1) (univ : Finset (Fin n))).sigma (fun I => I), ψ z.1 := by
    refine Finset.sum_nbij' (fun z => ⟨insert z.2 z.1, z.2⟩) (fun z => ⟨z.1.erase z.2, z.2⟩)
      ?_ ?_ ?_ ?_ fun z _ => rfl
    · rintro ⟨I, x⟩ hz
      simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff, Finset.mem_univ,
        true_and, Finset.subset_univ] at hz ⊢
      exact ⟨by rw [Finset.card_insert_of_notMem hz.2, hz.1], Finset.mem_insert_self x I⟩
    · rintro ⟨I, x⟩ hz
      simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff, Finset.mem_univ,
        true_and, Finset.subset_univ] at hz ⊢
      exact ⟨by rw [Finset.card_erase_of_mem hz.2, hz.1, Nat.add_sub_cancel],
        Finset.notMem_erase x I⟩
    · rintro ⟨I, x⟩ hz
      simp only [Finset.mem_sigma, Finset.mem_sdiff, Finset.mem_univ, true_and] at hz
      simp only [Finset.erase_insert hz.2]
    · rintro ⟨I, x⟩ hz
      simp only [Finset.mem_sigma] at hz
      simp only [Finset.insert_erase hz.2]
  rw [e1, ← e2, ← e3]
  exact Finset.sum_le_sum fun z _ =>
    hψ (Finset.subset_insert z.2 z.1)

private theorem avg_powersetCard_le_succ {n : ℕ} {ψ : Finset (Fin n) → ℝ} (hψ : Monotone ψ)
    {p : ℕ} (hp : p < n) :
    (∑ I ∈ powersetCard p (univ : Finset (Fin n)), ψ I) / n.choose p ≤
      (∑ I ∈ powersetCard (p + 1) (univ : Finset (Fin n)), ψ I) / n.choose (p + 1) := by
  have hc : (n.choose (p + 1) : ℝ) * ((p : ℝ) + 1) = n.choose p * ((n - p : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n p
  have h0 : (0 : ℝ) < n.choose p := Nat.cast_pos.mpr (Nat.choose_pos hp.le)
  have h1 : (0 : ℝ) < n.choose (p + 1) := Nat.cast_pos.mpr (Nat.choose_pos hp)
  have key := sum_powersetCard_le_succ hψ p
  rw [div_le_div_iff₀ h0 h1]
  have h3 : (∑ I ∈ powersetCard p (univ : Finset (Fin n)), ψ I) * n.choose (p + 1) *
        ((p : ℝ) + 1) ≤
      (∑ I ∈ powersetCard (p + 1) (univ : Finset (Fin n)), ψ I) * n.choose p *
        ((p : ℝ) + 1) := by
    calc (∑ I ∈ powersetCard p (univ : Finset (Fin n)), ψ I) * n.choose (p + 1) *
          ((p : ℝ) + 1)
        = ((n - p : ℕ) : ℝ) * (∑ I ∈ powersetCard p (univ : Finset (Fin n)), ψ I) *
            n.choose p := by
          rw [mul_assoc, hc]
          ring
      _ ≤ ((p + 1 : ℕ) : ℝ) * (∑ I ∈ powersetCard (p + 1) (univ : Finset (Fin n)), ψ I) *
            n.choose p :=
          mul_le_mul_of_nonneg_right key h0.le
      _ = (∑ I ∈ powersetCard (p + 1) (univ : Finset (Fin n)), ψ I) * n.choose p *
            ((p : ℝ) + 1) := by
          push_cast
          ring
  exact le_of_mul_le_mul_right h3 (by positivity)

private theorem uniformAvg_le_succ_left {n : ℕ} {φ : Finset (Fin n) → Finset (Fin n) → ℝ}
    (hφ : ∀ I I' J, I ⊆ I' → φ I J ≤ φ I' J) {p : ℕ} (hp : p < n) (q : ℕ) :
    uniformAvg p q φ ≤ uniformAvg (p + 1) q φ := by
  unfold uniformAvg
  rw [← div_div, ← div_div]
  exact div_le_div_of_nonneg_right
    (avg_powersetCard_le_succ (ψ := fun I => ∑ J ∈ powersetCard q univ, φ I J)
      (fun ⦃I I'⦄ h => Finset.sum_le_sum fun J _ => hφ I I' J h) hp)
    (Nat.cast_nonneg _)

private theorem uniformAvg_swap {n : ℕ} (p q : ℕ) (φ : Finset (Fin n) → Finset (Fin n) → ℝ) :
    uniformAvg p q φ = uniformAvg q p (fun J I => φ I J) := by
  unfold uniformAvg
  rw [Finset.sum_comm, mul_comm]

private theorem uniformAvg_le_succ_right {n : ℕ} {φ : Finset (Fin n) → Finset (Fin n) → ℝ}
    (hφ : ∀ I J J', J ⊆ J' → φ I J ≤ φ I J') (p : ℕ) {q : ℕ} (hq : q < n) :
    uniformAvg p q φ ≤ uniformAvg p (q + 1) φ := by
  rw [uniformAvg_swap p q, uniformAvg_swap p (q + 1)]
  exact uniformAvg_le_succ_left (fun J J' I h => hφ I J J' h) hq p

theorem uniformAvg_mono {n : ℕ} {φ : Finset (Fin n) → Finset (Fin n) → ℝ}
    (hφ : ∀ I I' J J', I ⊆ I' → J ⊆ J' → φ I J ≤ φ I' J') {p p' q q' : ℕ} (hp : p ≤ p')
    (hp' : p' ≤ n) (hq : q ≤ q') (hq' : q' ≤ n) : uniformAvg p q φ ≤ uniformAvg p' q' φ := by
  have hL : ∀ r, p ≤ r → r ≤ n → uniformAvg p q φ ≤ uniformAvg r q φ := by
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ r _ ih =>
      intro hrn
      exact (ih (by omega)).trans (uniformAvg_le_succ_left
        (fun I I' J h => hφ I I' J J h (Finset.Subset.refl J)) (by omega) q)
  have hR : ∀ r, q ≤ r → r ≤ n → uniformAvg p' q φ ≤ uniformAvg p' r φ := by
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ r _ ih =>
      intro hrn
      exact (ih (by omega)).trans (uniformAvg_le_succ_right
        (fun I J J' h => hφ I I J J' (Finset.Subset.refl I) h) p' (by omega))
  exact (hL p' hp hp').trans (hR q' hq hq')

end Uniform

end B0061
