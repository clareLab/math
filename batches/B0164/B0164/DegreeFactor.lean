module

public import B0164.OddDegree

@[expose] public section

namespace B0164

open B0099

universe u

theorem invertibleNilpotentCentralizerDistanceExact :
    Statements.InvertibleNilpotentCentralizerDistanceExact.{u} := by
  intro F _ q r hq hr h
  obtain ⟨G, hG, hG1⟩ := exists_isUnit_and_isUnit_sub_one r hr h
  exact invertible_centralizer_distance F q r hq hr hG hG1

theorem exists_invertible_of_degree (F : Type*) [Field F] (d s : ℕ) (hd : 2 ≤ d) (hs : 1 ≤ s) :
    ∃ (n : ℕ) (A B : Matrix (Fin n) (Fin n) F), minpoly F A = Polynomial.X ^ d ∧ IsUnit B ∧
      (A * B - B * A).rank = 2 * s ∧ ∀ B' : Matrix (Fin n) (Fin n) F, A * B' = B' * A →
        s * (d / 2 * (d / 2 + 1)) ≤ (B - B').rank := by
  have hval : 2 * s * (d / 2) * (d / 2 + 1) / 2 = s * (d / 2 * (d / 2 + 1)) := by
    rw [show 2 * s * (d / 2) * (d / 2 + 1) = 2 * (s * (d / 2 * (d / 2 + 1))) by ring]
    exact Nat.mul_div_cancel_left _ two_pos
  rcases Nat.even_or_odd d with he | ho
  · obtain ⟨A, B, hA, hB, hAB, ⟨-, hlow⟩, -⟩ := invertible_centralizer_distance F (d / 2)
      (2 * s) (by omega) (by omega) (isUnit_companionSum₂ s) (isUnit_companionSum₂_sub_one s)
    refine ⟨_, A, B, ?_, hB, hAB, fun B' hB' => ?_⟩
    · rw [hA]
      rcases he with ⟨t, ht⟩
      congr 1
      omega
    · rw [← hval]
      exact hlow ⟨B', hB', rfl⟩
  · obtain ⟨A, B, hA, hB, hAB, hlow⟩ := odd_degree_centralizer_distance F (d / 2) (2 * s)
      (by omega) (by omega) (isUnit_companionSum₂ s) (isUnit_companionSum₂_sub_one s)
    refine ⟨_, A, B, ?_, hB, hAB, fun B' hB' => ?_⟩
    · rw [hA]
      rcases ho with ⟨t, ht⟩
      congr 1
      omega
    · rw [← hval]
      exact hlow B' hB'

theorem le_of_forall_two_mul_le {c h Q : ℝ} (H : ∀ s : ℕ, 1 ≤ s → 2 * s * Q ≤ c * (2 * s) + h) :
    Q ≤ c := by
  by_contra hlt
  replace hlt := not_le.mp hlt
  have hδ : 0 < 2 * (Q - c) := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (h / (2 * (Q - c)))
  have h1 := H (N + 1) (by omega)
  have h2 : h < N * (2 * (Q - c)) := (div_lt_iff₀ hδ).mp hN
  push_cast at h1
  nlinarith

theorem le_of_degree_bound (F : Type u) [Field F] (d : ℕ) (hd : 2 ≤ d) (c h : ℝ)
    (H : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) F), minpoly F A = Polynomial.X ^ d →
      IsUnit B → ∃ B' : Matrix (Fin n) (Fin n) F, A * B' = B' * A ∧
        ((B - B').rank : ℝ) ≤ c * (A * B - B * A).rank + h) :
    ((d / 2 * (d / 2 + 1) : ℕ) : ℝ) / 2 ≤ c := by
  refine le_of_forall_two_mul_le (h := h) fun s hs => ?_
  obtain ⟨n, A, B, hA, hB, hAB, hlow⟩ := exists_invertible_of_degree F d s hd hs
  obtain ⟨B', hB', hle⟩ := H n A B hA hB
  have h1 : ((s * (d / 2 * (d / 2 + 1)) : ℕ) : ℝ) ≤ ((B - B').rank : ℝ) := by
    exact_mod_cast hlow B' hB'
  rw [hAB] at hle
  have e : 2 * (s : ℝ) * (((d / 2 * (d / 2 + 1) : ℕ) : ℝ) / 2) =
      ((s * (d / 2 * (d / 2 + 1)) : ℕ) : ℝ) := by
    push_cast
    ring
  rw [e]
  push_cast at h1 hle ⊢
  linarith

theorem centralizerDistanceDegreeFactor :
    (∀ (F : Type u) [Field F] (d : ℕ), 2 ≤ d →
      (∀ c h : ℝ, (∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) F),
          minpoly F A = Polynomial.X ^ d → IsUnit B →
            ∃ B' : Matrix (Fin n) (Fin n) F, A * B' = B' * A ∧
              ((B - B').rank : ℝ) ≤ c * (A * B - B * A).rank + h) →
        ((d / 2 * (d / 2 + 1) : ℕ) : ℝ) / 2 ≤ c) ∧
      (∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) F), (minpoly F A).natDegree = d →
        ∃ B' : Matrix (Fin n) (Fin n) F, A * B' = B' * A ∧
          (B - B').rank ≤ (d + 1).choose 2 * (A * B - B * A).rank) ∧
      ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) F), (minpoly F A).natDegree = d → IsUnit B →
        ∃ B' : Matrix (Fin n) (Fin n) F, IsUnit B' ∧ A * B' = B' * A ∧
          (B - B').rank ≤ (d + 2).choose 3 * (A * B - B * A).rank) ∧
    ∀ (F : Type u) [Field F], ¬∃ (C : ℝ) (h : ℕ → ℝ), ∀ (d n : ℕ)
      (A B : Matrix (Fin n) (Fin n) F), 1 ≤ d → minpoly F A = Polynomial.X ^ d → IsUnit B →
        ∃ B' : Matrix (Fin n) (Fin n) F, A * B' = B' * A ∧
          ((B - B').rank : ℝ) ≤ C * d * (A * B - B * A).rank + h d := by
  refine ⟨fun F _ d hd => ⟨fun c h H => le_of_degree_bound F d hd c h H, fun n A B hA => ?_,
    fun n A B hA hB => ?_⟩, fun F _ => ?_⟩
  · obtain ⟨B', h1, h2⟩ := B0050.commutingApproximation F n A B
    rw [hA] at h2
    exact ⟨B', h1, h2⟩
  · obtain ⟨B', hu, h1, h2⟩ := B0050.invertibleCommutingApproximation F n A B hB
    rw [hA] at h2
    exact ⟨B', hu, h1, h2⟩
  · rintro ⟨C, h, H⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (4 * C)
    have hle := le_of_degree_bound F (2 * (N + 1)) (by omega) (C * ((2 * (N + 1) : ℕ) : ℝ))
      (h (2 * (N + 1))) fun n A B hA hB => H _ n A B (by omega) hA hB
    rw [show 2 * (N + 1) / 2 = N + 1 by omega] at hle
    have hN' : 4 * C * ((N : ℝ) + 1) < N * ((N : ℝ) + 1) :=
      mul_lt_mul_of_pos_right hN (by positivity)
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    push_cast at hle
    nlinarith

theorem centralizerDistanceDegreeLowerBound :
    Statements.CentralizerDistanceDegreeLowerBound.{u} :=
  ⟨fun F _ d hd => (centralizerDistanceDegreeFactor.{u}.1 F d hd).1,
    centralizerDistanceDegreeFactor.{u}.2⟩

end B0164
