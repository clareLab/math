module

public import B0177.Length.Matrix

@[expose] public section

namespace B0177

open Matrix LinearMap

variable {p : ℕ} [hp : Fact p.Prime]

omit hp in
theorem log_two_le_of_lt {i : ℕ} (h : i < 2 ^ (p + 1) - 1) : Nat.log 2 (i + 1) ≤ p :=
  Nat.lt_succ_iff.1 (Nat.log_lt_of_lt_pow (by omega) (by omega))

theorem log_two_eq_succ {i i' b : ℕ} (hb : b ≤ 1) (h : i + 1 = 2 * (i' + 1) + b) :
    Nat.log 2 (i + 1) = Nat.log 2 (i' + 1) + 1 := by
  rw [Nat.log_of_one_lt_of_le one_lt_two (by omega)]
  congr 2
  omega

noncomputable def levelDiagonal (p : ℕ) : RM (ZMod (p ^ 2)) (2 ^ (p + 1) - 1) (2 ^ (p + 1) - 1) :=
  diagonal fun i => ((p - Nat.log 2 ((i : ℕ) + 1) : ℕ) : ZMod (p ^ 2))

noncomputable def shiftMatrix (p b : ℕ) :
    RM (ZMod (p ^ 2)) (2 ^ (p + 1) - 1) (2 ^ (p + 1) - 1) :=
  Matrix.of fun i i' => if (i : ℕ) + 1 = 2 * ((i' : ℕ) + 1) + b then 1 else 0

omit hp in
theorem commutator_shiftMatrix {b : ℕ} (hb : b ≤ 1) :
    (levelDiagonal p + 1) * shiftMatrix p b = shiftMatrix p b * levelDiagonal p := by
  ext i i'
  rw [levelDiagonal, ← diagonal_one, diagonal_add, diagonal_mul, mul_diagonal]
  simp only [shiftMatrix, Matrix.of_apply]
  by_cases hc : (i : ℕ) + 1 = 2 * ((i' : ℕ) + 1) + b
  · rw [ite_eq_left hc, mul_one, one_mul, ← Nat.cast_add_one]
    have h1 := log_two_eq_succ hb hc
    have h2 := log_two_le_of_lt (p := p) i.2
    congr 1
    omega
  · rw [ite_eq_right hc, mul_zero, zero_mul]

omit hp in
theorem shiftMatrix_mulVec_of_eq {b : ℕ} (w : Fin (2 ^ (p + 1) - 1) → ZMod (p ^ 2))
    {i i' : Fin (2 ^ (p + 1) - 1)} (h : (i : ℕ) + 1 = 2 * ((i' : ℕ) + 1) + b) :
    (shiftMatrix p b *ᵥ w) i = w i' := by
  simp only [mulVec, dotProduct, shiftMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single i']
  · rw [ite_eq_left h, one_mul]
  · intro j _ hj
    have : (j : ℕ) ≠ i' := fun h' => hj (Fin.ext h')
    rw [ite_eq_right (by omega), zero_mul]
  · intro h'
    exact absurd (Finset.mem_univ _) h'

omit hp in
theorem shiftMatrix_mulVec_of_ne {b : ℕ} (w : Fin (2 ^ (p + 1) - 1) → ZMod (p ^ 2))
    {i : Fin (2 ^ (p + 1) - 1)} (h : ∀ j : ℕ, (i : ℕ) + 1 ≠ 2 * (j + 1) + b) :
    (shiftMatrix p b *ᵥ w) i = 0 := by
  simp only [mulVec, dotProduct, shiftMatrix, Matrix.of_apply]
  exact Finset.sum_eq_zero fun j _ => by rw [ite_eq_right (h j), zero_mul]

omit hp in
theorem levelDiagonal_mulVec_lastLevel (a : Fin (2 ^ (p + 1) - 1) → ZMod (p ^ 2))
    {i : Fin (2 ^ (p + 1) - 1)} (h : 2 ^ p ≤ (i : ℕ) + 1) : (levelDiagonal p *ᵥ a) i = 0 := by
  rw [levelDiagonal, mulVec_diagonal]
  have h1 : p ≤ Nat.log 2 ((i : ℕ) + 1) := Nat.le_log_of_pow_le one_lt_two h
  have h2 := log_two_le_of_lt (p := p) i.2
  rw [show p - Nat.log 2 ((i : ℕ) + 1) = 0 by omega, Nat.cast_zero, zero_mul]

omit hp in
theorem inf_ker_shiftMatrix_eq_bot :
    (range (toLinAlgEquiv' (levelDiagonal p))).prod (range (toLinAlgEquiv' (levelDiagonal p))) ⊓
      ker ((toLinAlgEquiv' (shiftMatrix p 0)).coprod (toLinAlgEquiv' (shiftMatrix p 1))) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro ⟨u, v⟩ huv
  obtain ⟨hr, hk⟩ := Submodule.mem_inf.1 huv
  obtain ⟨⟨a, rfl⟩, ⟨a', rfl⟩⟩ := Submodule.mem_prod.1 hr
  have hk' : shiftMatrix p 0 *ᵥ (levelDiagonal p *ᵥ a) +
      shiftMatrix p 1 *ᵥ (levelDiagonal p *ᵥ a') = 0 := by
    simpa using LinearMap.mem_ker.1 hk
  have hzero : ∀ i', (levelDiagonal p *ᵥ a) i' = 0 ∧ (levelDiagonal p *ᵥ a') i' = 0 := by
    intro i'
    by_cases hl : 2 ^ p ≤ (i' : ℕ) + 1
    · exact ⟨levelDiagonal_mulVec_lastLevel a hl, levelDiagonal_mulVec_lastLevel a' hl⟩
    · have hpow : 2 ^ (p + 1) = 2 * 2 ^ p := by rw [pow_succ]; ring
      have h₀ : 2 * (i' : ℕ) + 1 < 2 ^ (p + 1) - 1 := by omega
      have h₁ : 2 * (i' : ℕ) + 2 < 2 ^ (p + 1) - 1 := by omega
      have e₀ := congrFun hk' ⟨2 * i' + 1, h₀⟩
      have e₁ := congrFun hk' ⟨2 * i' + 2, h₁⟩
      simp only [Pi.add_apply, Pi.zero_apply] at e₀ e₁
      rw [shiftMatrix_mulVec_of_eq (i' := i') _ (by simp; ring),
        shiftMatrix_mulVec_of_ne _ (fun j => by simp; omega), add_zero] at e₀
      rw [shiftMatrix_mulVec_of_ne _ (fun j => by simp; omega),
        shiftMatrix_mulVec_of_eq (i' := i') _ (by simp; ring), zero_add] at e₁
      exact ⟨e₀, e₁⟩
  simp only [toLinAlgEquiv'_apply, Prod.mk_eq_zero]
  exact ⟨funext fun i => (hzero i).1, funext fun i => (hzero i).2⟩

theorem one_le_logCard_rangeInfKer_levelDiagonal :
    1 ≤ logCard p (rangeInfKer (toLinAlgEquiv' (levelDiagonal p))) := by
  have hp2 := hp.out.two_le
  have hN : 0 < 2 ^ (p + 1) - 1 := by
    have : 2 ≤ 2 ^ (p + 1) := Nat.le_self_pow (by omega) 2
    omega
  set i₀ : Fin (2 ^ (p + 1) - 1) := ⟨0, hN⟩
  have hx₀ : ((p - Nat.log 2 ((i₀ : ℕ) + 1) : ℕ) : ZMod (p ^ 2)) = p := by
    simp [i₀]
  set w : Fin (2 ^ (p + 1) - 1) → ZMod (p ^ 2) := Pi.single i₀ (p : ZMod (p ^ 2))
  have hw : w ∈ rangeInfKer (toLinAlgEquiv' (levelDiagonal p)) := by
    refine Submodule.mem_inf.2 ⟨LinearMap.mem_range.2 ⟨Pi.single i₀ 1, ?_⟩, ?_⟩
    · funext i
      rw [toLinAlgEquiv'_apply, levelDiagonal, mulVec_diagonal]
      by_cases hi : i = i₀
      · subst hi
        simp [w, hx₀]
      · simp [w, hi]
    · rw [LinearMap.mem_ker, toLinAlgEquiv'_apply]
      funext i
      rw [levelDiagonal, mulVec_diagonal]
      by_cases hi : i = i₀
      · subst hi
        simp only [w, Pi.single_eq_same, Pi.zero_apply]
        rw [hx₀, ← Nat.cast_mul, ← pow_two, ZMod.natCast_self]
      · simp [w, hi]
  have hw0 : w ≠ 0 := by
    intro h
    have h' := congrFun h i₀
    simp only [w, Pi.single_eq_same, Pi.zero_apply] at h'
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd hp.out.pos h'
    have : p < p ^ 2 := by nlinarith
    omega
  by_contra hlt
  have h0 : logCard p (rangeInfKer (toLinAlgEquiv' (levelDiagonal p))) = 0 := by omega
  have hbot := eq_bot_of_logCard_eq_zero ⟨_, card_fun_zmod _⟩ h0
  rw [hbot] at hw
  exact hw0 ((Submodule.mem_bot _).1 hw)

theorem not_satisfiesMatrixTest_two_pow :
    ¬ (lengthRank (ZMod (p ^ 2))).SatisfiesMatrixTest (2 ^ (p + 1) - 1) := by
  rw [satisfiesMatrixTest_iff]
  intro h
  have h' := h (levelDiagonal p) (shiftMatrix p 0) (shiftMatrix p 1)
  have hR : ∀ b ≤ 1, logCard p (range ((toLinAlgEquiv' (levelDiagonal p) + 1) *
      toLinAlgEquiv' (shiftMatrix p b) - toLinAlgEquiv' (shiftMatrix p b) *
        toLinAlgEquiv' (levelDiagonal p))) = 0 := by
    intro b hb
    have hm := congrArg toLinAlgEquiv' (commutator_shiftMatrix (p := p) hb)
    simp only [map_mul, map_add, map_one] at hm
    rw [hm, sub_self, LinearMap.range_zero, logCard_bot]
  unfold defectBound at h'
  rw [inf_ker_shiftMatrix_eq_bot, logCard_bot, hR 0 (by omega), hR 1 le_rfl] at h'
  have := one_le_logCard_rangeInfKer_levelDiagonal (p := p)
  omega

end B0177
