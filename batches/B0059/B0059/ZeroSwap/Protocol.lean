module

public import B0059.Basic.PiKronecker
public import B0059.Basic.Resource
public import B0059.ZeroSwap.Rounds
public import B0059.ZeroSwap.Outcome

@[expose] public section

namespace B0059

open Matrix Statements
open scoped Kronecker

noncomputable section

theorem piKronecker_unitary {S Q : Type} [Fintype S] [Fintype Q] [DecidableEq S] [DecidableEq Q]
    (k : ℕ) (M : Fin k → Matrix (S × Q) (S × Q) ℂ) (hM : ∀ c, (M c)ᴴ * M c = 1) :
    (piKronecker k M)ᴴ * piKronecker k M = 1 := by
  simp only [piKronecker_conjTranspose, piKronecker_mul, hM, piKronecker_one]

theorem sqrt_pow_eq {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : Real.sqrt (a ^ n) = Real.sqrt a ^ n := by
  rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg a) n), ← pow_mul, mul_comm, pow_mul,
    Real.sq_sqrt ha]

variable {d : ℕ} [NeZero d]

abbrev OutcomeTuple (d k : ℕ) : Type :=
  (Fin k → ZMod 2) × (Fin k → ZMod 2) × (Fin k → Bell d) × (Fin k → Bell d × ZMod 2) ×
    (Fin k → ZMod 2)

def outcomeEquiv (d k : ℕ) : (Fin k → Outcome d) ≃ OutcomeTuple d k where
  toFun ρ := (fun i => (ρ i).1, fun i => (ρ i).2.1, fun i => (ρ i).2.2.1,
    fun i => (ρ i).2.2.2.1, fun i => (ρ i).2.2.2.2)
  invFun o i := (o.1 i, o.2.1 i, o.2.2.1 i, o.2.2.2.1 i, o.2.2.2.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

abbrev LocK (d k : ℕ) : Type := (Fin k → Fin (d + 1)) × (Fin k → Anc d)

def krausPowA (k : ℕ) (ρ : Fin k → Outcome d) : Matrix (LocK d k) (LocK d k) ℂ :=
  piKronecker k fun i => (krausA (ρ i)).mat

def krausPowB (k : ℕ) (ρ : Fin k → Outcome d) : Matrix (LocK d k) (LocK d k) ℂ :=
  piKronecker k fun i => (krausB (ρ i)).mat

def ancK (k : ℕ) (u : Fin k → Res d) : Fin k → Anc d := fun i => resAnc (u i)

omit [NeZero d] in
theorem ancK_injective (k : ℕ) : Function.Injective (ancK (d := d) k) :=
  fun _ _ h => funext fun i => resAnc_injective d (congrFun h i)

theorem zeroSwap_protocol (k : ℕ) : ∃ Λ : Op (LocK d k × LocK d k), IsLOCC Λ ∧
    ∀ X, Λ X = ∑ ρ : Fin k → Outcome d, Ad (krausPowA k ρ ⊗ₖ krausPowB k ρ) X := by
  obtain ⟨Λ, hΛ, hX⟩ := isLOCC_sixRound
    (fun o : Fin k → ZMod 2 => piKronecker k fun i => (round1 (d := d) (o i)).mat)
    (fun (o₁ o : Fin k → ZMod 2) => piKronecker k fun i => (round2 (d := d) (o₁ i) (o i)).mat)
    (fun (o₂ : Fin k → ZMod 2) (o : Fin k → Bell d) =>
      piKronecker k fun i => (round3 (o₂ i) (o i)).mat)
    (fun (o₃ : Fin k → Bell d) (o : Fin k → Bell d × ZMod 2) =>
      piKronecker k fun i => (round4 (o₃ i) (o i)).mat)
    (fun (o₄ : Fin k → Bell d × ZMod 2) (o : Fin k → ZMod 2) =>
      piKronecker k fun i => (round5 (o₄ i) (o i)).mat)
    (fun o : Fin k → ZMod 2 => piKronecker k fun i => (round6 (d := d) (o i)).mat)
    (piKronecker_complete k (fun _ o => (round1 o).mat) fun _ => round1_complete)
    (fun o₁ => piKronecker_complete k (fun i o => (round2 (o₁ i) o).mat)
      fun i => round2_complete (o₁ i))
    (fun o₂ => piKronecker_complete k (fun i o => (round3 (o₂ i) o).mat)
      fun i => round3_complete (o₂ i))
    (fun o₃ => piKronecker_complete k (fun i o => (round4 (o₃ i) o).mat)
      fun i => round4_complete (o₃ i))
    (fun o₄ => piKronecker_complete k (fun i o => (round5 (o₄ i) o).mat)
      fun i => round5_complete (o₄ i))
    (fun o₅ => piKronecker_unitary k _ fun i => round6_unitary (o₅ i))
  have hKA : ∀ ρ : Outcome d,
      (round5 ρ.2.2.2.1 ρ.2.2.2.2).mat * (round3 ρ.2.1 ρ.2.2.1).mat * (round1 ρ.1).mat =
        (krausA ρ).mat := by
    intro ρ
    rw [Matrix.mul_assoc, ColumnMonomial.mat_comp, ColumnMonomial.mat_comp]
    rfl
  have hKB : ∀ ρ : Outcome d,
      (round6 ρ.2.2.2.2).mat * (round4 ρ.2.2.1 ρ.2.2.2.1).mat * (round2 ρ.1 ρ.2.1).mat =
        (krausB ρ).mat := by
    intro ρ
    rw [Matrix.mul_assoc, ColumnMonomial.mat_comp, ColumnMonomial.mat_comp]
    rfl
  have hA : ∀ o : OutcomeTuple d k,
      (piKronecker k fun i => (round5 (o.2.2.2.1 i) (o.2.2.2.2 i)).mat) *
          (piKronecker k fun i => (round3 (o.2.1 i) (o.2.2.1 i)).mat) *
          (piKronecker k fun i => (round1 (d := d) (o.1 i)).mat) =
        krausPowA k ((outcomeEquiv d k).symm o) := by
    intro o
    rw [piKronecker_mul, piKronecker_mul, krausPowA]
    exact congrArg (piKronecker k) (funext fun i => hKA ((outcomeEquiv d k).symm o i))
  have hB : ∀ o : OutcomeTuple d k,
      (piKronecker k fun i => (round6 (d := d) (o.2.2.2.2 i)).mat) *
          (piKronecker k fun i => (round4 (o.2.2.1 i) (o.2.2.2.1 i)).mat) *
          (piKronecker k fun i => (round2 (d := d) (o.1 i) (o.2.1 i)).mat) =
        krausPowB k ((outcomeEquiv d k).symm o) := by
    intro o
    rw [piKronecker_mul, piKronecker_mul, krausPowB]
    exact congrArg (piKronecker k) (funext fun i => hKB ((outcomeEquiv d k).symm o i))
  refine ⟨Λ, hΛ, fun X => ?_⟩
  rw [hX]
  refine Fintype.sum_equiv (outcomeEquiv d k).symm _ _ fun o => ?_
  rw [hA o, hB o]

theorem card_outcome : Fintype.card (Outcome d) = 16 * d ^ 4 := by
  simp only [Fintype.card_prod, ZMod.card]
  ring

theorem norm_sum_outcomes (k : ℕ) :
    ∑ _ρ : Fin k → Outcome d, ‖((4 * d ^ 2 : ℕ) : ℂ)⁻¹ ^ k‖ ^ 2 = 1 := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have h1 : ‖((4 * d ^ 2 : ℕ) : ℂ)⁻¹ ^ k‖ ^ 2 = ((16 * (d : ℝ) ^ 4)⁻¹) ^ k := by
    rw [norm_pow, norm_inv, Complex.norm_natCast, ← pow_mul, mul_comm k 2, pow_mul, inv_pow]
    congr 2
    push_cast
    ring
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, card_outcome, h1,
    nsmul_eq_mul]
  push_cast
  rw [← mul_pow, mul_inv_cancel₀ (mul_ne_zero (by norm_num) (pow_ne_zero 4 hd)), one_pow]

theorem outcome_k (k : ℕ) (ρ : Fin k → Outcome d) (x y : TensorIndex d k) (ξA ξB : LocK d k) :
    (Real.sqrt (Fintype.card (Fin k → Res d)) : ℂ)⁻¹ *
        ∑ u : Fin k → Res d, krausPowA k ρ ξA (x, ancK k u) * krausPowB k ρ ξB (y, ancK k u) =
      ((4 * d ^ 2 : ℕ) : ℂ)⁻¹ ^ k * zeroSwapPower d k (ξA.1, ξB.1) (x, y) *
        (if ξA.2 = (fun _ => zeroAnc d) ∧ ξB.2 = (fun _ => zeroAnc d) then 1 else 0) := by
  have hsq : (Real.sqrt (Fintype.card (Fin k → Res d)) : ℂ)⁻¹ =
      ∏ _i : Fin k, (Real.sqrt (Fintype.card (Res d)) : ℂ)⁻¹ := by
    rw [Fin.prod_const, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
      sqrt_pow_eq (Nat.cast_nonneg _), Complex.ofReal_pow, inv_pow]
  have e1 : ∀ u : Fin k → Res d, krausPowA k ρ ξA (x, ancK k u) * krausPowB k ρ ξB (y, ancK k u) =
      ∏ i, (krausA (ρ i)).mat (ξA.1 i, ξA.2 i) (x i, resAnc (u i)) *
        (krausB (ρ i)).mat (ξB.1 i, ξB.2 i) (y i, resAnc (u i)) := by
    intro u
    rw [krausPowA, krausPowB, piKronecker_apply, piKronecker_apply, ← Finset.prod_mul_distrib]
    rfl
  have e2 : ∑ u : Fin k → Res d, ∏ i, (krausA (ρ i)).mat (ξA.1 i, ξA.2 i) (x i, resAnc (u i)) *
        (krausB (ρ i)).mat (ξB.1 i, ξB.2 i) (y i, resAnc (u i)) =
      ∏ i, ∑ v : Res d, (krausA (ρ i)).mat (ξA.1 i, ξA.2 i) (x i, resAnc v) *
        (krausB (ρ i)).mat (ξB.1 i, ξB.2 i) (y i, resAnc v) := by
    rw [Fintype.prod_sum]
  have hiff : (∀ i, (ξA.1 i, ξA.2 i) = ((zeroSwap d (x i, y i)).1, zeroAnc d) ∧
      (ξB.1 i, ξB.2 i) = ((zeroSwap d (x i, y i)).2, zeroAnc d)) ↔
      (∀ c, (ξA.1 c, ξB.1 c) = zeroSwap d (x c, y c)) ∧
        (ξA.2 = (fun _ => zeroAnc d) ∧ ξB.2 = (fun _ => zeroAnc d)) := by
    constructor
    · intro h
      refine ⟨fun c => ?_, funext fun c => ?_, funext fun c => ?_⟩
      · obtain ⟨h1, h2⟩ := h c
        injection h1 with h1a h1b
        injection h2 with h2a h2b
        exact Prod.ext h1a h2a
      · exact (Prod.mk.inj (h c).1).2
      · exact (Prod.mk.inj (h c).2).2
    · rintro ⟨hQ, hA, hB⟩ i
      have hQ1 : ξA.1 i = (zeroSwap d (x i, y i)).1 := by rw [← hQ i]
      have hQ2 : ξB.1 i = (zeroSwap d (x i, y i)).2 := by rw [← hQ i]
      have hA' : ξA.2 i = zeroAnc d := congrFun hA i
      have hB' : ξB.2 i = zeroAnc d := congrFun hB i
      exact ⟨Prod.ext hQ1 hA', Prod.ext hQ2 hB'⟩
  calc _ = ∏ i, ((Real.sqrt (Fintype.card (Res d)) : ℂ)⁻¹ * ∑ v : Res d,
        (krausA (ρ i)).mat (ξA.1 i, ξA.2 i) (x i, resAnc v) *
          (krausB (ρ i)).mat (ξB.1 i, ξB.2 i) (y i, resAnc v)) := by
        simp only [e1]
        rw [e2, hsq, ← Finset.prod_mul_distrib]
    _ = ∏ i, (((4 * d ^ 2 : ℕ) : ℂ)⁻¹ *
        (if (ξA.1 i, ξA.2 i) = ((zeroSwap d (x i, y i)).1, zeroAnc d) ∧
          (ξB.1 i, ξB.2 i) = ((zeroSwap d (x i, y i)).2, zeroAnc d) then 1 else 0)) :=
        Finset.prod_congr rfl fun i _ => outcome_single (ρ i) (x i) (y i) _ _
    _ = _ := by
        rw [Finset.prod_mul_distrib, Fin.prod_const, Fintype.prod_boole, mul_assoc]
        congr 1
        simp only [zeroSwapPower]
        rw [Fintype.prod_boole, ite_zero_mul_ite_zero, one_mul]
        convert if_congr hiff (rfl : (1 : ℂ) = 1) (rfl : (0 : ℂ) = 0)

theorem zeroSwap_upper (k : ℕ) :
    ∃ (m : ℕ) (c : Fin m → ℝ) (Λ : Fin m → Op (TensorIndex d k × TensorIndex d k)),
      (∀ t, IsLOCCChannel (Λ t)) ∧
      (∀ X, zeroSwapPower d k * X * (zeroSwapPower d k)ᴴ = ∑ t, (c t : ℂ) • Λ t X) ∧
      ∑ t, |c t| = 2 * (4 * (d : ℝ)) ^ k - 1 := by
  obtain ⟨Λ, hΛ, hK⟩ := zeroSwap_protocol (d := d) k
  obtain ⟨m, c, Λ', hΛ', hdec, hsum⟩ := resource_decomposition Λ hΛ (krausPowA k) (krausPowB k) hK
    (ancK k) (ancK k) (ancK_injective k) (ancK_injective k) (fun _ => zeroAnc d)
    (fun _ => zeroAnc d) (zeroSwapPower d k) (fun _ => ((4 * d ^ 2 : ℕ) : ℂ)⁻¹ ^ k)
    (norm_sum_outcomes k) (fun ρ x y ξA ξB => outcome_k k ρ x y ξA ξB)
  refine ⟨m, c, Λ', hΛ', hdec, ?_⟩
  rw [hsum, Fintype.card_fun, Fintype.card_fin, card_res, Nat.cast_pow, Nat.cast_mul,
    Nat.cast_ofNat]

end

end B0059
