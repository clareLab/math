module

public import B0184.Extraction.Reveal

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

section Side

variable {Ω A B U V W Q : Type} [Fintype Ω] {μ : Ω → ℝ}

theorem side_bound (hμ : IsLaw μ) (X : Ω → A) (Y : Ω → B) (C : Ω → V) (R₁ : Ω → U)
    (R₂ : Ω → W) (q : Ω → Q) (h : IsFnOf μ R₁ R₂) (hq : IsFnOf μ q (fun i => (C i, R₁ i)))
    {c : ℝ} (hc : condEntropy μ (fun i => (X i, Y i)) q ≤
      condEntropy μ (fun i => (X i, Y i)) (fun i => (C i, R₁ i)) + c) :
    condMutualInfo μ X Y (fun i => (q i, R₂ i)) ≤
      condMutualInfo μ X Y (fun i => (C i, R₁ i)) + 2 * c +
        (condEntropy μ (fun i => (X i, Y i)) (fun i => (C i, R₁ i)) -
          condEntropy μ (fun i => (X i, Y i)) (fun i => (C i, R₂ i))) := by
  have hG : IsFnOf μ (fun i => (q i, R₁ i)) (fun i => (q i, R₂ i)) := fun i k hi hk e =>
    Prod.ext (Prod.mk.inj e).1 (h i k hi hk (Prod.mk.inj e).2)
  have hF : IsFnOf μ (fun i => (q i, R₁ i)) (fun i => (C i, R₁ i)) := fun i k hi hk e =>
    Prod.ext (hq i k hi hk e) (Prod.mk.inj e).2
  have a1x := condEntropy_mono hμ X hG
  have a1y := condEntropy_mono hμ Y hG
  have a2x := condEntropy_loss_le hμ X Y hF
  have a2y := condEntropy_loss_le hμ Y X hF
  rw [← condEntropy_swap hμ X Y, ← condEntropy_swap hμ X Y] at a2y
  have a3 : condEntropy μ (fun i => (X i, Y i)) (fun i => (q i, R₁ i)) ≤
      condEntropy μ (fun i => (X i, Y i)) q :=
    condEntropy_mono hμ _ (fun i k _ _ e => (Prod.mk.inj e).1)
  have a5 : condEntropy μ (fun i => (X i, Y i)) (fun i => (C i, R₂ i)) ≤
      condEntropy μ (fun i => (X i, Y i)) (fun i => (q i, R₂ i)) :=
    condEntropy_mono hμ _ (fun i k hi hk e => Prod.ext (hq i k hi hk (Prod.ext
      (Prod.mk.inj e).1 (h i k hi hk (Prod.mk.inj e).2))) (Prod.mk.inj e).2)
  rw [condInfo_expansion hμ X Y, condInfo_expansion hμ X Y]
  linarith

end Side

namespace Extraction

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B} {n : ℕ}
variable (r : Extension (power P n)) (τ : ℝ)

def entropyLoss (R : r.Ω → ℕ) : ℝ :=
  ∑ j, (condEntropy r.μ (coord r j) (fun i => (r.C i, R i)) +
    condEntropy r.μ (coord r j) (fun i => (r.D i, R i)))

omit [Fintype A] [Fintype B] in
theorem entropyLoss_nonneg (R : r.Ω → ℕ) : 0 ≤ entropyLoss r R :=
  sum_nonneg fun _ _ => add_nonneg (condEntropy_nonneg r.isLaw _ _)
    (condEntropy_nonneg r.isLaw _ _)

theorem entropyLoss_le (R : r.Ω → ℕ) :
    entropyLoss r R ≤ n * (2 * log (Fintype.card (A × B))) := by
  have h : ∀ j, condEntropy r.μ (coord r j) (fun i => (r.C i, R i)) +
      condEntropy r.μ (coord r j) (fun i => (r.D i, R i)) ≤
      2 * log (Fintype.card (A × B)) := fun j => by
    have h1 := condEntropy_le r.isLaw (coord r j) (fun i => (r.C i, R i))
    have h2 := condEntropy_le r.isLaw (coord r j) (fun i => (r.D i, R i))
    have h3 := entropy_le_log_fintype r.isLaw (coord r j)
    linarith
  have hs := sum_le_sum (s := univ) fun j _ => h j
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  exact hs

theorem coordinate_T_le (hP : IsLaw P) (j : Fin n) (R₂ : r.Ω → ℕ) {V W : Type} [Fintype V]
    [Fintype W] (C : r.Ω → V) (D : r.Ω → W) :
    T P ≤ conditionalCost r.μ (fun i => r.X i j) (fun i => r.Y i j) C D R₂ +
      6 * ∑ i, r.μ i * entropyModulus (Fintype.card (A × B))
        (tv (posterior r.μ (coord r j) R₂ i) P) := by
  have h := T_le_conditional r.isLaw R₂ (fun i => r.X i j) (fun i => r.Y i j) C D
  dsimp only at h
  have hl : law r.μ (fun i => (r.X i j, r.Y i j)) = P := coord_law r hP j
  rw [hl] at h
  exact h

theorem round_cost (hP : IsLaw P) {η : ℝ} (hτ : 0 < τ) (R R₁ R₂ : r.Ω → ℕ)
    (h₁ : IsFnOf r.μ R R₁) (h₂ : IsFnOf r.μ R₁ R₂)
    (hS : ∀ j, coordinateInformation r R₁ j ≤ η)
    (hT : ∀ j, condMutualInfo r.μ (binC r τ R₁ j) (binD r τ R₁ j) R₂ ≤ η) :
    (n : ℝ) * T P ≤ n * (2 * η + 4 * entropyModulus (Fintype.card (A × B)) τ) +
      (entropyLoss r R - entropyLoss r R₂) +
      6 * ∑ j, ∑ i, r.μ i * entropyModulus (Fintype.card (A × B))
        (tv (posterior r.μ (coord r j) R₂ i) P) := by
  set f := entropyModulus (Fintype.card (A × B)) τ with hf
  have hj : ∀ j, T P ≤ 2 * η + 4 * f +
      ((condEntropy r.μ (coord r j) (fun i => (r.C i, R i)) +
        condEntropy r.μ (coord r j) (fun i => (r.D i, R i))) -
       (condEntropy r.μ (coord r j) (fun i => (r.C i, R₂ i)) +
        condEntropy r.μ (coord r j) (fun i => (r.D i, R₂ i)))) +
      6 * ∑ i, r.μ i * entropyModulus (Fintype.card (A × B))
        (tv (posterior r.μ (coord r j) R₂ i) P) := by
    intro j
    have h0 := coordinate_T_le r hP j R₂ (binC r τ R₁ j) (binD r τ R₁ j)
    have hc : condMutualInfo r.μ (fun i => r.X i j) (fun i => r.Y i j)
        (fun i => (binC r τ R₁ j i, R₂ i)) ≤
        condMutualInfo r.μ (fun i => r.X i j) (fun i => r.Y i j) (fun i => (r.C i, R₁ i)) +
          2 * f + (condEntropy r.μ (coord r j) (fun i => (r.C i, R₁ i)) -
            condEntropy r.μ (coord r j) (fun i => (r.C i, R₂ i))) :=
      side_bound r.isLaw (fun i => r.X i j) (fun i => r.Y i j) r.C R₁ R₂ (binC r τ R₁ j) h₂
        (quantized_isFnOf (coord r j) _ τ) (quantized_loss r.isLaw (coord r j) _ hτ)
    have hd : condMutualInfo r.μ (fun i => r.X i j) (fun i => r.Y i j)
        (fun i => (binD r τ R₁ j i, R₂ i)) ≤
        condMutualInfo r.μ (fun i => r.X i j) (fun i => r.Y i j) (fun i => (r.D i, R₁ i)) +
          2 * f + (condEntropy r.μ (coord r j) (fun i => (r.D i, R₁ i)) -
            condEntropy r.μ (coord r j) (fun i => (r.D i, R₂ i))) :=
      side_bound r.isLaw (fun i => r.X i j) (fun i => r.Y i j) r.D R₁ R₂ (binD r τ R₁ j) h₂
        (quantized_isFnOf (coord r j) _ τ) (quantized_loss r.isLaw (coord r j) _ hτ)
    have mc : condEntropy r.μ (coord r j) (fun i => (r.C i, R₁ i)) ≤
        condEntropy r.μ (coord r j) (fun i => (r.C i, R i)) :=
      condEntropy_mono r.isLaw _ (fun i k hi hk e =>
        Prod.ext (Prod.mk.inj e).1 (h₁ i k hi hk (Prod.mk.inj e).2))
    have md : condEntropy r.μ (coord r j) (fun i => (r.D i, R₁ i)) ≤
        condEntropy r.μ (coord r j) (fun i => (r.D i, R i)) :=
      condEntropy_mono r.isLaw _ (fun i k hi hk e =>
        Prod.ext (Prod.mk.inj e).1 (h₁ i k hi hk (Prod.mk.inj e).2))
    have hs := hS j
    have ht := hT j
    unfold coordinateInformation at hs
    unfold conditionalCost at h0
    linarith
  have hs := sum_le_sum (s := univ) fun j _ => hj j
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum] at hs
  unfold entropyLoss
  simp only [sum_add_distrib]
  linarith

theorem round_bound {η : ℝ} (hη : 0 < η) (R R₁ R₂ : r.Ω → ℕ) {a t : ℕ} {u : ℝ}
    (hu : entropy r.μ R ≤ u) (hb : r.costT ≤ u)
    (hS : (a : ℝ) * η ≤ r.costT + 2 * entropy r.μ R)
    (hR₁ : entropy r.μ R₁ ≤ entropy r.μ R + a * log (Fintype.card (A × B)))
    (hT : (t : ℝ) * η ≤ r.costT + entropy r.μ R₁)
    (hR₂ : entropy r.μ R₂ ≤ entropy r.μ R₁ +
      t * log (((1 + ⌈(Fintype.card (A × B) : ℝ) / τ⌉₊) ^ Fintype.card (A × B) : ℕ) : ℝ)) :
    entropy r.μ R₂ ≤ roundFactor (Fintype.card (A × B)) η τ * u := by
  set L := log (Fintype.card (A × B) : ℝ) with hL
  set N := log (((1 + ⌈(Fintype.card (A × B) : ℝ) / τ⌉₊) ^ Fintype.card (A × B) : ℕ) : ℝ)
    with hN
  have hL0 : 0 ≤ L := Real.log_natCast_nonneg _
  have hN0 : 0 ≤ N := Real.log_natCast_nonneg _
  have ha : (a : ℝ) * η ≤ 3 * u := by linarith
  have e1 : (a : ℝ) * L ≤ 3 * u * L / η := by
    rw [le_div_iff₀ hη]
    nlinarith [mul_le_mul_of_nonneg_right ha hL0]
  have ht : (t : ℝ) * η ≤ 2 * u + 3 * u * L / η := by linarith
  have e2 : (t : ℝ) * N ≤ (2 * u + 3 * u * L / η) * N / η := by
    rw [le_div_iff₀ hη]
    nlinarith [mul_le_mul_of_nonneg_right ht hN0]
  have ef : roundFactor (Fintype.card (A × B)) η τ * u =
      u + 3 * u * L / η + (2 * u + 3 * u * L / η) * N / η := by
    unfold roundFactor
    rw [← hL, ← hN]
    ring
  rw [ef]
  linarith

end Extraction

end B0184
