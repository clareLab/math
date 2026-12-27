module

public import B0149.Qutrit.Merge
public import B0149.Qutrit.NormBound

@[expose] public section

namespace B0149

open Matrix B0059 B0059.Statements Statements

noncomputable section

def robustBound : ℝ := 1 - 1 / 524288 + 25 / 21 * (1 / 524288) * (526851 / 524288)

theorem sqNorm_sum_smul_le {κ n : Type} [Fintype n] (s : Finset κ) (y : κ → ℂ)
    (u : κ → n → ℂ) :
    sqNorm (∑ m ∈ s, y m • u m) ≤ (∑ m ∈ s, ‖y m‖ ^ 2) * ∑ m ∈ s, sqNorm (u m) := by
  have e : ∀ i, (∑ m ∈ s, y m • u m) i = ∑ m ∈ s, y m * u m i := by
    intro i
    rw [Finset.sum_apply]
    rfl
  calc sqNorm (∑ m ∈ s, y m • u m) = ∑ i, ‖∑ m ∈ s, y m * u m i‖ ^ 2 := by
        unfold sqNorm
        exact Finset.sum_congr rfl fun i _ => by rw [e i]
    _ ≤ ∑ i, (∑ m ∈ s, ‖y m‖ ^ 2) * ∑ m ∈ s, ‖u m i‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => norm_sum_mul_sq_le s _ _
    _ = (∑ m ∈ s, ‖y m‖ ^ 2) * ∑ m ∈ s, sqNorm (u m) := by
        rw [← Finset.mul_sum]
        congr 1
        exact Finset.sum_comm

theorem sqNorm_mulVec_le {n : Type} [Fintype n] (E : Matrix n n ℂ) (v : n → ℂ) :
    sqNorm (E *ᵥ v) ≤ frobeniusNormSq E * sqNorm v := by
  unfold sqNorm frobeniusNormSq
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => norm_sum_mul_sq_le Finset.univ (fun k => E i k) v

theorem sqNorm_add_le {n : Type} [Fintype n] (a e : n → ℂ) :
    sqNorm (a + e) ≤ (1 + 1 / 512) * sqNorm a + 513 * sqNorm e := by
  unfold sqNorm
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h3 : ‖(a + e) i‖ ^ 2 ≤ (‖a i‖ + ‖e i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (a i) (e i)) 2
  nlinarith [sq_nonneg (‖a i‖ - 512 * ‖e i‖), norm_nonneg (a i), norm_nonneg (e i)]

theorem frobeniusNormSq_sub_comm {n : Type} [Fintype n] (A B : Matrix n n ℂ) :
    frobeniusNormSq (A - B) = frobeniusNormSq (B - A) := by
  unfold frobeniusNormSq
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
    rw [Matrix.sub_apply, Matrix.sub_apply, norm_sub_rev]

theorem frobeniusNormSq_sub_qutrit_projection (L : Matrix (Fin 3) (Fin 3) ℂ) :
    frobeniusNormSq (L - qutritCombination (targetCoeff qutritTargets L)) =
      frobeniusNormSq L - 3 * ∑ j, ‖targetCoeff qutritTargets L j‖ ^ 2 := by
  have h := frobeniusNormSq_sub_projection qutritTargets_unitary qutritTargets_orthogonal L
  rw [Fintype.card_fin, Nat.cast_ofNat] at h
  exact h

theorem sum_frobeniusNormSq_le {κ : Type} (s : Finset κ) (K : κ → Matrix (Fin 3) (Fin 3) ℂ)
    (hK : ∀ j, ∑ l ∈ s, (((K l)ᴴ * K l) j j).re ≤ 1) : ∑ l ∈ s, frobeniusNormSq (K l) ≤ 3 := by
  have e : ∀ l, frobeniusNormSq (K l) = ∑ j, (((K l)ᴴ * K l) j j).re := by
    intro l
    rw [frobeniusNormSq, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => (gram_diag_re (K l) j).symm
  rw [Finset.sum_congr rfl fun l _ => e l, Finset.sum_comm]
  calc ∑ j, ∑ l ∈ s, (((K l)ᴴ * K l) j j).re ≤ ∑ _j : Fin 3, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ => hK j
    _ = 3 := by simp

theorem diag_bound_of_vector_bound {κ : Type} (s : Finset κ) (L : κ → Matrix (Fin 3) (Fin 3) ℂ)
    (hL : ∀ v, ∑ m ∈ s, sqNorm (L m *ᵥ v) ≤ sqNorm v) (w : Fin 3) :
    ∑ m ∈ s, (((L m)ᴴ * L m) w w).re ≤ 1 := by
  have h := hL (Pi.single w 1)
  rw [sqNorm_single] at h
  refine le_of_eq_of_le (Finset.sum_congr rfl fun m _ => ?_) h
  rw [gram_diag_re, Matrix.mulVec_single_one]
  rfl

theorem overlapValue_qutrit (K L : Matrix (Fin 3) (Fin 3) ℂ) :
    overlapValue qutritTargets K L = 2 / 3 * ‖∑ j, K j j * targetCoeff qutritTargets L j‖ ^ 2 := by
  have h3 : (3 : ℂ) ≠ 0 := three_ne_zero
  have e : ∀ j, ((qutritTargets j)ᴴ * L).trace = 3 * targetCoeff qutritTargets L j := by
    intro j
    rw [targetCoeff, Fintype.card_fin, Nat.cast_ofNat, mul_div_cancel₀ _ h3]
  have ht : targetOverlap qutritTargets K L = 3 * ∑ j, K j j * targetCoeff qutritTargets L j := by
    rw [targetOverlap, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [e j]; ring
  have hn : ‖(3 : ℂ)‖ = 3 := by simp
  rw [overlapValue, ht, norm_mul, hn, Fintype.card_fin]
  push_cast
  ring

theorem productTrace_qutrit (K L : Matrix (Fin 3) (Fin 3) ℂ) :
    productTrace K L = frobeniusNormSq K * frobeniusNormSq L / 9 := by
  rw [productTrace, Fintype.card_fin]
  norm_num

theorem abs_robust_pointwise (K L : Matrix (Fin 3) (Fin 3) ℂ) (θ : ℝ) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1)
    [Decidable (frobeniusNormSq L - 3 * ∑ j, ‖targetCoeff qutritTargets L j‖ ^ 2 ≤
      θ * frobeniusNormSq L)] :
    |overlapValue qutritTargets K L - (1 - θ) * productTrace K L| ≤
      (1 - θ) * productTrace K L + θ * (if frobeniusNormSq L -
        3 * ∑ j, ‖targetCoeff qutritTargets L j‖ ^ 2 ≤ θ * frobeniusNormSq L then
          overlapValue qutritTargets K L else 0) := by
  have hs0 := overlapValue_nonneg qutritTargets K L
  have hs2 := overlapValue_le qutritTargets_unitary qutritTargets_orthogonal K L
  have hT0 := productTrace_nonneg K L
  rw [abs_le]
  constructor
  · split_ifs <;> nlinarith
  · split_ifs with hG
    · nlinarith
    · push Not at hG
      have h1 := norm_sum_mul_sq_le Finset.univ (fun j => K j j) (targetCoeff qutritTargets L)
      have h2 := sum_norm_diag_sq_le K
      have hc0 : 0 ≤ ∑ j, ‖targetCoeff qutritTargets L j‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hk0 := frobeniusNormSq_nonneg K
      have hO : overlapValue qutritTargets K L ≤
          2 / 3 * frobeniusNormSq K * ∑ j, ‖targetCoeff qutritTargets L j‖ ^ 2 := by
        rw [overlapValue_qutrit]
        nlinarith
      have hO2 : overlapValue qutritTargets K L ≤ 2 * (1 - θ) * productTrace K L := by
        rw [productTrace_qutrit]
        nlinarith [mul_le_mul_of_nonneg_left hG.le hk0]
      linarith

theorem sum_smul_qutritCombination {κ : Type} (s : Finset κ) (y : κ → ℂ)
    (c : κ → Fin 3 → ℂ) :
    ∑ m ∈ s, y m • qutritCombination (c m) = qutritCombination (∑ m ∈ s, y m • c m) := by
  simp only [qutritCombination, Finset.smul_sum, smul_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_smul]
  exact Finset.sum_comm

section Bob

variable {κ : Type} (sL Γ : Finset κ) (L : κ → Matrix (Fin 3) (Fin 3) ℂ)

theorem sqNorm_sum_projection_le (hΓ : Γ ⊆ sL)
    (hL : ∀ v, ∑ m ∈ sL, sqNorm (L m *ᵥ v) ≤ sqNorm v)
    (hgood : ∀ m ∈ Γ, frobeniusNormSq (L m) -
      3 * ∑ j, ‖targetCoeff qutritTargets (L m) j‖ ^ 2 ≤ 1 / 524288 * frobeniusNormSq (L m))
    (y : κ → ℂ) (v : Fin 3 → ℂ) (hv : sqNorm v = 1) :
    sqNorm ((∑ m ∈ Γ, y m • qutritCombination (targetCoeff qutritTargets (L m))) *ᵥ v) ≤
      526851 / 524288 * ∑ m ∈ Γ, ‖y m‖ ^ 2 := by
  set P := fun m => qutritCombination (targetCoeff qutritTargets (L m)) with hP
  have hsplit : (∑ m ∈ Γ, y m • P m) *ᵥ v =
      ∑ m ∈ Γ, y m • (L m *ᵥ v) + ∑ m ∈ Γ, y m • ((P m - L m) *ᵥ v) := by
    rw [Matrix.sum_mulVec, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Matrix.smul_mulVec, ← smul_add, ← Matrix.add_mulVec, add_sub_cancel]
  have hY : 0 ≤ ∑ m ∈ Γ, ‖y m‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hLΓ : ∑ m ∈ Γ, sqNorm (L m *ᵥ v) ≤ 1 := by
    rw [← hv]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hΓ fun _ _ _ => sqNorm_nonneg _).trans (hL v)
  have ha : sqNorm (∑ m ∈ Γ, y m • (L m *ᵥ v)) ≤ ∑ m ∈ Γ, ‖y m‖ ^ 2 :=
    (sqNorm_sum_smul_le Γ y _).trans (mul_le_of_le_one_right hY hLΓ)
  have hfrob : ∑ m ∈ sL, frobeniusNormSq (L m) ≤ 3 :=
    sum_frobeniusNormSq_le sL L (diag_bound_of_vector_bound sL L hL)
  have hE : ∑ m ∈ Γ, sqNorm ((P m - L m) *ᵥ v) ≤ 3 / 524288 := by
    calc ∑ m ∈ Γ, sqNorm ((P m - L m) *ᵥ v)
        ≤ ∑ m ∈ Γ, 1 / 524288 * frobeniusNormSq (L m) := by
          refine Finset.sum_le_sum fun m hm => ?_
          refine (sqNorm_mulVec_le _ v).trans ?_
          rw [hv, mul_one, frobeniusNormSq_sub_comm, hP]
          dsimp only
          rw [frobeniusNormSq_sub_qutrit_projection]
          linarith [hgood m hm]
      _ ≤ ∑ m ∈ sL, 1 / 524288 * frobeniusNormSq (L m) :=
          Finset.sum_le_sum_of_subset_of_nonneg hΓ fun m _ _ =>
            mul_nonneg (by norm_num) (frobeniusNormSq_nonneg _)
      _ ≤ 3 / 524288 := by
          rw [← Finset.mul_sum]
          linarith
  have he : sqNorm (∑ m ∈ Γ, y m • ((P m - L m) *ᵥ v)) ≤
      (∑ m ∈ Γ, ‖y m‖ ^ 2) * (3 / 524288) :=
    (sqNorm_sum_smul_le Γ y _).trans (mul_le_mul_of_nonneg_left hE hY)
  rw [hsplit]
  refine (sqNorm_add_le _ _).trans ?_
  nlinarith

theorem rowForm_le_of_good (hΓ : Γ ⊆ sL)
    (hL : ∀ v, ∑ m ∈ sL, sqNorm (L m *ᵥ v) ≤ sqNorm v)
    (hgood : ∀ m ∈ Γ, frobeniusNormSq (L m) -
      3 * ∑ j, ‖targetCoeff qutritTargets (L m) j‖ ^ 2 ≤ 1 / 524288 * frobeniusNormSq (L m))
    (z : Fin 3 → ℂ) (hz : ∀ j, ‖z j‖ = 1) :
    rowForm Γ (fun m => targetCoeff qutritTargets (L m)) z ≤ 25 / 14 * (526851 / 524288) := by
  set c := fun m => targetCoeff qutritTargets (L m) with hc
  set ζ := fun m => ∑ j, z j * c m j with hζ
  set N := rowForm Γ c z with hN
  have hN0 : 0 ≤ N := rowForm_nonneg Γ c z
  set q := ∑ m ∈ Γ, star (ζ m) • c m with hq
  obtain ⟨v, hv, hbound⟩ := exists_unit_vector_qutritCombination q
  have hB := sqNorm_sum_projection_le sL Γ L hΓ hL hgood (fun m => star (ζ m)) v hv
  rw [sum_smul_qutritCombination] at hB
  have hY : ∑ m ∈ Γ, ‖star (ζ m)‖ ^ 2 = N := by
    simp only [norm_star, hN, rowForm, hζ]
  rw [hY] at hB
  have hzq : ∑ j, z j * q j = (N : ℂ) := by
    rw [hN, rowForm, Complex.ofReal_sum]
    simp only [hq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← star_mul_self_eq, hζ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hQ : N ≤ ∑ j, ‖q j‖ := by
    have h1 : ‖((N : ℝ) : ℂ)‖ = N := by rw [Complex.norm_real, Real.norm_of_nonneg hN0]
    rw [← h1, ← hzq]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
    rw [norm_mul, hz, one_mul]
  have hQ2 : N ^ 2 ≤ (∑ j, ‖q j‖) ^ 2 := pow_le_pow_left₀ hN0 hQ 2
  nlinarith

end Bob

theorem sum_abs_robust_le {ιK ιL : Type} (sK : Finset ιK) (sL : Finset ιL)
    (K : ιK → Matrix (Fin 3) (Fin 3) ℂ) (L : ιL → Matrix (Fin 3) (Fin 3) ℂ)
    (hK : ∀ j, ∑ l ∈ sK, (((K l)ᴴ * K l) j j).re ≤ 1)
    (hL : ∀ v, ∑ m ∈ sL, sqNorm (L m *ᵥ v) ≤ sqNorm v) :
    ∑ l ∈ sK, ∑ m ∈ sL,
      |overlapValue qutritTargets (K l) (L m) - (1 - 1 / 524288) * productTrace (K l) (L m)| ≤
        robustBound := by
  classical
  set θ : ℝ := 1 / 524288 with hθ
  set Γ := sL.filter fun m => frobeniusNormSq (L m) -
    3 * ∑ j, ‖targetCoeff qutritTargets (L m) j‖ ^ 2 ≤ θ * frobeniusNormSq (L m) with hΓdef
  have hΓ : Γ ⊆ sL := Finset.filter_subset _ _
  have hgood : ∀ m ∈ Γ, frobeniusNormSq (L m) -
      3 * ∑ j, ‖targetCoeff qutritTargets (L m) j‖ ^ 2 ≤ 1 / 524288 * frobeniusNormSq (L m) :=
    fun m hm => (Finset.mem_filter.mp hm).2
  have hfK := sum_frobeniusNormSq_le sK K hK
  have hfL := sum_frobeniusNormSq_le sL L (diag_bound_of_vector_bound sL L hL)
  have hT : ∑ l ∈ sK, ∑ m ∈ sL, productTrace (K l) (L m) ≤ 1 := by
    simp only [productTrace_qutrit, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul]
    have h0 : 0 ≤ ∑ m ∈ sL, frobeniusNormSq (L m) :=
      Finset.sum_nonneg fun m _ => frobeniusNormSq_nonneg _
    have h0' : 0 ≤ ∑ l ∈ sK, frobeniusNormSq (K l) :=
      Finset.sum_nonneg fun l _ => frobeniusNormSq_nonneg _
    rw [div_le_one (by norm_num)]
    nlinarith
  have hrow : ∑ l ∈ sK, rowForm Γ (fun m => targetCoeff qutritTargets (L m))
      (fun j => K l j j) ≤ 25 / 14 * (526851 / 524288) := by
    refine sum_rowForm_le Γ _ _ (rowForm_le_of_good sL Γ L hΓ hL hgood) sK _ fun j => ?_
    calc ∑ l ∈ sK, ‖K l j j‖ ^ 2 ≤ ∑ l ∈ sK, (((K l)ᴴ * K l) j j).re :=
          Finset.sum_le_sum fun l _ => by
            rw [gram_diag_re]
            exact Finset.single_le_sum (f := fun z => ‖K l z j‖ ^ 2) (fun _ _ => sq_nonneg _)
              (Finset.mem_univ j)
      _ ≤ 1 := hK j
  have hO : ∑ l ∈ sK, ∑ m ∈ Γ, overlapValue qutritTargets (K l) (L m) ≤
      25 / 21 * (526851 / 524288) := by
    have e : ∀ l, ∑ m ∈ Γ, overlapValue qutritTargets (K l) (L m) =
        2 / 3 * rowForm Γ (fun m => targetCoeff qutritTargets (L m)) (fun j => K l j j) := by
      intro l
      rw [rowForm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => overlapValue_qutrit (K l) (L m)
    rw [Finset.sum_congr rfl fun l _ => e l, ← Finset.mul_sum]
    linarith
  have hθ0 : 0 ≤ θ := by rw [hθ]; norm_num
  have hθ1 : θ ≤ 1 := by rw [hθ]; norm_num
  have hpt := fun l m => abs_robust_pointwise (K l) (L m) θ hθ0 hθ1
  calc ∑ l ∈ sK, ∑ m ∈ sL,
        |overlapValue qutritTargets (K l) (L m) - (1 - 1 / 524288) * productTrace (K l) (L m)|
      ≤ ∑ l ∈ sK, ∑ m ∈ sL, ((1 - θ) * productTrace (K l) (L m) +
          θ * (if frobeniusNormSq (L m) - 3 * ∑ j, ‖targetCoeff qutritTargets (L m) j‖ ^ 2 ≤
            θ * frobeniusNormSq (L m) then overlapValue qutritTargets (K l) (L m) else 0)) :=
        Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun m _ => hpt l m
    _ = (1 - θ) * ∑ l ∈ sK, ∑ m ∈ sL, productTrace (K l) (L m) +
          θ * ∑ l ∈ sK, ∑ m ∈ Γ, overlapValue qutritTargets (K l) (L m) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hΓdef, Finset.sum_filter]
    _ ≤ robustBound := by
        rw [robustBound, hθ]
        nlinarith

end

end B0149
