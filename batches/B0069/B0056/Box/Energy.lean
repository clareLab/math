module

public import B0056.Box.Fourier
public import B0056.LargeFiber

@[expose] public section

namespace B0056

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

theorem sq_sum_mul_le {ι : Type*} (s : Finset ι) (q z : ι → ℝ) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hs : ∑ i ∈ s, q i ≤ 1) : (∑ i ∈ s, q i * z i) ^ 2 ≤ ∑ i ∈ s, q i * z i ^ 2 := by
  have h0 : 0 ≤ ∑ i ∈ s, q i * z i ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hq i hi) (sq_nonneg (z i))
  refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (r := fun i => q i * z i) (f := q)
    (g := fun i => q i * z i ^ 2) s hq (fun i hi => mul_nonneg (hq i hi) (sq_nonneg (z i)))
    (fun i _ => le_of_eq (by ring))).trans ?_
  exact mul_le_of_le_one_left h0 hs

theorem sum_mul_pow_four_le {ι : Type*} (s : Finset ι) (q z : ι → ℝ) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hz : ∀ i ∈ s, 0 ≤ z i) (hs : ∑ i ∈ s, q i ≤ 1) :
    (∑ i ∈ s, q i * z i) ^ 4 ≤ ∑ i ∈ s, q i * z i ^ 4 := by
  have h0 : 0 ≤ ∑ i ∈ s, q i * z i := Finset.sum_nonneg fun i hi => mul_nonneg (hq i hi) (hz i hi)
  have h1 := sq_sum_mul_le s q z hq hs
  calc (∑ i ∈ s, q i * z i) ^ 4 = ((∑ i ∈ s, q i * z i) ^ 2) ^ 2 := by ring
    _ ≤ (∑ i ∈ s, q i * z i ^ 2) ^ 2 := by gcongr
    _ ≤ ∑ i ∈ s, q i * (z i ^ 2) ^ 2 := sq_sum_mul_le s q (fun i => z i ^ 2) hq hs
    _ = ∑ i ∈ s, q i * z i ^ 4 := Finset.sum_congr rfl fun i _ => by ring

variable {X : Type*} [AddCommGroup X] [Fintype X]

theorem addChar_four_mul (ψ₁ ψ₂ ψ₃ ψ₄ : AddChar X ℂ) (t : X) :
    ψ₁ t * conj (ψ₂ t) * conj (ψ₃ t) * ψ₄ t = (ψ₁ - ψ₂ - ψ₃ + ψ₄) t := by
  simp only [AddChar.add_apply, AddChar.sub_apply, AddChar.map_neg_eq_conj]

theorem addChar_apply_four_mul (ξ : AddChar X ℂ) (a₁ a₂ a₃ a₄ : X) :
    ξ a₁ * conj (ξ a₂) * conj (ξ a₃) * ξ a₄ = ξ (a₁ - a₂ - a₃ + a₄) := by
  rw [← AddChar.map_neg_eq_conj, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul,
    ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1
  abel

variable {A B : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A] [AddCommGroup B] [Fintype B]
  [DecidableEq B]

omit [DecidableEq B] in
theorem expect_sum_norm_pow_four (H : Finset A) (β : A → AddChar B ℂ) :
    𝔼 t, ∑ ξ : AddChar A ℂ, ‖∑ a ∈ H, β a t * ξ a‖ ^ 4 =
      Fintype.card A * graphEnergy H β := by
  have hS : ∀ t (ξ : AddChar A ℂ), ((‖∑ a ∈ H, β a t * ξ a‖ ^ 4 : ℝ) : ℂ) =
      ∑ q ∈ (H ×ˢ H) ×ˢ (H ×ˢ H), (β q.1.1 - β q.1.2 - β q.2.1 + β q.2.2) t *
        ξ (q.1.1 - q.1.2 - q.2.1 + q.2.2) := by
    intro t ξ
    have h1 : ∀ S : ℂ, ((‖S‖ ^ 4 : ℝ) : ℂ) = S * conj S * (conj S * S) := by
      intro S
      rw [show ‖S‖ ^ 4 = (‖S‖ ^ 2) ^ 2 by ring, ← Complex.normSq_eq_norm_sq, Complex.ofReal_pow,
        ← Complex.mul_conj]
      ring
    have e1 : (∑ a ∈ H, β a t * ξ a) * conj (∑ a ∈ H, β a t * ξ a) =
        ∑ p ∈ H ×ˢ H, β p.1 t * ξ p.1 * conj (β p.2 t * ξ p.2) := by
      rw [map_sum, Finset.sum_mul_sum, Finset.sum_product]
    have e2 : conj (∑ a ∈ H, β a t * ξ a) * (∑ a ∈ H, β a t * ξ a) =
        ∑ p ∈ H ×ˢ H, conj (β p.1 t * ξ p.1) * (β p.2 t * ξ p.2) := by
      rw [map_sum, Finset.sum_mul_sum, Finset.sum_product]
    rw [h1, e1, e2, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← addChar_four_mul, ← addChar_apply_four_mul]
    simp only [map_mul]
    ring
  have hq : ∀ q : (A × A) × (A × A), 𝔼 t, ∑ ξ : AddChar A ℂ,
      (β q.1.1 - β q.1.2 - β q.2.1 + β q.2.2) t * ξ (q.1.1 - q.1.2 - q.2.1 + q.2.2) =
        if q.1.1 - q.1.2 = q.2.1 - q.2.2 ∧ β q.1.1 - β q.1.2 = β q.2.1 - β q.2.2 then
          (Fintype.card A : ℂ) else 0 := by
    intro q
    simp only [← Finset.mul_sum]
    rw [← Finset.expect_mul, AddChar.expect_eq_ite, AddChar.sum_apply_eq_ite]
    have e1 : q.1.1 - q.1.2 - q.2.1 + q.2.2 = 0 ↔ q.1.1 - q.1.2 = q.2.1 - q.2.2 := by
      rw [show q.1.1 - q.1.2 - q.2.1 + q.2.2 = (q.1.1 - q.1.2) - (q.2.1 - q.2.2) by abel,
        sub_eq_zero]
    have e2 : β q.1.1 - β q.1.2 - β q.2.1 + β q.2.2 = 0 ↔
        β q.1.1 - β q.1.2 = β q.2.1 - β q.2.2 := by
      rw [show β q.1.1 - β q.1.2 - β q.2.1 + β q.2.2 = (β q.1.1 - β q.1.2) -
        (β q.2.1 - β q.2.2) by abel, sub_eq_zero]
    by_cases h1 : q.1.1 - q.1.2 = q.2.1 - q.2.2 <;>
      by_cases h2 : β q.1.1 - β q.1.2 = β q.2.1 - β q.2.2 <;> simp_all
  have h : ((𝔼 t, ∑ ξ : AddChar A ℂ, ‖∑ a ∈ H, β a t * ξ a‖ ^ 4 : ℝ) : ℂ) =
      ((Fintype.card A * graphEnergy H β : ℝ) : ℂ) := by
    rw [Complex.ofReal_expect]
    simp only [Complex.ofReal_sum, hS]
    simp only [Finset.sum_comm (s := (univ : Finset (AddChar A ℂ)))]
    rw [Finset.expect_sum_comm]
    simp only [hq]
    rw [Finset.sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, graphEnergy]
    push_cast
    ring
  exact_mod_cast h

omit [DecidableEq B] in
theorem addChar_eq_zero_of_nsmul_eq_zero (m : ℕ) (hB : Function.Injective (fun b : B => m • b))
    (γ : AddChar B ℂ) (hγ : m • γ = 0) : γ = 0 := by
  have hs : Function.Surjective (fun b : B => m • b) := Finite.surjective_of_injective hB
  ext b
  obtain ⟨b', rfl⟩ := hs b
  have h := congrArg (fun ψ : AddChar B ℂ => ψ b') hγ
  simp only [AddChar.nsmul_apply, AddChar.zero_apply] at h
  simp only [AddChar.map_nsmul_eq_pow, h, AddChar.zero_apply, one_pow]

omit [DecidableEq B] in
theorem sum_fourierCoeff_verticalDerivative_le (g : A × B → ℂ) (hg : ∀ z, ‖g z‖ ≤ 1) (t : B) :
    ∑ ξ : AddChar A ℂ, 𝔼 y, ‖fourierCoeff (verticalDerivative g y t) ξ‖ ^ 2 ≤ 1 := by
  rw [← Finset.expect_sum_comm]
  simp only [sum_norm_fourierCoeff_sq]
  rcases isEmpty_or_nonempty B with hB | hB
  · simp [Finset.univ_eq_empty]
  exact Finset.expect_le univ_nonempty fun y _ => expect_norm_sq_le_one _ fun x => by
    rw [verticalDerivative]
    exact norm_mul_conj_le_one (hg _) (hg _)

omit [DecidableEq B] in
theorem sum_fourierWeight_eq (g : A × B → ℂ) (H : Finset A) (β : A → AddChar B ℂ) :
    (∑ a ∈ H, (fourierWeight g a (β a) : ℂ)) = 𝔼 t, ∑ ξ : AddChar A ℂ,
      ((𝔼 y, ‖fourierCoeff (verticalDerivative g y t) ξ‖ ^ 2 : ℝ) : ℂ) *
        ∑ a ∈ H, β a t * ξ a := by
  simp only [fourierWeight_eq]
  have h1 : ∀ a, 𝔼 y, 𝔼 t, β a t * ∑ ξ : AddChar A ℂ,
      ((‖fourierCoeff (verticalDerivative g y t) ξ‖ ^ 2 : ℝ) : ℂ) * ξ a =
        𝔼 t, 𝔼 y, β a t * ∑ ξ : AddChar A ℂ,
          ((‖fourierCoeff (verticalDerivative g y t) ξ‖ ^ 2 : ℝ) : ℂ) * ξ a :=
    fun a => Finset.expect_comm _ _ _
  simp only [h1]
  rw [← Finset.expect_sum_comm]
  refine Finset.expect_congr rfl fun t _ => ?_
  rw [← Finset.expect_sum_comm]
  simp only [Complex.ofReal_expect, Finset.expect_mul]
  rw [← Finset.expect_sum_comm]
  refine Finset.expect_congr rfl fun y _ => ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun a _ => ?_
  ring

theorem half_pow_mul_boxMeanSq_pow_le_re_boxAvg (m : ℕ) (hA : ∀ a : A, m • a = 0)
    (hB : Function.Injective (fun b : B => m • b)) (g : A × B → ℂ) (hg : ∀ z, ‖g z‖ ≤ 1) :
    (1 / 2) ^ (64 * largeFiberExponent m + 8) * boxMeanSq g ^ (40 * largeFiberExponent m + 5) ≤
      (boxAvg g).re := by
  have hρ0 : 0 ≤ boxMeanSq g :=
    Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => sq_nonneg _
  rcases hρ0.eq_or_lt with hρ | hρ
  · rw [← hρ, zero_pow (by omega), mul_zero]
    exact re_boxAvg_nonneg g
  set ρ := boxMeanSq g with hρdef
  set N := Fintype.card A with hNdef
  have hNpos : 0 < N := Fintype.card_pos
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hβ : ∀ a, ∃ χ : AddChar B ℂ, ∀ χ', fourierWeight g a χ' ≤ fourierWeight g a χ := by
    intro a
    obtain ⟨χ, -, hχ⟩ := Finset.exists_max_image univ (fun χ => fourierWeight g a χ)
      univ_nonempty
    exact ⟨χ, fun χ' => hχ χ' (mem_univ _)⟩
  choose β hβ using hβ
  have hρle : ρ ≤ 𝔼 a, fourierWeight g a (β a) := by
    rw [hρdef, boxMeanSq]
    refine Finset.expect_le_expect fun a _ => ?_
    rw [expect_norm_boxCoeff_sq]
    calc ∑ χ, fourierWeight g a χ ^ 2 ≤ ∑ χ, fourierWeight g a (β a) * fourierWeight g a χ :=
          Finset.sum_le_sum fun χ _ => by
            rw [sq]
            exact mul_le_mul_of_nonneg_right (hβ a χ) (fourierWeight_nonneg _ _ _)
      _ = fourierWeight g a (β a) * ∑ χ, fourierWeight g a χ := by rw [Finset.mul_sum]
      _ ≤ fourierWeight g a (β a) * 1 :=
          mul_le_mul_of_nonneg_left (sum_fourierWeight_le g hg a) (fourierWeight_nonneg _ _ _)
      _ = fourierWeight g a (β a) := mul_one _
  obtain ⟨H, hH⟩ : ∃ H : Finset A, H = univ.filter fun a => ρ / 2 ≤ fourierWeight g a (β a) :=
    ⟨_, rfl⟩
  have hHsum : N * ρ / 2 ≤ ∑ a ∈ H, fourierWeight g a (β a) := by
    have h1 : N * ρ ≤ ∑ a, fourierWeight g a (β a) := by
      rw [Fintype.expect_eq_sum_div_card, le_div_iff₀ hNr] at hρle
      linarith
    rw [← Finset.sum_filter_add_sum_filter_not univ
      (fun a => ρ / 2 ≤ fourierWeight g a (β a)), ← hH] at h1
    have h2 : ∑ a ∈ univ.filter (fun a => ¬ ρ / 2 ≤ fourierWeight g a (β a)),
        fourierWeight g a (β a) ≤ N * (ρ / 2) := by
      calc _ ≤ ∑ _a ∈ univ.filter (fun a => ¬ ρ / 2 ≤ fourierWeight g a (β a)), ρ / 2 :=
            Finset.sum_le_sum fun a ha => (not_le.1 (mem_filter.1 ha).2).le
        _ ≤ ∑ _a : A, ρ / 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
              fun _ _ _ => by positivity
        _ = N * (ρ / 2) := by rw [sum_const, card_univ, nsmul_eq_mul]
    linarith
  have hT : (N * ρ / 2) ^ 4 ≤ N * graphEnergy H β := by
    have h1 : ∑ a ∈ H, fourierWeight g a (β a) ≤ 𝔼 t, ∑ ξ : AddChar A ℂ,
        (𝔼 y, ‖fourierCoeff (verticalDerivative g y t) ξ‖ ^ 2) * ‖∑ a ∈ H, β a t * ξ a‖ := by
      have h2 := congrArg Complex.re (sum_fourierWeight_eq g H β)
      rw [Complex.re_sum] at h2
      simp only [Complex.ofReal_re] at h2
      rw [h2]
      refine (Complex.re_le_norm _).trans ((RCLike.norm_expect_le (K := ℝ)).trans
        (Finset.expect_le_expect fun t _ => ?_))
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun ξ _ => ?_))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Finset.expect_nonneg fun _ _ => sq_nonneg _)]
    have h3 : ∀ t, (∑ ξ : AddChar A ℂ, (𝔼 y, ‖fourierCoeff (verticalDerivative g y t) ξ‖ ^ 2) *
        ‖∑ a ∈ H, β a t * ξ a‖) ^ 4 ≤ ∑ ξ : AddChar A ℂ, ‖∑ a ∈ H, β a t * ξ a‖ ^ 4 := by
      intro t
      refine (sum_mul_pow_four_le _ _ _ (fun _ _ => Finset.expect_nonneg fun _ _ => sq_nonneg _)
        (fun _ _ => norm_nonneg _) (sum_fourierCoeff_verticalDerivative_le g hg t)).trans ?_
      refine Finset.sum_le_sum fun ξ _ => ?_
      refine mul_le_of_le_one_left (by positivity) ?_
      exact (Finset.single_le_sum (f := fun ξ : AddChar A ℂ =>
        𝔼 y, ‖fourierCoeff (verticalDerivative g y t) ξ‖ ^ 2)
        (fun _ _ => Finset.expect_nonneg fun _ _ => sq_nonneg _) (mem_univ ξ)).trans
          (sum_fourierCoeff_verticalDerivative_le g hg t)
    have h0 : 0 ≤ N * ρ / 2 := by positivity
    calc (N * ρ / 2) ^ 4 ≤ (∑ a ∈ H, fourierWeight g a (β a)) ^ 4 := by gcongr
      _ ≤ (𝔼 t, ∑ ξ : AddChar A ℂ, (𝔼 y, ‖fourierCoeff (verticalDerivative g y t) ξ‖ ^ 2) *
          ‖∑ a ∈ H, β a t * ξ a‖) ^ 4 := by
          gcongr
          exact le_trans h0 hHsum
      _ ≤ 𝔼 t, (∑ ξ : AddChar A ℂ, (𝔼 y, ‖fourierCoeff (verticalDerivative g y t) ξ‖ ^ 2) *
          ‖∑ a ∈ H, β a t * ξ a‖) ^ 4 :=
          pow_expect_le_expect_pow _ (fun t => Finset.sum_nonneg fun _ _ =>
            mul_nonneg (Finset.expect_nonneg fun _ _ => sq_nonneg _) (norm_nonneg _)) 4
      _ ≤ 𝔼 t, ∑ ξ : AddChar A ℂ, ‖∑ a ∈ H, β a t * ξ a‖ ^ 4 :=
          Finset.expect_le_expect fun t _ => h3 t
      _ = N * graphEnergy H β := expect_sum_norm_pow_four H β
  set η : ℝ := (ρ / 2) ^ 4 with hη
  have hηpos : 0 < η := by positivity
  have hE : η * N ^ 3 ≤ graphEnergy H β := by
    have h1 : N * (η * N ^ 3) ≤ N * graphEnergy H β := by
      calc N * (η * N ^ 3) = (N * ρ / 2) ^ 4 := by rw [hη]; ring
        _ ≤ _ := hT
    exact le_of_mul_le_mul_left h1 hNr
  obtain ⟨γ, hγ⟩ := exists_large_fiber m (Γ := AddChar B ℂ) hA
    (addChar_eq_zero_of_nsmul_eq_zero m hB) H β N hNpos (card_le_univ _) η hηpos hE
  have hfib : η / 8 * (η ^ 10 / 2 ^ 24) ^ largeFiberExponent m * (ρ / 2) ≤
      𝔼 a, fourierWeight g a γ := by
    rw [Fintype.expect_eq_sum_div_card, le_div_iff₀ hNr]
    calc η / 8 * (η ^ 10 / 2 ^ 24) ^ largeFiberExponent m * (ρ / 2) * N =
          (η / 8 * (η ^ 10 / 2 ^ 24) ^ largeFiberExponent m * N) * (ρ / 2) := by ring
      _ ≤ (#{a ∈ H | β a = γ} : ℝ) * (ρ / 2) := by gcongr
      _ ≤ ∑ a ∈ H.filter (fun a => β a = γ), fourierWeight g a γ := by
          rw [← nsmul_eq_mul]
          refine Finset.card_nsmul_le_sum _ _ _ fun a ha => ?_
          rw [mem_filter] at ha
          have := ha.1
          rw [hH, mem_filter] at this
          rw [← ha.2]
          exact this.2
      _ ≤ ∑ a, fourierWeight g a γ :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
            fun _ _ _ => fourierWeight_nonneg _ _ _
  refine le_trans (le_of_eq ?_) (hfib.trans (expect_fourierWeight g γ))
  rw [hη, pow_add, pow_mul]
  ring

end

end B0056
