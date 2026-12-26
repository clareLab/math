module

public import B0139.Coupling.Recovery

@[expose] public section

namespace B0139

open Finset Real Statements

variable {n q : ℕ} (P : (Fin n → Fin q) × (Fin n → Fin q) → ℝ) (σ : Equiv.Perm (Fin n))

def matchMass (Q : (Fin n → Equiv.Perm (Fin q)) → ℝ) (x y : Fin n → Fin q) : ℝ :=
  ∑ τ ∈ univ.filter (fun τ : Fin n → Equiv.Perm (Fin q) => ∀ i, τ i (x i) = y (σ i)), Q τ

noncomputable def tableFactor (S : Finset (Fin n)) (t₁ : ↥Sᶜᶜ → Fin q × Fin q)
    (t₂ : ↥Sᶜ → Fin q × Fin q) (i : Fin n) (p : Equiv.Perm (Fin q)) : ℝ :=
  if i ∈ S then tableLaw P σ S t₂ i p else tableLaw P σ Sᶜ t₁ i p

noncomputable def fullTableLaw (S : Finset (Fin n)) (τ : Fin n → Equiv.Perm (Fin q)) : ℝ :=
  ∑ t₁, ∑ t₂, law P (blockValue σ Sᶜᶜ) t₁ * law P (blockValue σ Sᶜ) t₂ *
    ∏ i, tableFactor P σ S t₁ t₂ i (τ i)

theorem fullTableLaw_nonneg (hP : ∀ ω, 0 ≤ P ω) (S : Finset (Fin n))
    (τ : Fin n → Equiv.Perm (Fin q)) : 0 ≤ fullTableLaw P σ S τ :=
  sum_nonneg fun t₁ _ => sum_nonneg fun t₂ _ => mul_nonneg (mul_nonneg (law_nonneg hP _ _)
    (law_nonneg hP _ _)) (prod_nonneg fun i _ => by
      unfold tableFactor
      split_ifs
      · exact tableLaw_nonneg P σ S t₂ i (τ i)
      · exact tableLaw_nonneg P σ Sᶜ t₁ i (τ i))

theorem sum_fullTableLaw (hP : IsLaw P) (S : Finset (Fin n)) :
    ∑ τ, fullTableLaw P σ S τ = 1 := by
  have hinner : ∀ t₁ t₂, ∑ τ : Fin n → Equiv.Perm (Fin q),
      ∏ i, tableFactor P σ S t₁ t₂ i (τ i) = 1 := by
    intro t₁ t₂
    rw [← Fintype.prod_sum (fun i p => tableFactor P σ S t₁ t₂ i p)]
    refine prod_eq_one fun i _ => ?_
    unfold tableFactor
    split_ifs
    · exact sum_tableLaw P σ S t₂ i
    · exact sum_tableLaw P σ Sᶜ t₁ i
  have h2 : ∀ t₁, ∑ τ : Fin n → Equiv.Perm (Fin q), ∑ t₂, law P (blockValue σ Sᶜᶜ) t₁ *
      law P (blockValue σ Sᶜ) t₂ * ∏ i, tableFactor P σ S t₁ t₂ i (τ i) =
        ∑ t₂, law P (blockValue σ Sᶜᶜ) t₁ * law P (blockValue σ Sᶜ) t₂ := by
    intro t₁
    rw [sum_comm]
    exact sum_congr rfl fun t₂ _ => by rw [← mul_sum, hinner, mul_one]
  unfold fullTableLaw
  rw [sum_comm, sum_congr rfl fun t₁ _ => h2 t₁, ← sum_mul_sum, sum_law, sum_law, hP.2, one_mul]

theorem matchMass_fullTableLaw (S : Finset (Fin n)) (x y : Fin n → Fin q) :
    matchMass σ (fullTableLaw P σ S) x y =
      halfMatchWeight P σ Sᶜ (blockValue σ Sᶜ (x, y)) *
        halfMatchWeight P σ S (blockValue σ S (x, y)) := by
  set A : Fin n → Finset (Equiv.Perm (Fin q)) := fun i =>
    univ.filter (fun p : Equiv.Perm (Fin q) => p (x i) = y (σ i))
  have hset : univ.filter (fun τ : Fin n → Equiv.Perm (Fin q) => ∀ i, τ i (x i) = y (σ i)) =
      Fintype.piFinset A := by
    ext τ
    simp [A, Fintype.mem_piFinset]
  have hprod : ∀ t₁ t₂, ∑ τ ∈ Fintype.piFinset A, ∏ i, tableFactor P σ S t₁ t₂ i (τ i) =
      condWeight P σ S t₂ (blockValue σ S (x, y)) *
        condWeight P σ Sᶜ t₁ (blockValue σ Sᶜ (x, y)) := by
    intro t₁ t₂
    rw [← prod_univ_sum A (fun i p => tableFactor P σ S t₁ t₂ i p)]
    have e : ∀ i, ∑ p ∈ A i, tableFactor P σ S t₁ t₂ i p =
        if i ∈ S then matchWeight P σ S t₂ i (x i) (y (σ i))
        else matchWeight P σ Sᶜ t₁ i (x i) (y (σ i)) := by
      intro i
      unfold tableFactor
      split_ifs <;> rfl
    rw [prod_congr rfl fun i _ => e i, prod_ite]
    have e1 : univ.filter (fun i => i ∈ S) = S := by
      ext i
      simp
    have e2 : univ.filter (fun i => ¬ i ∈ S) = Sᶜ := by
      ext i
      simp
    rw [e1, e2]
    unfold condWeight
    rw [← prod_coe_sort S, ← prod_coe_sort Sᶜ]
    rfl
  have h2 : ∀ t₁, ∑ τ ∈ Fintype.piFinset A, ∑ t₂, law P (blockValue σ Sᶜᶜ) t₁ *
      law P (blockValue σ Sᶜ) t₂ * ∏ i, tableFactor P σ S t₁ t₂ i (τ i) =
        ∑ t₂, law P (blockValue σ Sᶜᶜ) t₁ * law P (blockValue σ Sᶜ) t₂ *
          (condWeight P σ S t₂ (blockValue σ S (x, y)) *
            condWeight P σ Sᶜ t₁ (blockValue σ Sᶜ (x, y))) := by
    intro t₁
    rw [sum_comm]
    exact sum_congr rfl fun t₂ _ => by rw [← mul_sum, hprod]
  unfold matchMass fullTableLaw halfMatchWeight
  rw [hset, sum_comm, sum_congr rfl fun t₁ _ => h2 t₁, sum_mul_sum]
  refine sum_congr rfl fun t₁ _ => sum_congr rfl fun t₂ _ => ?_
  ring

theorem matchMass_fullTableLaw_pos (hP : ∀ ω, 0 ≤ P ω) (S : Finset (Fin n)) (x y : Fin n → Fin q)
    (h0 : 0 < P (x, y)) : 0 < matchMass σ (fullTableLaw P σ S) x y := by
  rw [matchMass_fullTableLaw]
  exact mul_pos (halfMatchWeight_pos P σ Sᶜ hP (x, y) h0) (halfMatchWeight_pos P σ S hP (x, y) h0)

theorem sum_neg_log_matchMass_le (hU : IsUniformCoupling q n P) (hq : 1 ≤ q) (S : Finset (Fin n)) :
    ∑ ω, P ω * -log (matchMass σ (fullTableLaw P σ S) ω.1 ω.2) ≤
      2 * (blockEntropy P σ (S.disjSum S) + blockEntropy P σ (Sᶜ.disjSum Sᶜ) -
        blockEntropy P σ (univ.disjSum univ)) +
      ∑ i ∈ Sᶜ, coordinateTerm P σ S i + ∑ i ∈ S, coordinateTerm P σ Sᶜ i := by
  have hP := isLaw_of_isUniformCoupling hU hq
  have h1 := sum_neg_log_halfMatchWeight_le P σ Sᶜ hU hq
  have h2 := sum_neg_log_halfMatchWeight_le P σ S hU hq
  rw [compl_compl] at h1
  have e : ∑ ω, P ω * -log (matchMass σ (fullTableLaw P σ S) ω.1 ω.2) =
      ∑ ω, P ω * -log (halfMatchWeight P σ Sᶜ (blockValue σ Sᶜ ω)) +
        ∑ ω, P ω * -log (halfMatchWeight P σ S (blockValue σ S ω)) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun ω _ => ?_
    rw [matchMass_fullTableLaw]
    rcases (hP.1 ω).eq_or_lt with h0 | h0
    · rw [← h0]
      ring
    · rw [log_mul (halfMatchWeight_pos P σ Sᶜ hP.1 ω h0).ne'
        (halfMatchWeight_pos P σ S hP.1 ω h0).ne']
      ring
  rw [e]
  linarith

theorem exists_table_law (hU : IsUniformCoupling q n P) (hq : 1 ≤ q) :
    ∃ Q : (Fin n → Equiv.Perm (Fin q)) → ℝ, IsProbability Q ∧
      (∀ x y, 0 < P (x, y) → 0 < matchMass σ Q x y) ∧
      ∑ ω, P ω * -log (matchMass σ Q ω.1 ω.2) ≤ 12 * ((∑ S, condEntropyExcess P σ S) / 2 ^ n) := by
  have hP := isLaw_of_isUniformCoupling hU hq
  set F : Finset (Fin n) → ℝ := fun S => ∑ ω, P ω * -log (matchMass σ (fullTableLaw P σ S) ω.1 ω.2)
  obtain ⟨S₀, -, hS₀⟩ := exists_min_image univ F univ_nonempty
  refine ⟨fullTableLaw P σ S₀, ⟨fullTableLaw_nonneg P σ hP.1 S₀, sum_fullTableLaw P σ hP S₀⟩,
    fun x y h0 => matchMass_fullTableLaw_pos P σ hP.1 S₀ x y h0, ?_⟩
  have hsum : ∑ S, F S ≤ 12 * ∑ S, condEntropyExcess P σ S := by
    have hb := sum_le_sum fun S (_ : S ∈ univ) => sum_neg_log_matchMass_le P σ hU hq S
    have hm := sum_mutualInformation_le hU hq σ
    have hl := sum_coordinateTerm_le hU hq σ
    have hc : ∑ S : Finset (Fin n), ∑ i ∈ S, coordinateTerm P σ Sᶜ i =
        ∑ S : Finset (Fin n), ∑ i ∈ Sᶜ, coordinateTerm P σ S i := by
      have := B0034.sum_compl_eq (fun S : Finset (Fin n) => ∑ i ∈ Sᶜ, coordinateTerm P σ S i)
      simp only [compl_compl] at this
      exact this
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, hc] at hb
    linarith
  have hmin : (2 : ℝ) ^ n * F S₀ ≤ ∑ S, F S := by
    have := sum_le_sum fun S (_ : S ∈ univ) => hS₀ S (mem_univ S)
    rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul] at this
    push_cast at this
    linarith
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  change F S₀ ≤ _
  rw [mul_div_assoc', le_div_iff₀ h2n]
  linarith

end B0139
