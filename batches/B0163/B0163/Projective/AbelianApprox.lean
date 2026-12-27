module

public import B0163.Projective.Abelian

@[expose] public section

namespace B0163

open Matrix Statements

variable {K : Type*} [CommGroup K] [Fintype K]

theorem exists_projective_character [DecidableEq K] (β : NormalisedCocycle K)
    (hβ : ∀ n m, β.α n m = β.α m n) : ∃ χ : K → ℂˣ, ∀ n m, χ n * χ m = β.α n m * χ (n * m) := by
  have hcomm : ∀ n m, regular β n * regular β m = regular β m * regular β n := by
    intro n m
    rw [regular_mul, regular_mul, mul_comm n m, hβ]
  let T : K → Module.End ℂ (K → ℂ) := fun n => Matrix.toLinAlgEquiv' (regular β n)
  have hT : ∀ i j, Commute (T i) (T j) := fun i j => by
    change Matrix.toLinAlgEquiv' (regular β i) * Matrix.toLinAlgEquiv' (regular β j) =
      Matrix.toLinAlgEquiv' (regular β j) * Matrix.toLinAlgEquiv' (regular β i)
    rw [← map_mul, ← map_mul, hcomm]
  obtain ⟨w, -, hw0, hw⟩ := exists_common_eigenvector_of_commute T hT ⊤
    (fun _ _ _ => Submodule.mem_top) top_ne_bot
  choose c hc using hw
  have hTmul : ∀ n m, T n (T m w) = ((β.α n m : ℂˣ) : ℂ) • T (n * m) w := by
    intro n m
    change (Matrix.toLinAlgEquiv' (regular β n) * Matrix.toLinAlgEquiv' (regular β m)) w = _
    rw [← map_mul, regular_mul, map_smul]
    rfl
  have hcm : ∀ n m, c n * c m = (β.α n m : ℂ) * c (n * m) := by
    intro n m
    have h := hTmul n m
    rw [hc m, map_smul, hc n, hc, smul_smul, smul_smul] at h
    rw [mul_comm]
    exact smul_left_injective ℂ hw0 h
  have hc1 : c 1 = 1 := by
    have h := hc 1
    change Matrix.toLinAlgEquiv' (regular β 1) w = _ at h
    rw [regular_one, map_one] at h
    exact smul_left_injective ℂ hw0 (show c 1 • w = (1 : ℂ) • w by rw [one_smul]; exact h.symm)
  have hc0 : ∀ n, c n ≠ 0 := by
    intro n h0
    have h := hcm n n⁻¹
    rw [h0, zero_mul, mul_inv_cancel, hc1, mul_one] at h
    exact Units.ne_zero _ h.symm
  refine ⟨fun n => Units.mk0 (c n) (hc0 n), fun n m => Units.ext ?_⟩
  simp only [Units.val_mul, Units.val_mk0]
  exact hcm n m

def trivialCocycle (K : Type*) [Group K] : NormalisedCocycle K :=
  ⟨fun _ _ => 1, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem isAdmissible_of_symmetric (β : NormalisedCocycle K) (hβ : ∀ n m, β.α n m = β.α m n) :
    IsAdmissible K β 297231 := by
  classical
  obtain ⟨χ, hχ⟩ := exists_projective_character β hβ
  intro n f
  let f₁ : K → GL (Fin n) ℂ := fun x => unitsSmulGL (χ x)⁻¹ (f x)
  have hdef : ∀ x y, defect (trivialCocycle K) f₁ x y = defect β f x y := by
    intro x y
    unfold defect
    have e : (f₁ x : Matrix (Fin n) (Fin n) ℂ) * f₁ y -
        (((trivialCocycle K).α x y : ℂˣ) : ℂ) • (f₁ (x * y) : Matrix (Fin n) (Fin n) ℂ) =
        (((χ x * χ y)⁻¹ : ℂˣ) : ℂ) • ((f x : Matrix (Fin n) (Fin n) ℂ) * f y -
          ((β.α x y : ℂˣ) : ℂ) • (f (x * y) : Matrix (Fin n) (Fin n) ℂ)) := by
      have hc : ((χ (x * y))⁻¹ : ℂˣ) = (χ x * χ y)⁻¹ * β.α x y := by
        rw [hχ, _root_.mul_inv_rev, inv_mul_cancel_right]
      have ha : ((χ x)⁻¹ : ℂˣ) * (χ y)⁻¹ = (χ x * χ y)⁻¹ := by
        rw [_root_.mul_inv_rev, mul_comm]
      change ((((χ x)⁻¹ : ℂˣ) : ℂ) • (f x : Matrix (Fin n) (Fin n) ℂ)) *
          ((((χ y)⁻¹ : ℂˣ) : ℂ) • (f y : Matrix (Fin n) (Fin n) ℂ)) - ((1 : ℂˣ) : ℂ) •
            ((((χ (x * y))⁻¹ : ℂˣ) : ℂ) • (f (x * y) : Matrix (Fin n) (Fin n) ℂ)) = _
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.val_one, one_smul, ← Units.val_mul,
        ha, hc, Units.val_mul, ← smul_smul, ← smul_sub]
    rw [e, rank_smul_of_ne_zero _ (Units.ne_zero _)]
  obtain ⟨f', -, hU1, hU2⟩ := exists_translated_map (trivialCocycle K) f₁
  have hΓ0 : 0 < Fintype.card K := Fintype.card_pos
  have hpos : 0 < Fintype.card K ^ 2 := by positivity
  set S := ∑ g, ∑ l, defect (trivialCocycle K) f₁ g l with hS
  set H := 6 * S / Fintype.card K ^ 2 with hHdef
  have hH_le : ∀ g l, defect (trivialCocycle K) f' g l ≤ H := fun g l =>
    (Nat.le_div_iff_mul_le hpos).2 (by rw [Nat.mul_comm _ (Fintype.card K ^ 2)]; exact hU2 g l)
  let F : Additive K → GL (Fin n) ℂ := fun x => f' (Additive.toMul x)
  have hF : ∀ x y, ((F (x + y) : Matrix (Fin n) (Fin n) ℂ) - F x * F y).rank ≤ H := by
    intro x y
    have h := hH_le (Additive.toMul x) (Additive.toMul y)
    unfold defect at h
    rw [rank_sub_comm]
    simpa [trivialCocycle, F] using h
  have hT : (Nat.card (AddCommGroup.torsion (Additive K)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 Nat.card_pos.ne'
  obtain ⟨ρ, hρ⟩ := fg_abelian_exists_hom_rank_sub_le ℂ (Additive K) hT n H F hF
  let ρ' : K → GL (Fin n) ℂ := fun x =>
    unitsSmulGL (χ x) (ρ (Multiplicative.ofAdd (Additive.ofMul x)))
  have hρ' : IsProjectiveRepresentation β ρ' := by
    intro x y
    change (χ x : ℂ) • (ρ (Multiplicative.ofAdd (Additive.ofMul x)) : Matrix (Fin n) (Fin n) ℂ) *
        ((χ y : ℂ) • (ρ (Multiplicative.ofAdd (Additive.ofMul y)) : Matrix (Fin n) (Fin n) ℂ)) =
      ((β.α x y : ℂˣ) : ℂ) • ((χ (x * y) : ℂ) •
        (ρ (Multiplicative.ofAdd (Additive.ofMul (x * y))) : Matrix (Fin n) (Fin n) ℂ))
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul,
      ← Units.val_mul, ← map_mul, hχ]
    rfl
  refine ⟨n, ρ', 1, hρ', ?_⟩
  have h0 : nullityAddCorank (1 : Matrix (Fin n) (Fin n) ℂ) = 0 := by
    unfold nullityAddCorank
    rw [Matrix.rank_one, Fintype.card_fin, Nat.sub_self, add_zero]
  have hpt : ∀ x, ((ρ' x : Matrix (Fin n) (Fin n) ℂ) * 1 -
      1 * (f x : Matrix (Fin n) (Fin n) ℂ)).rank ≤
        49538 * H + ((f' x : Matrix (Fin n) (Fin n) ℂ) - f₁ x).rank := by
    intro x
    have e : (ρ' x : Matrix (Fin n) (Fin n) ℂ) * 1 - 1 * (f x : Matrix (Fin n) (Fin n) ℂ) =
        ((χ x : ℂˣ) : ℂ) • (((ρ (Multiplicative.ofAdd (Additive.ofMul x)) :
          Matrix (Fin n) (Fin n) ℂ) - f' x) + ((f' x : Matrix (Fin n) (Fin n) ℂ) - f₁ x)) := by
      change (χ x : ℂ) • (ρ (Multiplicative.ofAdd (Additive.ofMul x)) :
          Matrix (Fin n) (Fin n) ℂ) * 1 - 1 * (f x : Matrix (Fin n) (Fin n) ℂ) =
        (χ x : ℂ) • (((ρ (Multiplicative.ofAdd (Additive.ofMul x)) :
          Matrix (Fin n) (Fin n) ℂ) - f' x) + ((f' x : Matrix (Fin n) (Fin n) ℂ) -
            (((χ x)⁻¹ : ℂˣ) : ℂ) • (f x : Matrix (Fin n) (Fin n) ℂ)))
      rw [Matrix.mul_one, Matrix.one_mul, sub_add_sub_cancel, smul_sub, smul_smul,
        ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
    rw [e, rank_smul_of_ne_zero _ (Units.ne_zero _)]
    refine (rank_add_le _ _).trans (Nat.add_le_add_right ?_ _)
    rw [rank_sub_comm]
    exact hρ (Additive.ofMul x)
  have hfR : (Fintype.card K : ℝ) * ∑ x, (((f' x : Matrix (Fin n) (Fin n) ℂ) - f₁ x).rank : ℝ) ≤
      3 * S := by
    have := hU1
    simp only [rank_sub_comm (f₁ _ : Matrix (Fin n) (Fin n) ℂ)] at this
    exact_mod_cast this
  have hsum : ∑ x, (((ρ' x : Matrix (Fin n) (Fin n) ℂ) * 1 -
      1 * (f x : Matrix (Fin n) (Fin n) ℂ)).rank : ℝ) ≤
      Fintype.card K * (49538 * H) +
        ∑ x, (((f' x : Matrix (Fin n) (Fin n) ℂ) - f₁ x).rank : ℝ) := by
    have := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => (Nat.cast_le (α := ℝ)).2 (hpt x)
    push_cast at this
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    exact this
  have hSeq : S = ∑ g, ∑ l, defect β f g l := by
    rw [hS]
    simp only [hdef]
  have havg : averageDefect β f = (S : ℝ) / (Fintype.card K : ℝ) ^ 2 := by
    rw [averageDefect_eq, hSeq]
  have hΓ : (0 : ℝ) < Fintype.card K := by exact_mod_cast hΓ0
  have hΓne : (Fintype.card K : ℝ) ≠ 0 := hΓ.ne'
  have hHR : (H : ℝ) ≤ 6 * (S / (Fintype.card K : ℝ) ^ 2) := by
    rw [hHdef]
    exact (Nat.cast_div_le).trans (le_of_eq (by push_cast; ring))
  rw [h0, havg, Nat.cast_zero, zero_add, div_le_iff₀ hΓ]
  have h3 : ∑ x, (((f' x : Matrix (Fin n) (Fin n) ℂ) - f₁ x).rank : ℝ) ≤
      3 * (S / (Fintype.card K : ℝ) ^ 2) * Fintype.card K := by
    have : (3 : ℝ) * (S / (Fintype.card K : ℝ) ^ 2) * Fintype.card K =
        3 * S / Fintype.card K := by
      field_simp
    rw [this, le_div_iff₀ hΓ]
    linarith
  have h4 : (Fintype.card K : ℝ) * (49538 * H) ≤
      Fintype.card K * (49538 * (6 * (S / (Fintype.card K : ℝ) ^ 2))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hHR (by norm_num)) hΓ.le
  linarith

end B0163
