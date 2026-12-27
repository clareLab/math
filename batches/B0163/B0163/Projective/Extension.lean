module

public import B0163.Projective.Equivariance
public import B0163.Projective.TwistedApprox
public import B0163.Projective.Translation
public import B0163.Projective.DimensionChange
public import B0163.Projective.Composition

@[expose] public section

namespace B0163

open Matrix Statements

theorem rank_le_rank_mul_add {ι : Type*} [Fintype ι] {M n : ℕ} (X : Matrix ι (Fin M) ℂ)
    (J : Matrix (Fin M) (Fin n) ℂ) : X.rank ≤ (X * J).rank + nullityAddCorank J := by
  have h := Matrix.rank_mul_ge X J
  rw [Fintype.card_fin] at h
  unfold nullityAddCorank
  omega

theorem rank_mul_sub_smul_le' {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ℂ)
    (A B C A' B' C' : Matrix ι ι ℂ) :
    (A' * B' - a • C').rank ≤ (A * B - a • C).rank + (A' - A).rank + (B' - B).rank +
      (C' - C).rank := by
  have e : A' * B' - a • C' = (A * B - a • C) + (A' - A) * B' + A * (B' - B) - a • (C' - C) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, smul_sub]
    abel
  rw [e]
  refine (rank_sub_le _ _).trans ?_
  refine Nat.add_le_add ((rank_add_le _ _).trans (Nat.add_le_add ((rank_add_le _ _).trans
    (Nat.add_le_add le_rfl ?_)) (Matrix.rank_mul_le_right _ _))) ?_
  · exact Matrix.rank_mul_le_left _ _
  · by_cases ha : a = 0
    · rw [ha, zero_smul, Matrix.rank_zero]
      exact Nat.zero_le _
    · rw [rank_smul_of_ne_zero _ ha]

variable {G : Type*} [Group G] [Fintype G]

theorem averageDefect_eq (α : NormalisedCocycle G) {n : ℕ} (f : G → GL (Fin n) ℂ) :
    averageDefect α f = ((∑ g, ∑ l, defect α f g l : ℕ) : ℝ) / (Fintype.card G : ℝ) ^ 2 := by
  unfold averageDefect defect
  push_cast
  rfl

theorem submatrix_smul_apply {ι κ ρ ρ' : Type*} (z : ℂ) (A : Matrix ι κ ℂ) (e₁ : ρ → ι)
    (e₂ : ρ' → κ) : (z • A).submatrix e₁ e₂ = z • A.submatrix e₁ e₂ :=
  rfl

theorem submatrix_mul_eq {ι κ ρ ρ' : Type*} [Fintype κ] (A : Matrix ι κ ℂ) (B : Matrix κ ρ ℂ)
    (e : ρ' → ι) : A.submatrix e (Equiv.refl κ) * B = (A * B).submatrix e (Equiv.refl ρ) := by
  ext i j
  simp [Matrix.mul_apply]

theorem isAdmissible_extension (N : Subgroup G) [N.Normal] (α : NormalisedCocycle G)
    (C_N C_H : ℝ) (hCN : 1 ≤ C_N) (hCH : 1 ≤ C_H) {iN : Fintype N}
    (hN : IsAdmissible N (α.restrict N) C_N)
    (hH : ∀ S : Subgroup G, N ≤ S → (IsIsotropic N α → FixesProjectiveCharacter N S α) →
      ∀ (_ : Fintype (imageSubgroup N S)) (β : NormalisedCocycle (imageSubgroup N S)),
        IsAdmissible (imageSubgroup N S) β C_H) :
    IsAdmissible G α (20000 * C_N * C_H) := by
  classical
  intro n f
  obtain ⟨f', -, hU1, hU2⟩ := exists_translated_map α f
  have hΓ0 : 0 < Fintype.card G := Fintype.card_pos
  have hpos : 0 < Fintype.card G ^ 2 := by positivity
  set S := ∑ g, ∑ l, defect α f g l with hS
  set H := 6 * S / Fintype.card G ^ 2 with hHdef
  have hH_le : ∀ g l, defect α f' g l ≤ H := fun g l =>
    (Nat.le_div_iff_mul_le hpos).2 (by rw [Nat.mul_comm _ (Fintype.card G ^ 2)]; exact hU2 g l)
  let fN : N → GL (Fin n) ℂ := fun x => f' x
  obtain ⟨M, σ, J₀, hσ, hJ₀⟩ := hN n fN
  have hfN : ∀ x y : N, ((fN x : Matrix (Fin n) (Fin n) ℂ) * fN y -
      (((α.restrict N).α x y : ℂˣ) : ℂ) • (fN (x * y) : Matrix (Fin n) (Fin n) ℂ)).rank ≤ H :=
    fun x y => hH_le x y
  have hν0 : 0 < Fintype.card N := Fintype.card_pos
  have hνR : (0 : ℝ) < Fintype.card N := by exact_mod_cast hν0
  have havgN : averageDefect (α.restrict N) fN ≤ H := by
    unfold averageDefect
    rw [div_le_iff₀ (by positivity)]
    have h := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => Finset.sum_le_sum
      fun y (_ : y ∈ Finset.univ) => (Nat.cast_le (α := ℝ)).2 (hfN x y)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    calc _ ≤ _ := h
      _ = _ := by ring
  set e₀ := nullityAddCorank J₀ with he₀
  set E₀ := ∑ x : N, ((σ x : Matrix (Fin M) (Fin M) ℂ) * J₀ -
    J₀ * (fN x : Matrix (Fin n) (Fin n) ℂ)).rank with hE₀
  have hE : (e₀ : ℝ) + (E₀ : ℝ) / Fintype.card N ≤ C_N * H := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left havgN (by linarith))
    have hEc : (E₀ : ℝ) = ∑ x : N, (((σ x : Matrix (Fin M) (Fin M) ℂ) * J₀ -
        J₀ * (fN x : Matrix (Fin n) (Fin n) ℂ)).rank : ℝ) := by
      rw [hE₀]
      push_cast
      rfl
    rw [hEc]
    exact hJ₀
  set p := (2 * E₀ + Fintype.card N * H) / Fintype.card N with hpdef
  have hp : ∀ x : N, ((σ x : Matrix (Fin M) (Fin M) ℂ) * J₀ -
      J₀ * (fN x : Matrix (Fin n) (Fin n) ℂ)).rank ≤ p := fun x =>
    (Nat.le_div_iff_mul_le hν0).2 (by
      rw [Nat.mul_comm _ (Fintype.card N)]
      exact card_mul_rank_intertwining_le (α.restrict N) σ hσ J₀ fN H hfN x)
  have hνne : (Fintype.card N : ℝ) ≠ 0 := hνR.ne'
  have hpR : (p : ℝ) ≤ 2 * (E₀ / Fintype.card N) + H := by
    refine (Nat.cast_div_le).trans (le_of_eq ?_)
    push_cast
    field_simp
  obtain ⟨v, hv1, hv2⟩ := exists_dimension_change α J₀ f' H hH_le
  have hclose : ∀ x : N, ((v x : Matrix (Fin M) (Fin M) ℂ) -
      (σ x : Matrix (Fin M) (Fin M) ℂ)).rank ≤ 3 * e₀ + p := by
    intro x
    have h1 := rank_le_rank_mul_add ((v x : Matrix (Fin M) (Fin M) ℂ) -
      (σ x : Matrix (Fin M) (Fin M) ℂ)) J₀
    have e : ((v x : Matrix (Fin M) (Fin M) ℂ) - (σ x : Matrix (Fin M) (Fin M) ℂ)) * J₀ =
        ((v x : Matrix (Fin M) (Fin M) ℂ) * J₀ - J₀ * (f' x : Matrix (Fin n) (Fin n) ℂ)) -
          ((σ x : Matrix (Fin M) (Fin M) ℂ) * J₀ - J₀ * (fN x : Matrix (Fin n) (Fin n) ℂ)) := by
      rw [Matrix.sub_mul]
      change _ = (_ - J₀ * (f' x : Matrix (Fin n) (Fin n) ℂ)) -
        (_ - J₀ * (f' x : Matrix (Fin n) (Fin n) ℂ))
      abel
    rw [e] at h1
    have h2 := rank_sub_le ((v x : Matrix (Fin M) (Fin M) ℂ) * J₀ -
      J₀ * (f' x : Matrix (Fin n) (Fin n) ℂ))
      ((σ x : Matrix (Fin M) (Fin M) ℂ) * J₀ - J₀ * (fN x : Matrix (Fin n) (Fin n) ℂ))
    have h3 := hv1 x
    have h4 := hp x
    omega
  let v' : G → GL (Fin M) ℂ := fun g => if h : g ∈ N then σ ⟨g, h⟩ else v g
  have hv'N : ∀ g (h : g ∈ N), v' g = σ ⟨g, h⟩ := fun g h => by simp only [v', dite_eq_left h]
  have hv'O : ∀ g, g ∉ N → v' g = v g := fun g h => by simp only [v', dite_eq_right h]
  have hv'close : ∀ g, ((v' g : Matrix (Fin M) (Fin M) ℂ) - v g).rank ≤ 3 * e₀ + p := by
    intro g
    by_cases h : g ∈ N
    · rw [hv'N g h, rank_sub_comm]
      exact hclose ⟨g, h⟩
    · rw [hv'O g h, sub_self, Matrix.rank_zero]
      exact Nat.zero_le _
  have hv'rep : ∀ n ∈ N, ∀ m ∈ N, (v' n : Matrix (Fin M) (Fin M) ℂ) * v' m =
      ((α.α n m : ℂˣ) : ℂ) • (v' (n * m) : Matrix (Fin M) (Fin M) ℂ) := by
    intro x hx y hy
    rw [hv'N x hx, hv'N y hy, hv'N _ (N.mul_mem hx hy)]
    exact hσ ⟨x, hx⟩ ⟨y, hy⟩
  set Δ := 4 * e₀ + H + 3 * (3 * e₀ + p) with hΔdef
  have hΔ : ∀ g l, ((v' g : Matrix (Fin M) (Fin M) ℂ) * v' l -
      ((α.α g l : ℂˣ) : ℂ) • (v' (g * l) : Matrix (Fin M) (Fin M) ℂ)).rank ≤ Δ := by
    intro g l
    have h1 := rank_mul_sub_smul_le' ((α.α g l : ℂˣ) : ℂ) (v g : Matrix (Fin M) (Fin M) ℂ) (v l)
      (v (g * l)) (v' g) (v' l) (v' (g * l))
    have h2 := hv2 g l
    have h3 := hv'close g
    have h4 := hv'close l
    have h5 := hv'close (g * l)
    omega
  have hJv' : ∀ g, ((v' g : Matrix (Fin M) (Fin M) ℂ) * J₀ -
      J₀ * (f' g : Matrix (Fin n) (Fin n) ℂ)).rank ≤ 2 * e₀ + p := by
    intro g
    by_cases h : g ∈ N
    · rw [hv'N g h]
      exact le_trans (hp ⟨g, h⟩) (Nat.le_add_left _ _)
    · rw [hv'O g h]
      exact le_trans (hv1 g) (Nat.le_add_right _ _)
  obtain ⟨u, hua, hub', huc⟩ := exists_equivariant_family (N := N) α v' hv'rep Δ hΔ
  have hub : ∀ g, ∀ m ∈ N, u g * v' m = ((conjugateScalar α g m : ℂˣ) : ℂ) •
      ((v' (g * m * g⁻¹) : Matrix (Fin M) (Fin M) ℂ) * u g) := by
    intro g m hm
    rw [hua g m hm, hub' g (g * m * g⁻¹) (‹N.Normal›.conj_mem m hm g), smul_smul,
      show g * m * g⁻¹ * g = g * m by group, ← Units.val_mul, conjugateScalar_mul_cocycle]
  have hdef : ∀ g l, (u g * u l - ((α.α g l : ℂˣ) : ℂ) • u (g * l)).rank ≤ 16 * Δ := by
    intro g l
    have h1 := rank_mul_sub_smul_le' ((α.α g l : ℂˣ) : ℂ) (v' g : Matrix (Fin M) (Fin M) ℂ)
      (v' l) (v' (g * l)) (u g) (u l) (u (g * l))
    have h2 := hΔ g l
    have h3 := huc g
    have h4 := huc l
    have h5 := huc (g * l)
    omega
  have hnul : ∀ g, nullityAddCorank' (u g) ≤ 10 * Δ := by
    intro g
    have h1 := rank_add_le (u g) ((v' g : Matrix (Fin M) (Fin M) ℂ) - u g)
    rw [add_sub_cancel, Matrix.rank_unit, Fintype.card_fin] at h1
    have h2 := huc g
    rw [rank_sub_comm] at h2
    unfold nullityAddCorank'
    rw [Fintype.card_fin]
    omega
  obtain ⟨Z, iZ, dZ, U, J₁, hU1', hUm, hcost⟩ :=
    exists_twisted_approx (N := N) v' hv'rep u hua hub C_H hCH hH
  let eZ := Fintype.equivFin Z
  let ρ : G → GL (Fin (Fintype.card Z)) ℂ := fun g =>
    ⟨(U g).submatrix eZ.symm eZ.symm,
      (((α.α g g⁻¹)⁻¹ : ℂˣ) : ℂ) • (U g⁻¹).submatrix eZ.symm eZ.symm, by
        rw [Matrix.mul_smul, Matrix.submatrix_mul_equiv, hUm, mul_inv_cancel, hU1',
          submatrix_smul_apply, Matrix.submatrix_one_equiv, smul_smul, ← Units.val_mul,
          inv_mul_cancel, Units.val_one, one_smul], by
        rw [Matrix.smul_mul, Matrix.submatrix_mul_equiv, hUm, inv_mul_cancel, hU1',
          submatrix_smul_apply, Matrix.submatrix_one_equiv, smul_smul, ← Units.val_mul,
          NormalisedCocycle.inv_left_eq, inv_mul_cancel, Units.val_one, one_smul]⟩
  have hρv : ∀ g, (ρ g : Matrix (Fin (Fintype.card Z)) (Fin (Fintype.card Z)) ℂ) =
      (U g).submatrix eZ.symm eZ.symm := fun g => rfl
  have hρ : IsProjectiveRepresentation α ρ := by
    intro g h
    rw [hρv, hρv, hρv, Matrix.submatrix_mul_equiv, hUm, submatrix_smul_apply]
  let J : Matrix (Fin (Fintype.card Z)) (Fin n) ℂ := (J₁ * J₀).submatrix eZ.symm (Equiv.refl _)
  refine ⟨Fintype.card Z, ρ, J, hρ, ?_⟩
  have hJe : nullityAddCorank J ≤ nullityAddCorank' J₁ + e₀ := by
    have h1 := nullityAddCorank'_mul_le J₁ J₀
    have hrJ : J.rank = (J₁ * J₀).rank := Matrix.rank_submatrix _ _ _
    have h2 : nullityAddCorank J = nullityAddCorank' (J₁ * J₀) := by
      unfold nullityAddCorank nullityAddCorank'
      simp only [hrJ, Fintype.card_fin]
    have h3 : nullityAddCorank' J₀ = e₀ := by
      rw [he₀]
      unfold nullityAddCorank nullityAddCorank'
      simp only [Fintype.card_fin]
    omega
  have hrk : ∀ g, ((ρ g : Matrix (Fin (Fintype.card Z)) (Fin (Fintype.card Z)) ℂ) * J -
      J * (f g : Matrix (Fin n) (Fin n) ℂ)).rank ≤ (U g * J₁ - J₁ * u g).rank +
        (u g - (v' g : Matrix (Fin M) (Fin M) ℂ)).rank + ((v' g : Matrix (Fin M) (Fin M) ℂ) * J₀ -
          J₀ * (f' g : Matrix (Fin n) (Fin n) ℂ)).rank +
        ((f' g : Matrix (Fin n) (Fin n) ℂ) - (f g : Matrix (Fin n) (Fin n) ℂ)).rank := by
    intro g
    have e1 : (ρ g : Matrix (Fin (Fintype.card Z)) (Fin (Fintype.card Z)) ℂ) * J -
        J * (f g : Matrix (Fin n) (Fin n) ℂ) =
        (U g * (J₁ * J₀) - J₁ * J₀ * (f g : Matrix (Fin n) (Fin n) ℂ)).submatrix eZ.symm
          (Equiv.refl _) := by
      rw [hρv]
      change (U g).submatrix eZ.symm eZ.symm * (J₁ * J₀).submatrix eZ.symm (Equiv.refl _) -
        (J₁ * J₀).submatrix eZ.symm (Equiv.refl _) * (f g : Matrix (Fin n) (Fin n) ℂ) = _
      rw [Matrix.submatrix_mul_equiv, submatrix_mul_eq]
      rfl
    have e2 : U g * (J₁ * J₀) - J₁ * J₀ * (f g : Matrix (Fin n) (Fin n) ℂ) =
        (U g * J₁ - J₁ * u g) * J₀ + J₁ * ((u g - (v' g : Matrix (Fin M) (Fin M) ℂ)) * J₀) +
          J₁ * ((v' g : Matrix (Fin M) (Fin M) ℂ) * J₀ - J₀ * (f' g : Matrix (Fin n) (Fin n) ℂ)) +
          J₁ * J₀ * ((f' g : Matrix (Fin n) (Fin n) ℂ) - (f g : Matrix (Fin n) (Fin n) ℂ)) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      abel
    rw [e1, Matrix.rank_submatrix, e2]
    refine (rank_add_le _ _).trans (Nat.add_le_add ((rank_add_le _ _).trans (Nat.add_le_add
      ((rank_add_le _ _).trans (Nat.add_le_add (Matrix.rank_mul_le_left _ _) ?_)) ?_)) ?_)
    · exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_left _ _)
    · exact Matrix.rank_mul_le_right _ _
    · exact Matrix.rank_mul_le_right _ _
  set Γ : ℝ := (Fintype.card G : ℝ) with hΓ
  have hΓpos : 0 < Γ := by rw [hΓ]; exact_mod_cast hΓ0
  have hΓne : Γ ≠ 0 := hΓpos.ne'
  set h : ℝ := (S : ℝ) / Γ ^ 2 with hh
  have hh0 : 0 ≤ h := by positivity
  have hSΓ : (S : ℝ) / Γ = Γ * h := by
    rw [hh]
    field_simp
  have havg : averageDefect α f = h := by
    rw [averageDefect_eq, hh, hS]
  have hHR : (H : ℝ) ≤ 6 * h := by
    rw [hh, hHdef]
    refine (Nat.cast_div_le).trans (le_of_eq ?_)
    push_cast
    rw [hΓ]
    ring
  have hfR : Γ * ∑ g, (((f' g : Matrix (Fin n) (Fin n) ℂ) -
      (f g : Matrix (Fin n) (Fin n) ℂ)).rank : ℝ) ≤ 3 * S := by
    have := hU1
    simp only [rank_sub_comm (f _ : Matrix (Fin n) (Fin n) ℂ)] at this
    rw [hΓ]
    exact_mod_cast this
  have hE0 : (0 : ℝ) ≤ E₀ / Fintype.card N := by positivity
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  have hHC : (H : ℝ) ≤ C_N * H := le_mul_of_one_le_left hH0 hCN
  have k1 : (Δ : ℝ) ≤ 17 * C_N * H := by
    rw [hΔdef]
    push_cast
    linarith
  have k2 : (3 * e₀ + p : ℝ) ≤ 4 * C_N * H := by linarith
  have hcE : ∑ g, (nullityAddCorank' (u g) : ℝ) ≤ Γ * (10 * Δ) := by
    have := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) =>
      (Nat.cast_le (α := ℝ)).2 (hnul g)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    push_cast at this
    rw [hΓ]
    exact this
  have hcD : ∑ g, ∑ l, ((u g * u l - ((α.α g l : ℂˣ) : ℂ) • u (g * l)).rank : ℝ) ≤
      Γ * (Γ * (16 * Δ)) := by
    have := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) => Finset.sum_le_sum
      fun l (_ : l ∈ Finset.univ) => (Nat.cast_le (α := ℝ)).2 (hdef g l)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    push_cast at this
    rw [hΓ]
    exact this
  have hcost' : Γ * nullityAddCorank' J₁ + ∑ g, ((U g * J₁ - J₁ * u g).rank : ℝ) ≤
      182 * C_H * Γ * Δ := by
    refine hcost.trans ?_
    have : (∑ g, ∑ l, ((u g * u l - ((α.α g l : ℂˣ) : ℂ) • u (g * l)).rank : ℝ)) /
        Γ ≤ Γ * (16 * Δ) := by
      rw [div_le_iff₀ hΓpos]
      linarith
    have hC0 : 0 ≤ 7 * C_H := by linarith
    have := mul_le_mul_of_nonneg_left (add_le_add hcE this) hC0
    linarith
  have hsum2 : ∑ g, ((u g - (v' g : Matrix (Fin M) (Fin M) ℂ)).rank : ℝ) ≤ Γ * (5 * Δ) := by
    have := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) =>
      (Nat.cast_le (α := ℝ)).2 (huc g)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    push_cast at this
    rw [hΓ]
    exact this
  have hsum3 : ∑ g, (((v' g : Matrix (Fin M) (Fin M) ℂ) * J₀ -
      J₀ * (f' g : Matrix (Fin n) (Fin n) ℂ)).rank : ℝ) ≤ Γ * (2 * e₀ + p) := by
    have := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) =>
      (Nat.cast_le (α := ℝ)).2 (hJv' g)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    push_cast at this
    rw [hΓ]
    exact this
  have hX : ∑ g, (((ρ g : Matrix (Fin (Fintype.card Z)) (Fin (Fintype.card Z)) ℂ) * J -
      J * (f g : Matrix (Fin n) (Fin n) ℂ)).rank : ℝ) ≤
      ∑ g, ((U g * J₁ - J₁ * u g).rank : ℝ) + Γ * (5 * Δ) + Γ * (2 * e₀ + p) + 3 * Γ * h := by
    have h1 := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) =>
      (Nat.cast_le (α := ℝ)).2 (hrk g)
    push_cast at h1
    simp only [Finset.sum_add_distrib] at h1
    have h2 : ∑ g, (((f' g : Matrix (Fin n) (Fin n) ℂ) -
        (f g : Matrix (Fin n) (Fin n) ℂ)).rank : ℝ) ≤ 3 * Γ * h := by
      have : ∑ g, (((f' g : Matrix (Fin n) (Fin n) ℂ) -
          (f g : Matrix (Fin n) (Fin n) ℂ)).rank : ℝ) ≤ 3 * S / Γ := by
        rw [le_div_iff₀ hΓpos]
        linarith
      rw [mul_div_assoc, hSΓ] at this
      linarith
    linarith
  have hJeR : (nullityAddCorank J : ℝ) ≤ nullityAddCorank' J₁ + e₀ := by exact_mod_cast hJe
  rw [havg]
  have m1 : C_H * Δ ≤ C_H * (17 * C_N * H) := mul_le_mul_of_nonneg_left k1 (by linarith)
  have m2 : C_H * (C_N * H) ≤ C_H * (C_N * (6 * h)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hHR (by linarith)) (by linarith)
  have m3 : C_N * H ≤ C_N * (6 * h) := mul_le_mul_of_nonneg_left hHR (by linarith)
  have m4 : C_N * h ≤ C_N * h * C_H := le_mul_of_one_le_right (mul_nonneg (by linarith) hh0) hCH
  have m5 : h ≤ C_N * h := le_mul_of_one_le_left hh0 hCN
  have hfin : Γ * nullityAddCorank J + ∑ g, (((ρ g : Matrix (Fin (Fintype.card Z))
      (Fin (Fintype.card Z)) ℂ) * J - J * (f g : Matrix (Fin n) (Fin n) ℂ)).rank : ℝ) ≤
      Γ * (20000 * C_N * C_H * h) := by
    have q1 : Γ * (C_H * Δ) ≤ Γ * (C_H * (17 * C_N * H)) := mul_le_mul_of_nonneg_left m1 hΓpos.le
    have q2 : Γ * (C_H * (C_N * H)) ≤ Γ * (C_H * (C_N * (6 * h))) :=
      mul_le_mul_of_nonneg_left m2 hΓpos.le
    have q3 : Γ * (C_N * H) ≤ Γ * (C_N * (6 * h)) := mul_le_mul_of_nonneg_left m3 hΓpos.le
    have q4 : Γ * (C_N * h) ≤ Γ * (C_N * h * C_H) := mul_le_mul_of_nonneg_left m4 hΓpos.le
    have q5 : Γ * h ≤ Γ * (C_N * h) := mul_le_mul_of_nonneg_left m5 hΓpos.le
    have q6 : Γ * Δ ≤ Γ * (17 * C_N * H) := mul_le_mul_of_nonneg_left k1 hΓpos.le
    have q7 : Γ * (3 * e₀ + p) ≤ Γ * (4 * C_N * H) := mul_le_mul_of_nonneg_left k2 hΓpos.le
    have q9 : 0 ≤ Γ * (C_N * h * C_H) :=
      mul_nonneg hΓpos.le (mul_nonneg (mul_nonneg (by linarith) hh0) (by linarith))
    have q8 : Γ * nullityAddCorank J ≤ Γ * (nullityAddCorank' J₁ + e₀) :=
      mul_le_mul_of_nonneg_left hJeR hΓpos.le
    linarith
  rw [div_eq_mul_inv]
  have := mul_le_mul_of_nonneg_left hfin (inv_nonneg.2 hΓpos.le)
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hΓpos.ne', one_mul, ← mul_assoc,
    inv_mul_cancel₀ hΓpos.ne', one_mul] at this
  linarith

end B0163
