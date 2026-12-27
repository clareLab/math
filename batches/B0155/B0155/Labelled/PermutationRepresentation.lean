module

public import B0155.Chain.SpectralGap
public import B0118.Comparison.InterchangeComparison
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

namespace B0155

open Matrix Finset
open scoped ComplexOrder

noncomputable section

variable {n : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y]

def permutationMatrix (α : Equiv.Perm (Fin n) →* Equiv.Perm Y) (g : Equiv.Perm (Fin n)) :
    Matrix Y Y ℂ :=
  fun y y' => if y' = (α g).symm y then 1 else 0

theorem permutationMatrix_mulVec (α : Equiv.Perm (Fin n) →* Equiv.Perm Y)
    (g : Equiv.Perm (Fin n)) (v : Y → ℂ) (y : Y) :
    (permutationMatrix α g *ᵥ v) y = v ((α g).symm y) := by
  simp [Matrix.mulVec, dotProduct, permutationMatrix]

theorem permutationMatrix_mul (α : Equiv.Perm (Fin n) →* Equiv.Perm Y)
    (g h : Equiv.Perm (Fin n)) :
    permutationMatrix α (g * h) = permutationMatrix α g * permutationMatrix α h := by
  ext y y''
  rw [Matrix.mul_apply]
  simp only [permutationMatrix, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, map_mul]
  rfl

theorem permutationMatrix_mem_unitaryGroup (α : Equiv.Perm (Fin n) →* Equiv.Perm Y)
    (g : Equiv.Perm (Fin n)) : permutationMatrix α g ∈ Matrix.unitaryGroup Y ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext y y''
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.star_apply, permutationMatrix, apply_ite star, star_one, star_zero, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases h : y = y''
  · subst h
    simp
  · rw [ite_eq_right h, ite_eq_right]
    intro h'
    exact h ((α g).symm.injective h')

def permutationRepresentation (α : Equiv.Perm (Fin n) →* Equiv.Perm Y) :
    Equiv.Perm (Fin n) →* Matrix.unitaryGroup Y ℂ where
  toFun g := ⟨permutationMatrix α g, permutationMatrix_mem_unitaryGroup α g⟩
  map_one' := by
    refine Subtype.ext ?_
    show permutationMatrix α 1 = 1
    ext y y'
    have e : (α 1).symm y = y := by rw [map_one]; rfl
    simp only [permutationMatrix, e, Matrix.one_apply]
    by_cases h : y = y' <;> simp [h, eq_comm]
  map_mul' g h := Subtype.ext (permutationMatrix_mul α g h)

def pairEnergy (α : Equiv.Perm (Fin n) →* Equiv.Perm Y) (u : Matrix (Fin n) (Fin n) ℝ)
    (F : Y → ℝ) : ℝ :=
  ∑ i, ∑ j, if i < j then
    u i j * ∑ y, F y * (F y - F ((α (Equiv.swap i j)).symm y)) else 0

theorem quadraticForm_permutationRepresentation (α : Equiv.Perm (Fin n) →* Equiv.Perm Y)
    (u : Matrix (Fin n) (Fin n) ℝ) (F : Y → ℝ) :
    star (fun y => (F y : ℂ)) ⬝ᵥ
        (B0118.interchangeOperator (permutationRepresentation α) u *ᵥ
          fun y => (F y : ℂ)) = ((pairEnergy α u F : ℝ) : ℂ) := by
  rw [B0118.quadraticForm_interchangeOperator, pairEnergy, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [Complex.ofReal_mul]
    congr 1
    have e : B0118.representationMatrix (permutationRepresentation α)
        (Equiv.swap i j) = permutationMatrix α (Equiv.swap i j) := rfl
    rw [e, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Pi.sub_apply, permutationMatrix_mulVec]
    simp
  · simp

theorem pairEnergy_le (α : Equiv.Perm (Fin n) →* Equiv.Perm Y) {v w : Matrix (Fin n) (Fin n) ℝ}
    (hv : IsEdgeRates v) (hw : IsEdgeRates w)
    (h : (B0118.laplacian w -
      B0118.laplacian v).PosSemidef) (F : Y → ℝ) :
    pairEnergy α v F ≤ 146 * pairEnergy α w F := by
  have hA := B0118.interchange_comparison n v w hv hw h Y
    (permutationRepresentation α)
  have h1 := hA.dotProduct_mulVec_nonneg fun y => (F y : ℂ)
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    quadraticForm_permutationRepresentation, quadraticForm_permutationRepresentation,
    smul_eq_mul] at h1
  have e : (((146 * pairEnergy α w F - pairEnergy α v F : ℝ)) : ℂ) =
      (146 : ℂ) * ((pairEnergy α w F : ℝ) : ℂ) - ((pairEnergy α v F : ℝ) : ℂ) := by
    push_cast
    ring
  rw [← e, Complex.zero_le_real] at h1
  linarith

theorem sum_lt_eq_half (M : Fin n → Fin n → ℝ) (hM : ∀ i j, M i j = M j i)
    (h0 : ∀ i, M i i = 0) :
    ∑ i, ∑ j, (if i < j then M i j else 0) = (∑ i, ∑ j, M i j) / 2 := by
  have e : ∀ i j, M i j = (if i < j then M i j else 0) + (if j < i then M j i else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, not_lt.2 h.le]
    · subst h
      simp [h0]
    · simp [h, not_lt.2 h.le, hM i j]
  have hsum : ∑ i, ∑ j, M i j = ∑ i, ∑ j, (if i < j then M i j else 0) +
      ∑ i, ∑ j, (if j < i then M j i else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => e i j
  rw [hsum, Finset.sum_comm (f := fun i j => if j < i then M j i else 0)]
  ring

def leftMultiplication (n : ℕ) : Equiv.Perm (Fin n) →* Equiv.Perm (Equiv.Perm (Fin n)) where
  toFun π := Equiv.mulLeft π
  map_one' := Equiv.ext fun σ => by simp
  map_mul' a b := Equiv.ext fun σ => by simp

def rightMultiplication (n : ℕ) : Equiv.Perm (Fin n) →* Equiv.Perm (Equiv.Perm (Fin n)) where
  toFun π := Equiv.mulRight π⁻¹
  map_one' := Equiv.ext fun σ => by simp
  map_mul' a b := Equiv.ext fun σ => by simp [mul_assoc]

theorem leftMultiplication_swap_symm (i j : Fin n) (σ : Equiv.Perm (Fin n)) :
    (leftMultiplication n (Equiv.swap i j)).symm σ = Equiv.swap i j * σ := by
  simp [leftMultiplication]

theorem rightMultiplication_swap_symm (i j : Fin n) (σ : Equiv.Perm (Fin n)) :
    (rightMultiplication n (Equiv.swap i j)).symm σ = σ * Equiv.swap i j := by
  simp [rightMultiplication]

def leftEnergy (u : Matrix (Fin n) (Fin n) ℝ) (F : Equiv.Perm (Fin n) → ℝ) : ℝ :=
  ∑ i, ∑ j, u i j * ∑ σ, F σ * (F σ - F (Equiv.swap i j * σ))

def rightEnergy (u : Matrix (Fin n) (Fin n) ℝ) (F : Equiv.Perm (Fin n) → ℝ) : ℝ :=
  ∑ a, ∑ b, u a b * ∑ σ, F σ * (F σ - F (σ * Equiv.swap a b))

theorem pairEnergy_leftMultiplication {u : Matrix (Fin n) (Fin n) ℝ} (hu : u.IsSymm)
    (F : Equiv.Perm (Fin n) → ℝ) :
    pairEnergy (leftMultiplication n) u F = leftEnergy u F / 2 := by
  unfold pairEnergy leftEnergy
  simp only [leftMultiplication_swap_symm]
  refine sum_lt_eq_half _ (fun i j => ?_) fun i => ?_
  · rw [hu.apply i j, Equiv.swap_comm]
  · simp only [Equiv.swap_self, ← Equiv.Perm.one_def, one_mul, sub_self, mul_zero,
      Finset.sum_const_zero]

theorem pairEnergy_rightMultiplication {u : Matrix (Fin n) (Fin n) ℝ} (hu : u.IsSymm)
    (F : Equiv.Perm (Fin n) → ℝ) :
    pairEnergy (rightMultiplication n) u F = rightEnergy u F / 2 := by
  unfold pairEnergy rightEnergy
  simp only [rightMultiplication_swap_symm]
  refine sum_lt_eq_half _ (fun i j => ?_) fun i => ?_
  · rw [hu.apply i j, Equiv.swap_comm]
  · simp only [Equiv.swap_self, ← Equiv.Perm.one_def, mul_one, sub_self, mul_zero,
      Finset.sum_const_zero]

def completeRates (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun i j => if i = j then 0 else 1

theorem isEdgeRates_completeRates : IsEdgeRates (completeRates n) := by
  refine ⟨Matrix.IsSymm.ext fun i j => ?_, fun i => by simp [completeRates], fun i j => ?_⟩
  · simp only [completeRates, eq_comm]
  · unfold completeRates
    split_ifs <;> norm_num

theorem isEdgeRates_smul {u : Matrix (Fin n) (Fin n) ℝ} (hu : IsEdgeRates u) {c : ℝ}
    (hc : 0 ≤ c) : IsEdgeRates (c • u) :=
  ⟨hu.1.smul c, fun i => by simp [hu.2.1 i], fun i j => by
    rw [Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg hc (hu.2.2 i j)⟩

theorem laplacian_eq_generator {u : Matrix (Fin n) (Fin n) ℝ} (_hu : ∀ i, u i i = 0) :
    B0118.laplacian u = generator u := by
  ext i j
  unfold B0118.laplacian generator
  by_cases h : i = j
  · subst h
    rw [Matrix.sub_apply, Matrix.diagonal_apply_eq, ite_eq_left rfl,
      Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  · rw [Matrix.sub_apply, Matrix.diagonal_apply_ne _ h, ite_eq_right h, zero_sub]

theorem posSemidef_laplacian_sub {v w : Matrix (Fin n) (Fin n) ℝ} (hv : IsEdgeRates v)
    (hw : IsEdgeRates w)
    (h : ∀ x : Fin n → ℝ, ∑ a, x a * (generator v *ᵥ x) a ≤ ∑ a, x a * (generator w *ᵥ x) a) :
    (B0118.laplacian w - B0118.laplacian v).PosSemidef := by
  rw [laplacian_eq_generator hw.2.1, laplacian_eq_generator hv.2.1]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · exact (generator_isHermitian hw).sub (generator_isHermitian hv)
  · rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub]
    simp only [dotProduct]
    linarith [h x]

theorem sum_swap_mul_eq (g : Equiv.Perm (Fin n) → ℝ) (σ : Equiv.Perm (Fin n)) :
    ∑ i, ∑ j, g (Equiv.swap i j * σ) = ∑ a, ∑ b, g (σ * Equiv.swap a b) := by
  simp only [Equiv.swap_mul_eq_mul_swap]
  exact (Equiv.sum_comp σ⁻¹ fun a => ∑ j, g (σ * Equiv.swap a (σ⁻¹ j))).trans
    (Finset.sum_congr rfl fun a _ => Equiv.sum_comp σ⁻¹ fun b => g (σ * Equiv.swap a b))

theorem leftEnergy_completeRates (F : Equiv.Perm (Fin n) → ℝ) :
    leftEnergy (completeRates n) F = rightEnergy (completeRates n) F := by
  have hL : leftEnergy (completeRates n) F =
      ∑ i, ∑ j, ∑ σ, F σ * (F σ - F (Equiv.swap i j * σ)) := by
    unfold leftEnergy completeRates
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · subst h
      simp only [Equiv.swap_self, ← Equiv.Perm.one_def, one_mul, sub_self, mul_zero,
        Finset.sum_const_zero]
    · rw [one_mul]
  have hR : rightEnergy (completeRates n) F =
      ∑ a, ∑ b, ∑ σ, F σ * (F σ - F (σ * Equiv.swap a b)) := by
    unfold rightEnergy completeRates
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · subst h
      simp only [Equiv.swap_self, ← Equiv.Perm.one_def, mul_one, sub_self, mul_zero,
        Finset.sum_const_zero]
    · rw [one_mul]
  rw [hL, hR]
  have e : ∀ G : Fin n → Fin n → Equiv.Perm (Fin n) → ℝ,
      ∑ i, ∑ j, ∑ σ, G i j σ = ∑ σ, ∑ i, ∑ j, G i j σ := fun G =>
    calc ∑ i, ∑ j, ∑ σ, G i j σ = ∑ i, ∑ σ, ∑ j, G i j σ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ σ, ∑ i, ∑ j, G i j σ := Finset.sum_comm
  rw [e, e]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_swap_mul_eq]

theorem spectralGap_mul_rightEnergy_le {w : Matrix (Fin n) (Fin n) ℝ} (hn : 2 ≤ n)
    (hw : IsEdgeRates w) (hc : IsConnectedEdgeRates w) (F : Equiv.Perm (Fin n) → ℝ) :
    spectralGap w / n * rightEnergy (completeRates n) F ≤ 146 * leftEnergy w F := by
  have hγ := (spectralGap_pos hw hn hc).le
  have hnR : (0 : ℝ) < n := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set v := (spectralGap w / n) • completeRates n
  have hv : IsEdgeRates v := isEdgeRates_smul isEdgeRates_completeRates (by positivity)
  have hpsd : (B0118.laplacian w -
      B0118.laplacian v).PosSemidef := by
    refine posSemidef_laplacian_sub hv hw fun x => ?_
    have hvx : ∀ a, (generator v *ᵥ x) a = spectralGap w / n * (n * x a - ∑ b, x b) := by
      intro a
      rw [generator_mulVec_apply_rates]
      simp only [v, Matrix.smul_apply, completeRates, smul_eq_mul]
      have : ∀ b, spectralGap w / n * (if a = b then 0 else 1) * (x a - x b) =
          spectralGap w / n * (x a - x b) := by
        intro b
        split_ifs with h
        · subst h
          ring
        · ring
      simp only [this, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hlhs : ∑ a, x a * (generator v *ᵥ x) a =
        spectralGap w * (∑ a, x a ^ 2 - (∑ a, x a) ^ 2 / n) := by
      simp only [hvx]
      have : ∀ a, x a * (spectralGap w / n * (n * x a - ∑ b, x b)) =
          spectralGap w * x a ^ 2 - spectralGap w / n * (x a * ∑ b, x b) := by
        intro a
        field_simp
      simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      field_simp
    rw [hlhs]
    exact spectralGap_mul_le hw hn hc x
  have h1 := pairEnergy_le (leftMultiplication n) hv hw hpsd F
  rw [pairEnergy_leftMultiplication hv.1, pairEnergy_leftMultiplication hw.1] at h1
  have h2 : leftEnergy v F = spectralGap w / n * leftEnergy (completeRates n) F := by
    unfold leftEnergy
    simp only [v, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h2, leftEnergy_completeRates] at h1
  linarith

end

end B0155
