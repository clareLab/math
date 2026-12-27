module

public import B0167.Subset.ChainTransport

@[expose] public section

namespace B0167

open Finset Matrix

noncomputable section

variable {n : ℕ}

def subsetSource (J : ℕ) (T : ℕ → Matrix (Fin n) (Fin n) ℝ) (m : ℕ) (B : Finset (Fin n))
    (ω : Fin (J + 1) → Fin n) : ℝ :=
  (n : ℝ) / m * (if ω 0 ∈ B then 1 else 0) * chainLaw J T ω

def doubleLaw (J : ℕ) (T : ℕ → Matrix (Fin n) (Fin n) ℝ) (ω : Fin (J + 1) → Fin n) : ℝ :=
  2 * chainLaw J T ω

def transportCost (v : Fin n → Pt n) (J : ℕ) (T : ℕ → Matrix (Fin n) (Fin n) ℝ) (m : ℕ)
    (B : Finset (Fin n)) : ℝ :=
  ∑ h ∈ range (J + 1), ∑ ω, ∑ ω',
    matchingPlan (chainBlocks n J) (subsetSource J T m B) (doubleLaw J T) h ω ω' *
      ‖v (ω 0) - v (ω' 0)‖ ^ 2

theorem blockSum_chain {J : ℕ} (T : ℕ → Matrix (Fin n) (Fin n) ℝ) {h : ℕ} (hh : h ≤ J)
    (g : Fin n → ℝ) (ω : Fin (J + 1) → Fin n) :
    blockSum (chainBlocks n J) h (fun ω' => g (ω' 0) * chainLaw J T ω') ω =
      (∑ x, g x * kernelProd T h x (ω ⟨h, by omega⟩)) * blockFactor J T h ω :=
  sum_block_mul_chainLaw T J h hh ω g

theorem kernelProd_top {T : ℕ → Matrix (Fin n) (Fin n) ℝ} {J : ℕ} (hJ : 1 ≤ J)
    (hT : IsStochasticFrom T J) (htop : ∀ x y, T J x y = (n : ℝ)⁻¹) (x z : Fin n) :
    kernelProd T J x z = (n : ℝ)⁻¹ := by
  obtain ⟨J', rfl⟩ : ∃ J', J = J' + 1 := ⟨J - 1, by omega⟩
  have hT' : IsStochasticFrom T J' := fun i hi hij => hT i hi (by omega)
  obtain ⟨-, h1, -⟩ := kernelProd_facts J' hT'
  rw [kernelProd_succ', Matrix.mul_apply]
  simp only [htop]
  rw [← Finset.sum_mul, h1, one_mul]

theorem source_nonneg {J : ℕ} {T : ℕ → Matrix (Fin n) (Fin n) ℝ} (hT : IsStochasticFrom T J)
    (m : ℕ) (B : Finset (Fin n)) (ω : Fin (J + 1) → Fin n) : 0 ≤ subsetSource J T m B ω := by
  unfold subsetSource
  have := chainLaw_nonneg J T hT ω
  split_ifs <;> positivity

theorem doubleLaw_nonneg {J : ℕ} {T : ℕ → Matrix (Fin n) (Fin n) ℝ} (hT : IsStochasticFrom T J)
    (ω : Fin (J + 1) → Fin n) : 0 ≤ doubleLaw J T ω := by
  unfold doubleLaw
  have := chainLaw_nonneg J T hT ω
  positivity

theorem source_sub_double_eq {J : ℕ} (T : ℕ → Matrix (Fin n) (Fin n) ℝ) (m : ℕ)
    (B : Finset (Fin n)) :
    (fun x => subsetSource J T m B x - doubleLaw J T x) =
      fun x => ((n : ℝ) / m * (if x 0 ∈ B then 1 else 0) - 2) * chainLaw J T x := by
  funext x
  unfold subsetSource doubleLaw
  ring

theorem top_nonpos {J : ℕ} (hJ : 1 ≤ J) {T : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hT : IsStochasticFrom T J) (htop : ∀ x y, T J x y = (n : ℝ)⁻¹) {m : ℕ} (hm : 1 ≤ m)
    {B : Finset (Fin n)} (hB : B.card = m) (ω : Fin (J + 1) → Fin n) :
    blockSum (chainBlocks n J) J (fun x => subsetSource J T m B x - doubleLaw J T x) ω ≤ 0 := by
  rw [source_sub_double_eq,
    blockSum_chain T le_rfl (fun y => (n : ℝ) / m * (if y ∈ B then 1 else 0) - 2) ω,
    blockFactor_top]
  simp only [kernelProd_top hJ hT htop]
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hn : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg n)
  have e : ∑ x : Fin n, ((n : ℝ) / m * (if x ∈ B then 1 else 0) - 2) * (n : ℝ)⁻¹ =
      (n : ℝ)⁻¹ * ((n : ℝ) / m * B.card - 2 * n) := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [e, hB]
  have : (n : ℝ) / m * m - 2 * n ≤ 0 := by
    rw [div_mul_cancel₀ _ hm0.ne']
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hn this) hn
theorem transportCost_le (v : Fin n → Pt n) {J : ℕ} {T : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hT : IsStochasticFrom T J) (m : ℕ) (B : Finset (Fin n)) :
    transportCost v J T m B ≤ ∑ i ∈ range J,
      (∑ ω, stepCost v J i ω *
          sourceMass (chainBlocks n J) (subsetSource J T m B) (doubleLaw J T) (i + 1) ω +
        ∑ ω', stepCost v J i ω' *
          (capacityMass (chainBlocks n J) (subsetSource J T m B) (doubleLaw J T) (i + 1) ω' -
            capacityMass (chainBlocks n J) (subsetSource J T m B) (doubleLaw J T) (J + 1) ω')) :=
  sum_matchingPlan_cost_le (source_nonneg hT m B) (doubleLaw_nonneg hT) J _ (stepCost v J)
    (stepCost_nonneg v J) fun _h hh _ω _ω' hωω' => sq_norm_sub_le_stepCost v hh hωω'

theorem transport_inequality {J : ℕ} (hJ : 1 ≤ J) {T : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hT : IsStochasticFrom T J) (htop : ∀ x y, T J x y = (n : ℝ)⁻¹) {m : ℕ} (hm : 1 ≤ m)
    {B : Finset (Fin n)} (hB : B.card = m) (v : Fin n → Pt n) {φ ψ : Fin n → ℝ}
    (hψ : ∀ y, 0 ≤ ψ y) {c : ℝ} (_hc : 0 ≤ c)
    (hφψ : ∀ x y, φ x ≤ 10 * ψ y + c * ‖v x - v y‖ ^ 2) :
    (m : ℝ)⁻¹ * ∑ x ∈ B, φ x ≤ 20 * ((n : ℝ)⁻¹ * ∑ y, ψ y) + c * transportCost v J T m B := by
  set Bk := chainBlocks n J
  set s₀ := subsetSource J T m B
  set c₀ := doubleLaw J T
  have hs₀ := source_nonneg hT m B
  have hc₀ := doubleLaw_nonneg hT (J := J)
  set P := fun h ω ω' => matchingPlan Bk s₀ c₀ h ω ω' with hPdef
  have hP0 : ∀ h ω ω', 0 ≤ P h ω ω' := fun h ω ω' => matchingPlan_nonneg hs₀ hc₀ h ω ω'
  have hzero := sourceMass_eq_zero_of_top (Bk := Bk) hs₀ hc₀ (H := J)
    (top_nonpos hJ hT htop hm hB)
  have hrow : ∀ ω, ∑ h ∈ range (J + 1), ∑ ω', P h ω ω' = s₀ ω := fun ω => by
    simp only [hPdef]
    rw [Finset.sum_congr rfl fun h _ => sum_matchingPlan_right hs₀ hc₀ h ω,
      Finset.sum_range_sub' (fun h => sourceMass Bk s₀ c₀ h ω), hzero ω, sub_zero]
    rfl
  have hcol : ∀ ω', ∑ h ∈ range (J + 1), ∑ ω, P h ω ω' ≤ c₀ ω' := fun ω' => by
    simp only [hPdef]
    rw [Finset.sum_congr rfl fun h _ => sum_matchingPlan_left hs₀ hc₀ h ω',
      Finset.sum_range_sub' (fun h => capacityMass Bk s₀ c₀ h ω')]
    have := ((masses_nonneg (Bk := Bk) hs₀ hc₀) (J + 1) ω').2
    show c₀ ω' - _ ≤ c₀ ω'
    linarith
  have hn : 0 < n := by
    have := Finset.card_le_univ B
    rw [Fintype.card_fin] at this
    omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hLHS : (m : ℝ)⁻¹ * ∑ x ∈ B, φ x = ∑ ω, φ (ω 0) * s₀ ω := by
    have h1 := sum_mul_chainLaw hT (fun x => φ x * ((n : ℝ) / m * (if x ∈ B then 1 else 0)))
    have e : ∀ ω : Fin (J + 1) → Fin n, φ (ω 0) * s₀ ω =
        φ (ω 0) * ((n : ℝ) / m * (if ω 0 ∈ B then 1 else 0)) * chainLaw J T ω := fun ω => by
      simp only [s₀, subsetSource]
      ring
    rw [Finset.sum_congr rfl fun ω _ => e ω, h1]
    have e2 : ∑ x, φ x * ((n : ℝ) / m * (if x ∈ B then 1 else 0)) =
        (n : ℝ) / m * ∑ x ∈ B, φ x := by
      rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not univ (fun x => x ∈ B)]
      rw [Finset.sum_eq_zero (s := univ.filter fun x => ¬ x ∈ B) fun x hx => by
        rw [ite_eq_right (mem_filter.1 hx).2]; ring, add_zero, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
      exact Finset.sum_congr rfl fun x hx => by rw [ite_eq_left hx]; ring
    rw [e2]
    field_simp
  have hRHS : ∑ ω', ψ (ω' 0) * c₀ ω' = 2 * ((n : ℝ)⁻¹ * ∑ y, ψ y) := by
    have h1 := sum_mul_chainLaw hT ψ
    have e : ∀ ω' : Fin (J + 1) → Fin n, ψ (ω' 0) * c₀ ω' = 2 * (ψ (ω' 0) * chainLaw J T ω') :=
      fun ω' => by simp only [c₀, doubleLaw]; ring
    rw [Finset.sum_congr rfl fun ω' _ => e ω', ← Finset.mul_sum, h1]
  rw [hLHS]
  calc ∑ ω, φ (ω 0) * s₀ ω
      = ∑ h ∈ range (J + 1), ∑ ω, ∑ ω', P h ω ω' * φ (ω 0) := by
        simp_rw [← hrow, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun ω _ =>
          Finset.sum_congr rfl fun ω' _ => by ring
    _ ≤ ∑ h ∈ range (J + 1), ∑ ω, ∑ ω', P h ω ω' *
          (10 * ψ (ω' 0) + c * ‖v (ω 0) - v (ω' 0)‖ ^ 2) :=
        Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun ω _ => Finset.sum_le_sum fun ω' _ =>
          mul_le_mul_of_nonneg_left (hφψ _ _) (hP0 h ω ω')
    _ = 10 * ∑ ω', ψ (ω' 0) * ∑ h ∈ range (J + 1), ∑ ω, P h ω ω' +
          c * transportCost v J T m B := by
        unfold transportCost
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        · rw [Finset.sum_congr rfl fun h _ => Finset.sum_comm, Finset.sum_comm]
          exact Finset.sum_congr rfl fun ω' _ => Finset.sum_congr rfl fun h _ =>
            Finset.sum_congr rfl fun ω _ => by ring
        · refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun ω _ =>
            Finset.sum_congr rfl fun ω' _ => by ring
    _ ≤ 10 * ∑ ω', ψ (ω' 0) * c₀ ω' + c * transportCost v J T m B := by
        have : ∑ ω', ψ (ω' 0) * ∑ h ∈ range (J + 1), ∑ ω, P h ω ω' ≤ ∑ ω', ψ (ω' 0) * c₀ ω' :=
          Finset.sum_le_sum fun ω' _ => mul_le_mul_of_nonneg_left (hcol ω') (hψ _)
        linarith
    _ = 20 * ((n : ℝ)⁻¹ * ∑ y, ψ y) + c * transportCost v J T m B := by
        rw [hRHS]
        ring

end

end B0167
