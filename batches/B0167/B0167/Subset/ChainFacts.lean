module

public import B0167.Subset.Chain

@[expose] public section

namespace B0167

open Finset Matrix

noncomputable section

variable {n : ℕ}

def IsStochasticFrom (T : ℕ → Matrix (Fin n) (Fin n) ℝ) (J : ℕ) : Prop :=
  ∀ i, 1 ≤ i → i ≤ J → (∀ x y, 0 ≤ T i x y) ∧ (∀ x, ∑ y, T i x y = 1) ∧ (∀ y, ∑ x, T i x y = 1)

theorem isStochasticFrom_shift {T : ℕ → Matrix (Fin n) (Fin n) ℝ} {J : ℕ}
    (h : IsStochasticFrom T (J + 1)) : IsStochasticFrom (shiftKernels T) J :=
  fun i hi hiJ => h (i + 1) (by omega) (by omega)

theorem kernelProd_succ' (T : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    ∀ j, kernelProd T (j + 1) = kernelProd T j * T (j + 1) := by
  intro j
  induction j generalizing T with
  | zero => simp [kernelProd]
  | succ j ih =>
    show T 1 * kernelProd (shiftKernels T) (j + 1) = kernelProd T (j + 1) * T (j + 1 + 1)
    rw [ih (shiftKernels T)]
    show T 1 * (kernelProd (shiftKernels T) j * T (j + 1 + 1)) =
      T 1 * kernelProd (shiftKernels T) j * T (j + 1 + 1)
    rw [Matrix.mul_assoc]

theorem kernelProd_facts {T : ℕ → Matrix (Fin n) (Fin n) ℝ} :
    ∀ j, IsStochasticFrom T j → (∀ x y, 0 ≤ kernelProd T j x y) ∧
      (∀ x, ∑ y, kernelProd T j x y = 1) ∧ (∀ y, ∑ x, kernelProd T j x y = 1) := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨fun x y => ?_, fun x => ?_, fun y => ?_⟩
    · simp only [kernelProd, Matrix.one_apply]
      split_ifs <;> norm_num
    · simp [kernelProd, Matrix.one_apply]
    · simp [kernelProd, Matrix.one_apply]
  | succ j ih =>
    intro hT
    have hT' : IsStochasticFrom T j := fun i hi hij => hT i hi (by omega)
    obtain ⟨h0, h1, h2⟩ := ih hT'
    obtain ⟨t0, t1, t2⟩ := hT (j + 1) (by omega) le_rfl
    rw [kernelProd_succ']
    refine ⟨fun x y => ?_, fun x => ?_, fun y => ?_⟩
    · rw [Matrix.mul_apply]
      exact Finset.sum_nonneg fun z _ => mul_nonneg (h0 x z) (t0 z y)
    · simp only [Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, t1, mul_one, h1]
    · simp only [Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, h2, one_mul, t2]

theorem kernelProd_le {T : ℕ → Matrix (Fin n) (Fin n) ℝ} {j : ℕ} (hT : IsStochasticFrom T (j + 1))
    {c : ℝ} (hc : ∀ x y, T (j + 1) x y ≤ c) (x z : Fin n) : kernelProd T (j + 1) x z ≤ c := by
  have hT' : IsStochasticFrom T j := fun i hi hij => hT i hi (by omega)
  obtain ⟨h0, h1, -⟩ := kernelProd_facts j hT'
  rw [kernelProd_succ', Matrix.mul_apply]
  calc ∑ y, kernelProd T j x y * T (j + 1) y z ≤ ∑ y, kernelProd T j x y * c :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hc y z) (h0 x y)
    _ = c := by rw [← Finset.sum_mul, h1, one_mul]

theorem blockFactor_top : ∀ (J : ℕ) (T : ℕ → Matrix (Fin n) (Fin n) ℝ) (ω : Fin (J + 1) → Fin n),
    blockFactor J T J ω = (n : ℝ)⁻¹ := by
  intro J
  induction J with
  | zero => intro T ω; rfl
  | succ J ih => intro T ω; exact ih (shiftKernels T) (Fin.tail ω)

theorem blockEq_top_iff {J : ℕ} (ω ω' : Fin (J + 1) → Fin n) :
    BlockEq J ω ω' ↔ ω (Fin.last J) = ω' (Fin.last J) := by
  constructor
  · intro h
    exact h (Fin.last J) le_rfl
  · intro h i hi
    have : i = Fin.last J := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
    rw [this]
    exact h

theorem sum_mul_chainLaw {T : ℕ → Matrix (Fin n) (Fin n) ℝ} {J : ℕ} (hT : IsStochasticFrom T J)
    (g : Fin n → ℝ) : ∑ ω, g (ω 0) * chainLaw J T ω = (n : ℝ)⁻¹ * ∑ x, g x := by
  have hsplit : ∀ F : (Fin (J + 1) → Fin n) → ℝ, ∑ ω, F ω =
      ∑ z : Fin n, ∑ ω, (if BlockEq J ω (fun _ => z) then F ω else 0) := fun F => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.sum_eq_single (ω (Fin.last J))]
    · rw [ite_eq_left (show BlockEq J ω (fun _ => ω (Fin.last J)) from (blockEq_top_iff _ _).2 rfl)]
    · intro z _ hz
      rw [ite_eq_right]
      intro h
      exact hz ((blockEq_top_iff _ _).1 h).symm
    · simp
  rw [hsplit]
  simp_rw [sum_block_mul_chainLaw T J J le_rfl _ g, blockFactor_top]
  obtain ⟨-, h1, -⟩ := kernelProd_facts J hT
  rw [← Finset.sum_mul, Finset.sum_comm]
  simp only [← Finset.mul_sum, h1, mul_one]
  ring

theorem sum_pair_mul_chainLaw : ∀ (J : ℕ) (T : ℕ → Matrix (Fin n) (Fin n) ℝ),
    IsStochasticFrom T J → ∀ (i : ℕ) (hi : i + 1 ≤ J) (F : Fin n → Fin n → ℝ),
      ∑ ω, F (ω ⟨i, by omega⟩) (ω ⟨i + 1, by omega⟩) * chainLaw J T ω =
        (n : ℝ)⁻¹ * ∑ y, ∑ z, T (i + 1) y z * F y z := by
  intro J
  induction J with
  | zero => intro T _ i hi; omega
  | succ J ih =>
    intro T hT i hi F
    rw [sum_cons]
    have hT' := isStochasticFrom_shift hT
    rcases i with _ | i
    · have e : ∀ x : Fin n, ∑ ω' : Fin (J + 1) → Fin n,
          F ((Fin.cons x ω' : Fin (J + 2) → Fin n) ⟨0, by omega⟩)
            ((Fin.cons x ω' : Fin (J + 2) → Fin n) ⟨0 + 1, by omega⟩) *
            chainLaw (J + 1) T (Fin.cons x ω') =
          ∑ ω' : Fin (J + 1) → Fin n, (F x (ω' 0) * T 1 x (ω' 0)) *
            chainLaw J (shiftKernels T) ω' := fun x => by
        refine Finset.sum_congr rfl fun ω' _ => ?_
        rw [chainLaw_cons]
        have h0 : (Fin.cons x ω' : Fin (J + 2) → Fin n) ⟨0, by omega⟩ = x := rfl
        have h1 : (Fin.cons x ω' : Fin (J + 2) → Fin n) ⟨0 + 1, by omega⟩ = ω' 0 := rfl
        rw [h0, h1]
        ring
      rw [Finset.sum_congr rfl fun x _ => e x]
      rw [Finset.sum_congr rfl fun x _ => sum_mul_chainLaw hT' (fun z => F x z * T 1 x z)]
      rw [← Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring
    · have e : ∀ x : Fin n, ∑ ω' : Fin (J + 1) → Fin n,
          F ((Fin.cons x ω' : Fin (J + 2) → Fin n) ⟨i + 1, by omega⟩)
            ((Fin.cons x ω' : Fin (J + 2) → Fin n) ⟨i + 1 + 1, by omega⟩) *
            chainLaw (J + 1) T (Fin.cons x ω') =
          ∑ ω' : Fin (J + 1) → Fin n, T 1 x (ω' 0) *
            (F (ω' ⟨i, by omega⟩) (ω' ⟨i + 1, by omega⟩) * chainLaw J (shiftKernels T) ω') :=
        fun x => by
          refine Finset.sum_congr rfl fun ω' _ => ?_
          rw [chainLaw_cons]
          have h0 : (Fin.cons x ω' : Fin (J + 2) → Fin n) ⟨i + 1, by omega⟩ =
              ω' ⟨i, by omega⟩ := rfl
          have h1 : (Fin.cons x ω' : Fin (J + 2) → Fin n) ⟨i + 1 + 1, by omega⟩ =
              ω' ⟨i + 1, by omega⟩ := rfl
          rw [h0, h1]
          ring
      rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_comm]
      obtain ⟨-, -, t2⟩ := hT 1 le_rfl (by omega)
      have e2 : ∀ ω' : Fin (J + 1) → Fin n, ∑ x, T 1 x (ω' 0) *
          (F (ω' ⟨i, by omega⟩) (ω' ⟨i + 1, by omega⟩) * chainLaw J (shiftKernels T) ω') =
          F (ω' ⟨i, by omega⟩) (ω' ⟨i + 1, by omega⟩) * chainLaw J (shiftKernels T) ω' :=
        fun ω' => by rw [← Finset.sum_mul, t2, one_mul]
      rw [Finset.sum_congr rfl fun ω' _ => e2 ω', ih (shiftKernels T) hT' i (by omega) F]
      rfl

end

end B0167
