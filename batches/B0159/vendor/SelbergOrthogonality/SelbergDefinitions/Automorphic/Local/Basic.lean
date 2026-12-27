module

public import Mathlib

@[expose] public section

noncomputable section
open Matrix Finset

namespace Selberg.Automorphic.Local
variable {p : ℕ} [Fact p.Prime]

def Near {n : ℕ} (m : ℕ) (A : Matrix (Fin n) (Fin n) ℚ_[p]) : Prop :=
  ∀ i j, ‖A i j - (1 : Matrix (Fin n) (Fin n) ℚ_[p]) i j‖ ≤ (p : ℝ) ^ (-(m : ℤ))

def Integral {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ_[p]) : Prop := ∀ i j, ‖A i j‖ ≤ 1

def congr (n m : ℕ) : Subgroup (GL (Fin n) ℚ_[p]) := by
  have norm_one_apply_le {n : ℕ} (i j : Fin n) : ‖(1 : Matrix (Fin n) (Fin n) ℚ_[p]) i j‖ ≤ 1 := by
    rw [Matrix.one_apply]; split_ifs <;> simp
  have nearInt {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℚ_[p]} (h : Near m A) :
      Integral A := by
    intro i j
    calc ‖A i j‖ = ‖(A i j - (1 : Matrix (Fin n) (Fin n) ℚ_[p]) i j) +
          (1 : Matrix (Fin n) (Fin n) ℚ_[p]) i j‖ := by rw [sub_add_cancel]
      _ ≤ max ‖A i j - (1 : Matrix (Fin n) (Fin n) ℚ_[p]) i j‖
          ‖(1 : Matrix (Fin n) (Fin n) ℚ_[p]) i j‖ := Padic.nonarchimedean _ _
      _ ≤ 1 := max_le ((h i j).trans (zpow_le_one_of_nonpos₀ (show (1 : ℝ) ≤ p by exact_mod_cast (Fact.out : p.Prime).one_le) (by omega))) (norm_one_apply_le i j)
  have mulNear {n m : ℕ} {A B : Matrix (Fin n) (Fin n) ℚ_[p]} (hA : Near m A) (hB : Near m B) :
      Near m (A * B) := by
    have hBi := nearInt hB
    intro i j
    have e : (A * B) i j - (1 : Matrix (Fin n) (Fin n) ℚ_[p]) i j =
        ∑ l, (A i l - (1 : Matrix (Fin n) (Fin n) ℚ_[p]) i l) * B l j +
          (B i j - (1 : Matrix (Fin n) (Fin n) ℚ_[p]) i j) := by
      have hm : (A - 1) * B + (B - 1) = A * B - 1 := by
        rw [Matrix.sub_mul, Matrix.one_mul]; abel
      have : ((A - 1) * B + (B - 1)) i j = (A * B - 1) i j := by rw [hm]
      rw [← Matrix.sub_apply, ← this, Matrix.add_apply, Matrix.mul_apply]
      simp only [Matrix.sub_apply]
    rw [e]
    refine (Padic.nonarchimedean _ _).trans (max_le ?_ (hB i j))
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun l _ => ?_
    rw [norm_mul]
    calc _ ≤ (p : ℝ) ^ (-(m : ℤ)) * 1 :=
          mul_le_mul (hA i l) (hBi l j) (norm_nonneg _) (by positivity)
      _ = _ := mul_one _
  exact {
    carrier := {k | Near m (k : Matrix (Fin n) (Fin n) ℚ_[p]) ∧
      Near m ((k⁻¹ : GL (Fin n) ℚ_[p]) : Matrix (Fin n) (Fin n) ℚ_[p])}
    one_mem' := by
      refine ⟨fun i j => ?_, fun i j => ?_⟩ <;> simp
    mul_mem' := by
      rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
      refine ⟨?_, ?_⟩
      · rw [Units.val_mul]; exact mulNear ha hb
      · rw [_root_.mul_inv_rev, Units.val_mul]; exact mulNear hb' ha'
    inv_mem' := by
      rintro a ⟨ha, ha'⟩
      exact ⟨ha', by simpa using ha⟩ }

def superSum {n : ℕ} (u : Matrix (Fin n) (Fin n) ℚ_[p]) : ℚ_[p] :=
  ∑ i : Fin n, ∑ j : Fin n, if (j : ℕ) = (i : ℕ) + 1 then u i j else 0

end Selberg.Automorphic.Local
