module

public import B0173.Qubit.SiteOperatorAlgebra

@[expose] public section

namespace B0173

open Finset Matrix Function
open scoped ComplexOrder Kronecker

noncomputable section

variable {n : ℕ}

def CommutesAtSite (i : Fin n) (X : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) : Prop :=
  ∀ A : Matrix (Fin 2) (Fin 2) ℂ, siteOperator A i * X = X * siteOperator A i

theorem commutesAtSite_zero (i : Fin n) : CommutesAtSite i 0 := fun _ => by simp

theorem commutesAtSite_one (i : Fin n) : CommutesAtSite i 1 := fun _ => by simp

theorem commutesAtSite_siteOperator (C : Matrix (Fin 2) (Fin 2) ℂ) {i j : Fin n}
    (hij : i ≠ j) : CommutesAtSite i (siteOperator C j) :=
  fun A => siteOperator_commute A C hij

theorem CommutesAtSite.add {i : Fin n} {X Y : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (hX : CommutesAtSite i X) (hY : CommutesAtSite i Y) : CommutesAtSite i (X + Y) :=
  fun A => by rw [mul_add, add_mul, hX A, hY A]

theorem CommutesAtSite.sub {i : Fin n} {X Y : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (hX : CommutesAtSite i X) (hY : CommutesAtSite i Y) : CommutesAtSite i (X - Y) :=
  fun A => by rw [mul_sub, sub_mul, hX A, hY A]

theorem CommutesAtSite.smul {i : Fin n} {X : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (hX : CommutesAtSite i X) (r : ℂ) : CommutesAtSite i (r • X) :=
  fun A => by rw [mul_smul_comm, smul_mul_assoc, hX A]

theorem commutesAtSite_sum {i : Fin n} {ι : Type} (s : Finset ι)
    {X : ι → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (h : ∀ k ∈ s, CommutesAtSite i (X k)) :
    CommutesAtSite i (∑ k ∈ s, X k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using commutesAtSite_zero i
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun k hk => h k (mem_insert_of_mem hk))

def rowOperator (B : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin n) (v : Fin n → ℝ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  ∑ j, if i ≠ j then (v j : ℂ) • siteOperator B j else 0

def rowWeight (i : Fin n) (v : Fin n → ℝ) : ℝ :=
  ∑ j, if i ≠ j then v j else 0

theorem rowWeight_nonneg (i : Fin n) {v : Fin n → ℝ} (hv : ∀ j, 0 ≤ v j) :
    0 ≤ rowWeight i v :=
  sum_nonneg fun j _ => by
    split_ifs
    · exact hv j
    · exact le_rfl

theorem commutesAtSite_rowOperator (B : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin n)
    (v : Fin n → ℝ) : CommutesAtSite i (rowOperator B i v) :=
  commutesAtSite_sum _ fun j _ => by
    split_ifs with hij
    · exact (commutesAtSite_siteOperator B hij).smul _
    · exact commutesAtSite_zero i

theorem rowOperator_sub (B C : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin n) (v : Fin n → ℝ) :
    rowOperator (B - C) i v = rowOperator B i v - rowOperator C i v := by
  unfold rowOperator
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [siteOperator_sub, smul_sub]
  · rw [sub_zero]

theorem rowOperator_smul_one (r : ℝ) (i : Fin n) (v : Fin n → ℝ) :
    rowOperator ((r : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) i v =
      ((r * rowWeight i v : ℝ) : ℂ) • 1 := by
  unfold rowOperator rowWeight
  rw [mul_sum, Complex.ofReal_sum, sum_smul]
  refine sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [siteOperator_smul, siteOperator_one, smul_smul, Complex.ofReal_mul, mul_comm (v j : ℂ)]
  · simp

theorem posSemidef_rowOperator {C : Matrix (Fin 2) (Fin 2) ℂ} (hC : C.PosSemidef) (i : Fin n)
    {v : Fin n → ℝ} (hv : ∀ j, 0 ≤ v j) : (rowOperator C i v).PosSemidef :=
  posSemidef_sum _ fun j _ => by
    split_ifs
    · exact (posSemidef_siteOperator hC j).smul (Complex.zero_le_real.2 (hv j))
    · exact PosSemidef.zero

theorem rowOperator_eq_zero {B : Matrix (Fin 2) (Fin 2) ℂ} (i : Fin n) {v : Fin n → ℝ}
    (hv : ∀ j, i ≠ j → v j = 0) : rowOperator B i v = 0 :=
  sum_eq_zero fun j _ => by
    split_ifs with hij
    · rw [hv j hij]
      simp
    · rfl

theorem rowOperator_single (B : Matrix (Fin 2) (Fin 2) ℂ) {i j₀ : Fin n} (hij : i ≠ j₀)
    (t : ℝ) :
    rowOperator B i (fun j => if j = j₀ then t else 0) = (t : ℂ) • siteOperator B j₀ := by
  unfold rowOperator
  rw [sum_eq_single j₀]
  · simp [hij]
  · intro j _ hj
    simp [hj]
  · simp

theorem hamiltonian_kronecker_eq_sum (P B : Matrix (Fin 2) (Fin 2) ℂ)
    (w : Matrix (Fin n) (Fin n) ℝ) :
    hamiltonian (P ⊗ₖ B) w = ∑ i, siteOperator P i * rowOperator B i (w i) :=
  hamiltonian_kronecker P B w

end

end B0173
