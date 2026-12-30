module

public import B0191.Hyperlinear.KrausMeans
public import B0191.Hyperlinear.UnitaryUltraproduct

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

open Filter Topology

variable {ι : Type} [Fintype ι] {d : ℕ}

def familyDisplacement (X : ι → ComplexMatrix d) (u : UnitaryMatrix d) : ℝ :=
  ‖familyVector (conjugateFamily u X) - familyVector X‖

theorem familyDisplacement_one (X : ι → ComplexMatrix d) : familyDisplacement X 1 = 0 := by
  rw [familyDisplacement, conjugateFamily_one, sub_self, norm_zero]

theorem familyDisplacement_conjugate (X : ι → ComplexMatrix d) (u v : UnitaryMatrix d) :
    familyDisplacement (conjugateFamily u X) v = familyDisplacement X (u⁻¹ * v * u) := by
  have he (Y Z : ι → ComplexMatrix d) :
      ‖familyVector (conjugateFamily u Y) - familyVector (conjugateFamily u Z)‖ =
        ‖familyVector Y - familyVector Z‖ := by
    have hh : conjugateFamily u Y - conjugateFamily u Z = conjugateFamily u (Y - Z) := by
      funext i
      simp only [Pi.sub_apply, conjugateFamily, mul_sub, sub_mul]
    rw [← map_sub, hh, familyVector_conjugate_norm, map_sub]
  rw [familyDisplacement, familyDisplacement, ← he (conjugateFamily (u⁻¹ * v * u) X) X,
    ← conjugateFamily_mul, ← conjugateFamily_mul, ← mul_assoc, mul_inv_cancel_left]

theorem familyDisplacement_mul (X : ι → ComplexMatrix d) (u v : UnitaryMatrix d) :
    familyDisplacement X (u * v) ≤ familyDisplacement X v + familyDisplacement X u := by
  have he : conjugateFamily (u * v) X - conjugateFamily u X =
      conjugateFamily u (conjugateFamily v X - X) := by
    rw [conjugateFamily_mul]
    funext i
    simp only [Pi.sub_apply, conjugateFamily, mul_sub, sub_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (familyVector (conjugateFamily u X)) _).trans ?_
  rw [← map_sub, he, familyVector_conjugate_norm, map_sub]
  exact le_rfl

theorem familyDisplacement_inv (X : ι → ComplexMatrix d) (u : UnitaryMatrix d) :
    familyDisplacement X u⁻¹ = familyDisplacement X u := by
  have he : conjugateFamily u (conjugateFamily u⁻¹ X - X) = X - conjugateFamily u X := by
    have hh : conjugateFamily u (conjugateFamily u⁻¹ X - X) =
        conjugateFamily u (conjugateFamily u⁻¹ X) - conjugateFamily u X := by
      funext i
      simp only [Pi.sub_apply, conjugateFamily, mul_sub, sub_mul]
    rw [hh, ← conjugateFamily_mul, mul_inv_cancel, conjugateFamily_one]
  rw [familyDisplacement, ← map_sub, ← familyVector_conjugate_norm u, he, map_sub, norm_sub_rev]
  rfl

variable {I : ℕ → Type} [∀ n, Fintype (I n)] {m : ℕ → ℕ}
  (X : ∀ n, I n → ComplexMatrix (m n))

def familyStabilizer : Subgroup (UnitarySequence m) where
  carrier := {u | Tendsto (fun n => familyDisplacement (X n) (u n)) (hyperfilter ℕ) (𝓝 0)}
  one_mem' := by
    change Tendsto (fun n => familyDisplacement (X n) 1) (hyperfilter ℕ) (𝓝 0)
    simp only [familyDisplacement_one]
    exact tendsto_const_nhds
  mul_mem' := by
    intro u v hu hv
    change Tendsto (fun n => familyDisplacement (X n) (u n)) (hyperfilter ℕ) (𝓝 0) at hu
    change Tendsto (fun n => familyDisplacement (X n) (v n)) (hyperfilter ℕ) (𝓝 0) at hv
    have ht := hv.add hu
    rw [add_zero] at ht
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun n => familyDisplacement_mul (X n) (u n) (v n)) ht
  inv_mem' := by
    intro u hu
    exact Tendsto.congr (fun n => (familyDisplacement_inv (X n) (u n)).symm) hu

theorem unitaryNullSubgroup_le_familyStabilizer (h : ∀ n, IsContractiveFamily (X n)) :
    unitaryNullSubgroup m ≤ familyStabilizer X := by
  intro u hu
  change Tendsto (fun n => unitaryDistance (u n) 1) (hyperfilter ℕ) (𝓝 0) at hu
  have ht := hu.const_mul 2
  rw [mul_zero] at ht
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
  have hh := (h n).distance (u n) 1
  rw [conjugateFamily_one] at hh
  exact hh

end

end B0191
