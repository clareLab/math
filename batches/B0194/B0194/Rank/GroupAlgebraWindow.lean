module

public import B0194.Rank.SeparatingCoordinates

@[expose] public noncomputable section

namespace B0194

open Module Submodule
open scoped Classical

variable {ι κ G E : Type*} [Group G] [DivisionRing E] {S U : Finset G}

def windowMatrix (A : Matrix ι κ (MonoidAlgebra E G)) (S U : Finset G) :
    Matrix (ι × S) (κ × U) E :=
  fun p q => (A p.1 q.1).coeff (p.2.val * q.2.val⁻¹)

def windowElement (U : Finset G) : (U → E) →+ MonoidAlgebra E G where
  toFun v := ∑ x : U, MonoidAlgebra.single x.val⁻¹ (v x)
  map_zero' := by simp
  map_add' u v := by simp [MonoidAlgebra.single_add, Finset.sum_add_distrib]

theorem coeff_windowElement (v : U → E) (x : U) :
    (windowElement U v).coeff x.val⁻¹ = v x := by
  change (∑ y : U, MonoidAlgebra.single y.val⁻¹ (v y)).coeff x.val⁻¹ = _
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single x]
  · simp
  · intro y _ h
    simp [show y.val ≠ x.val from fun he => h (Subtype.ext he)]
  · simp

theorem coeff_windowElement_outside (v : U → E) {x : G} (h : x ∉ U) :
    (windowElement U v).coeff x⁻¹ = 0 := by
  change (∑ y : U, MonoidAlgebra.single y.val⁻¹ (v y)).coeff x⁻¹ = _
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun y _ => ?_
  have hn : y.val ≠ x := fun he => h (he ▸ y.property)
  simp [hn]

theorem windowElement_eq_zero {v : U → E} (h : windowElement U v = 0) : v = 0 := by
  funext x
  rw [← coeff_windowElement v x, h]
  rfl

theorem windowElement_smul (v : U → E) (c : E) :
    windowElement U (c • v) = MonoidAlgebra.single (1 : G) c * windowElement U v := by
  change (∑ y : U, MonoidAlgebra.single y.val⁻¹ (c * v y)) =
    _ * (∑ y : U, MonoidAlgebra.single y.val⁻¹ (v y))
  simp [Finset.mul_sum, MonoidAlgebra.single_mul_single]

def windowRow (U : Finset G) (j : κ) : (κ × U → E) →+ MonoidAlgebra E G :=
  (windowElement U).comp
    { toFun := fun v y => v (j, y)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

variable {A : Matrix ι κ (MonoidAlgebra E G)}
  (hs : ∀ i j g, g ∈ (A i j).coeff.support → ∀ x ∈ S, g⁻¹ * x ∈ U)

include hs in
theorem windowRow_eq (i : ι) (x : S) (j : κ) :
    windowRow U j (windowMatrix A S U (i, x)) =
      MonoidAlgebra.single x.val⁻¹ 1 * A i j := by
  ext g
  rw [MonoidAlgebra.coeff_mul_apply_left, MonoidAlgebra.coeff_single,
    Finsupp.sum_single_index, one_mul, inv_inv]
  · change (windowElement U (fun y => (A i j).coeff (x.val * y.val⁻¹))).coeff g = _
    by_cases h : g⁻¹ ∈ U
    · have he := coeff_windowElement (U := U)
        (fun y => (A i j).coeff (x.val * y.val⁻¹)) ⟨g⁻¹, h⟩
      simpa using he
    · have hz : (A i j).coeff (x.val * g) = 0 := by
        by_contra hn
        exact h (by simpa using hs i j _ (Finsupp.mem_support_iff.mpr hn) _ x.property)
      rw [hz]
      simpa using coeff_windowElement_outside
        (fun y => (A i j).coeff (x.val * y.val⁻¹)) h
  · exact zero_mul _

include hs in
theorem windowRow_smul_eq (i : ι) (x : S) (j : κ) (c : E) :
    windowRow U j (c • windowMatrix A S U (i, x)) =
      MonoidAlgebra.single x.val⁻¹ c * A i j := by
  have he (v : κ × U → E) : windowRow U j (c • v) =
      MonoidAlgebra.single (1 : G) c * windowRow U j v :=
    windowElement_smul (fun y => v (j, y)) c
  rw [he, windowRow_eq hs, ← mul_assoc, MonoidAlgebra.single_mul_single, mul_one, one_mul]

end B0194
