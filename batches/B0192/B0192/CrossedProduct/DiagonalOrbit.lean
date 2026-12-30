module

public import B0192.CrossedProduct.DiagonalRestriction
public import B0192.CrossedProduct.DiagonalExactness
public import B0192.CrossedProduct.NormOrbit

@[expose] public section

namespace B0192

open MonoidAlgebra TensorProduct

variable {k G : Type*} [Field k] [Group G] (H : Subgroup G)
  {M V : Type*} [AddCommGroup M] [Module k M] [Module (MonoidAlgebra k G) M]
  [IsScalarTower k (MonoidAlgebra k G) M]
  [AddCommGroup V] [Module k V] [Module (MonoidAlgebra k H) V]
  [IsScalarTower k (MonoidAlgebra k H) V]
  {ι : Type*} (v : Module.Basis ι k V) (m : M)

theorem diagonalMap_cyclicMap_apply (g : G) (z : V) :
    diagonalMap H V (cyclicMap (R := MonoidAlgebra k G) m)
        (diagonalTensor H k (of k G g) z) =
      diagonalTensor H k (of k G g • m) z :=
  diagonalMap_apply H _ _ _

theorem span_diagonal_orbit {α : Type*} (x : α → G ⧸ H) (C : Subgroup G)
    (hx : Function.Surjective fun y : α × C => rightTranslate H y.2 (x y.1))
    (hm : ∀ c : C, of k G c.val • m = m) :
    Submodule.span (MonoidAlgebra k H) (Set.range fun j : α × ι =>
      diagonalTensor H k (of k G (rightRepresentative H (x j.1)) • m) (v j.2)) =
      (diagonalMap H V (cyclicMap (R := MonoidAlgebra k G) m)).range := by
  let T := diagonalMap H V (cyclicMap (R := MonoidAlgebra k G) m)
  let w (a : α) := diagonalTensor H k (of k G (rightRepresentative H (x a)) • m) (V := V)
  let P := Submodule.span (MonoidAlgebra k H) (Set.range fun j : α × ι => w j.1 (v j.2))
  have hw (a : α) (z : V) : w a z ∈ P := by
    have h : Submodule.span k (Set.range v) ≤
        (P.restrictScalars k).comap (w a) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span (s := Set.range fun j : α × ι =>
        w j.1 (v j.2)) ⟨(a, i), rfl⟩
    exact h (v.span_eq.symm ▸ Submodule.mem_top)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨a, i⟩, rfl⟩
    exact ⟨_, diagonalMap_cyclicMap_apply H m (rightRepresentative H (x a)) (v i)⟩
  obtain ⟨B, hB⟩ := exists_diagonal_basis_regular H v
  have hb : Submodule.span (MonoidAlgebra k H) (Set.range B) ≤ P.comap T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨y, i⟩, rfl⟩
    obtain ⟨⟨a, c⟩, rfl⟩ := hx y
    let h := schreierGenerator H c (x a)
    let y := rightTranslate H c (x a)
    have he : of k H h • T (B (y, i)) = w a (of k H h • v i) := by
      rw [hB, show T = diagonalMap H V (cyclicMap (R := MonoidAlgebra k G) m) from rfl,
        diagonalMap_cyclicMap_apply, diagonalTensor_smul, ← mul_smul, ← map_mul]
      rw [show h.val * rightRepresentative H y = rightRepresentative H (x a) * c.val from
        schreierGenerator_mul H _ _, map_mul, mul_smul, hm]
    have hp := P.smul_mem (of k H h⁻¹) (hw a (of k H h • v i))
    rw [← he, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul] at hp
    exact hp
  rw [B.span_eq] at hb
  rintro _ ⟨z, rfl⟩
  exact hb (Submodule.mem_top (x := z))

theorem diagonal_orbit_ker (C : Subgroup G) [H.Normal]
    (hc : ∀ c ∈ C, c ∈ H → c = 1) (hm : ∀ c : C, of k G c.val • m = m)
    (δ : M →ₗ[MonoidAlgebra k G] MonoidAlgebra k G)
    (hδ : δ.ker = Submodule.span (MonoidAlgebra k G) {m}) :
    let L := C.map (QuotientGroup.mk' H)
    let x := fun a : (G ⧸ H) ⧸ L => a.out⁻¹
    (Finsupp.linearCombination (MonoidAlgebra k H) fun j : ((G ⧸ H) ⧸ L) × ι =>
      diagonalTensor H k (of k G (rightRepresentative H (x j.1)) • m) (v j.2)).range =
        (diagonalMap H V δ).ker := by
  intro L x
  rw [Finsupp.range_linearCombination, diagonalMap_ker H V δ m hδ]
  exact span_diagonal_orbit H v m x C (bijective_rightTranslate H C hc).2 hm

end B0192
