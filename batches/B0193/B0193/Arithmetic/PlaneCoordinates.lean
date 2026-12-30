module

public import B0193.Arithmetic.PlaneReduction
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Basis.Defs

public section

namespace B0193

open Submodule

variable {p d : ℕ} [Fact p.Prime]

private theorem continuous_coordinate
    (f : (Fin d → PadicInt p) →ₗ[PadicInt p] PadicInt p) : Continuous f := by
  let e := fun i : Fin d => (Pi.single i (1 : PadicInt p) : Fin d → PadicInt p)
  have he (x : Fin d → PadicInt p) : f x = ∑ i, x i • f (e i) := by
    have hu : ∑ i, x i • e i = x := by
      funext j
      simp [e, Finset.sum_apply, Pi.single_apply]
    have h := congrArg f hu.symm
    simpa only [map_sum, map_smul] using h
  rw [show ⇑f = fun x => ∑ i, x i • f (e i) from funext he]
  exact continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).smul continuous_const

theorem basis_expansion
    (b : Module.Basis (Fin (d + 2)) (PadicInt p) (Fin (d + 2) → PadicInt p))
    (x : Fin (d + 2) → PadicInt p) :
    ∃ z ∈ span (PadicInt p) (Set.range fun i : Fin d => b i.succ.succ),
      x = b.coord 0 x • b 0 + (b.coord 1 x • b 1 + z) := by
  have he := b.sum_repr x
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at he
  refine ⟨∑ i : Fin d, b.repr x i.succ.succ • b i.succ.succ, ?_, he.symm⟩
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (subset_span (Set.mem_range_self i))

private theorem coordinate_span
    (b : Module.Basis (Fin (d + 2)) (PadicInt p) (Fin (d + 2) → PadicInt p))
    (m : ℕ) (x : Fin (d + 2) → PadicInt p) :
    (b.coord 0 x = 0 ∧ (p : PadicInt p) ^ m ∣ b.coord 1 x) ↔
      x ∈ span (PadicInt p) (Set.range (fun i : Fin d => b i.succ.succ) ∪
        {(p ^ m) • b 1}) := by
  let R := PadicInt p
  let A := span R (Set.range fun i : Fin d => b i.succ.succ)
  have hz (i : Fin (d + 2)) (hi : i = 0 ∨ i = 1) : A ≤ LinearMap.ker (b.coord i) := by
    apply span_le.mpr
    rintro _ ⟨j, rfl⟩
    have hn : j.succ.succ ≠ i := by
      rcases hi with rfl | rfl
      · exact Fin.succ_ne_zero _
      · exact Fin.succ_succ_ne_one _
    change b.coord i (b j.succ.succ) = 0
    rw [Module.Basis.coord_apply, b.repr_self_apply, ite_eq_right hn]
  rw [span_union]
  constructor
  · rintro ⟨h, a, ha⟩
    obtain ⟨z, hZ, he⟩ := basis_expansion b x
    rw [h, zero_smul, zero_add, ha] at he
    refine mem_sup.mpr ⟨z, hZ, _, mem_span_singleton.mpr ⟨a, rfl⟩, ?_⟩
    rw [← Nat.cast_smul_eq_nsmul R, Nat.cast_pow, smul_smul, add_comm z,
      mul_comm a]
    exact he.symm
  · intro hx
    obtain ⟨y, hy, z, hz', rfl⟩ := mem_sup.mp hx
    obtain ⟨a, rfl⟩ := mem_span_singleton.mp hz'
    have h₀ := LinearMap.mem_ker.mp (hz 0 (Or.inl rfl) hy)
    have h₁ := LinearMap.mem_ker.mp (hz 1 (Or.inr rfl) hy)
    rw [map_add, h₀, map_add, h₁]
    rw [map_smul, map_nsmul, map_smul, map_nsmul]
    simp [Module.Basis.coord_apply, nsmul_eq_mul]

theorem plane_coordinates : Statements.PlaneCoordinates := by
  intro p d hp G _ _ _ π cπ sπ b q
  have cq : Continuous q :=
    (continuous_ofAdd.comp ((continuous_coordinate (b.coord 0)).comp
      (continuous_toAdd.comp cπ))).prodMk
      (continuous_ofAdd.comp ((continuous_coordinate (b.coord 1)).comp
        (continuous_toAdd.comp cπ)))
  have sq : Function.Surjective q := by
    rintro ⟨x, y⟩
    obtain ⟨g, hg⟩ := sπ (.ofAdd (x.toAdd • b 0 + y.toAdd • b 1))
    exact ⟨g, by simp [q, planeCoordinates, hg, Module.Basis.coord_apply]⟩
  refine ⟨cq, sq, ?_⟩
  intro m f
  let D := Multiplicative (ZMod (p ^ m))
  let : TopologicalSpace D := ⊥
  let : DiscreteTopology D := ⟨rfl⟩
  obtain ⟨_, sf, hk⟩ := plane_reduction p m
  refine ⟨sf.comp sq, ?_, ?_⟩
  · ext g
    change q g ∈ (planeReduction p m).ker ↔ _
    rw [hk]
    exact coordinate_span b m (π g).toAdd
  · intro a τ hτ
    simp [f, q, planeReduction, planeCoordinates, hτ, Module.Basis.coord_apply]

end B0193
