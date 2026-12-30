module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

public section

namespace B0192

variable {K D μ ν : Type*} [DivisionRing K] [DivisionRing D]

theorem linearIndependent_mapRange {A : μ → ν →₀ K} (ha : LinearIndependent K A)
    (f : K →+* D) :
    LinearIndependent D (fun i => (A i).mapRange f (map_zero f)) := by
  classical
  obtain ⟨g, hg⟩ := (Finsupp.linearCombination K A).exists_leftInverse_of_injective
    (linearIndependent_iff_ker.mp ha)
  rw [linearIndependent_iff']
  intro s w hw i hi
  let l := Finsupp.linearCombination D (fun j => f (g (Finsupp.single j 1) i))
  have hl (x : ν →₀ K) : l (x.mapRange f (map_zero f)) = f (g x i) := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [Finsupp.mapRange_add (map_add f), map_add, hx, hy, map_add g, Finsupp.add_apply,
        map_add]
    | single j c =>
      have he : g (Finsupp.single j c) = c • g (Finsupp.single j 1) := by
        rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
      unfold l
      rw [Finsupp.mapRange_single, Finsupp.linearCombination_single, he, Finsupp.smul_apply,
        smul_eq_mul, smul_eq_mul, map_mul]
  have h (k) : g (A k) = Finsupp.single k 1 := by
    have hh : g (Finsupp.linearCombination K A (Finsupp.single k 1)) = Finsupp.single k 1 :=
      DFunLike.congr_fun hg _
    rwa [Finsupp.linearCombination_single, one_smul] at hh
  have he := congrArg l hw
  rw [map_sum, map_zero, Finset.sum_eq_single_of_mem i hi] at he
  · rwa [map_smul, hl, h, Finsupp.single_eq_same, map_one, smul_eq_mul, mul_one] at he
  · intro j _ hj
    rw [map_smul, hl, h, Finsupp.single_eq_of_ne' hj, map_zero, smul_zero]

theorem linearIndependent_mul_mapRange {A : μ → ν →₀ K} (ha : LinearIndependent K A)
    (f : K →+* D) (v : μ → Dˣ) :
    LinearIndependent D (fun i => (v i : D) • (A i).mapRange f (map_zero f)) := by
  rw [linearIndependent_iff']
  intro s w hw i hi
  have h := linearIndependent_iff'.mp (linearIndependent_mapRange ha f) s
    (fun j => w j * (v j : D)) (by simpa only [mul_smul] using hw) i hi
  exact (mul_eq_zero.mp h).resolve_right (v i).ne_zero

end B0192
