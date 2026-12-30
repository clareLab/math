module

public import B0192.Hughes.GradedRank
public import B0192.Sylvester.RestrictionRank

public section

namespace B0192

open Matrix

variable {D μ ν : Type*} [DivisionRing D]

theorem columnRank_ge_iff_rows [Fintype μ] [Fintype ν] (A : Matrix μ ν D) :
    Fintype.card μ ≤ columnRank A ↔
      ∀ w : μ → D, (∀ j, ∑ i, w i * A i j = 0) → ∀ i, w i = 0 := by
  classical
  constructor
  · intro h w hw i
    have ht : LinearMap.range (mulVecRight A) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      apply le_antisymm (Submodule.finrank_le _)
      rwa [← columnRank_eq_finrank_range, finrank_pi_opposite]
    obtain ⟨B, he⟩ := (range_mulVecRight_le_iff (1 : Matrix μ μ D) A).mp
      (by rw [ht]; exact le_top)
    have h0 : w ᵥ* A = 0 := funext hw
    have he' : w = 0 := by
      calc
        w = w ᵥ* (1 : Matrix μ μ D) := (vecMul_one w).symm
        _ = 0 := by rw [he, ← vecMul_vecMul, h0, zero_vecMul]
    rw [he']
    rfl
  · intro h
    obtain ⟨B, hb⟩ := exists_mul_of_left_annihilator A (1 : Matrix μ μ D) (by
      intro Y hy
      rw [Matrix.mul_one]
      ext i j
      exact h (Y i) (fun k => congrArg (fun T => T i k) hy) j)
    calc
      Fintype.card μ = columnRank (1 : Matrix μ μ D) := columnRank_one.symm
      _ = columnRank (A * B) := congrArg columnRank hb
      _ ≤ columnRank A := columnRank_mul_le_left _ _

variable {U G Q I : Type*} [Group U] [Group G] [Group Q]
  {deg : U →* G} {φ : U →* Dˣ} (π : G →* Q)

theorem linearIndependent_sum_of_homogeneous_entries
    (hd : Function.Surjective deg)
    (hi : ∀ P : Subgroup G, ∀ β : P →* Multiplicative ℤ, Function.Surjective β →
      IsPowerIndependent deg φ β) (hq : IsLocallyIndicable Q)
    (r : μ → Q) (c : ν → Q) (b : I → Q) (S : Finset I) (hs : S.Nonempty)
    (hb : Set.InjOn b S) (A : I → μ → ν →₀ D)
    (ha : ∀ a ∈ S, ∀ i j, A a i j ≠ 0 →
      ∃ u, A a i j = φ u ∧ π (deg u) * c j = r i * b a)
    (hl : ∀ a ∈ S, LinearIndependent D (A a)) :
    LinearIndependent D (fun i => ∑ a ∈ S, A a i) := by
  classical
  rw [linearIndependent_iff']
  intro T w hw i hi'
  let J := S.biUnion fun a => T.biUnion fun i => (A a i).support
  let M (a) : Matrix T J D := Matrix.of fun i j => A a i j
  have hm (a) (h : a ∈ S) : Fintype.card T ≤ columnRank (M a) := by
    apply (columnRank_ge_iff_rows _).mpr
    intro v hv
    have he : LinearIndependent D (fun i : T => A a i) :=
      (hl a h).comp Subtype.val Subtype.val_injective
    apply Fintype.linearIndependent_iff.mp he v
    ext j
    rw [Finsupp.finsetSum_apply]
    by_cases hj : j ∈ J
    · exact hv ⟨j, hj⟩
    refine Finset.sum_eq_zero fun k _ => ?_
    have hz : A a k j = 0 := Finsupp.notMem_support_iff.mp fun h' => hj
      (Finset.mem_biUnion.mpr ⟨a, h, Finset.mem_biUnion.mpr ⟨k, k.2, h'⟩⟩)
    rw [Finsupp.smul_apply, hz, smul_zero]
  obtain ⟨a, h, he⟩ := exists_columnRank_le_sum_of_homogeneous_entries π hd hi hq
    (fun i : T => r i) (fun j : J => c j) b S hs hb M
    (fun a h i j => ha a h i j)
  refine (columnRank_ge_iff_rows _).mp ((hm a h).trans he) (fun k => w k) ?_ ⟨i, hi'⟩
  intro j
  have hz := DFunLike.congr_fun hw j.val
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply] at hz
  exact (Finset.sum_coe_sort T (fun k => w k * ∑ a ∈ S, A a k j)).trans hz

end B0192
