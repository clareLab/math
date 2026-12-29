module

public import B0181.Flock.MatrixCriterion

@[expose] public section

open B0178

namespace B0181

open scoped Classical

variable {α K : Type} [DecidableEq α] [Field K] {B : Finset α} {A : α → α → K}

def HasIdentityColumns (A : α → α → K) (B : Finset α) : Prop :=
  ∀ i ∈ B, ∀ j ∈ B, A i j = if j = i then 1 else 0

theorem normalizedMatrix_hasIdentityColumns (M : Matroid α) (ν : Finset α → ℤ)
    (σ : K ≃+* K) (c : Finset α → α → α → K) (a : α → ℤ) (B : Finset α) :
    HasIdentityColumns (normalizedMatrix M ν σ c a B) B :=
  fun i _ j hj => by simp [normalizedMatrix, hj]

theorem HasIdentityColumns.mem_iff (hA : HasIdentityColumns A B) (w : α → K) :
    w ∈ matrixSpace B A ↔ ∀ j, ∑ i ∈ B, w i * A i j = w j := by
  constructor
  · intro hw j
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      rw [Finset.sum_eq_single_of_mem i hi]
      · simp [hA i hi i hi]
      · intro k hk hki
        simp [hA i hi k hk, hki]
    | zero => simp
    | add x y _ _ hx hy => simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hx, hy]
    | smul a x _ hx => simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hx]
  · intro hw
    have he : ∑ i ∈ B, w i • A i = w := by
      funext j
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hw j
    rw [← he]
    exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, hi, rfl⟩)

theorem HasIdentityColumns.bijective (hA : HasIdentityColumns A B) :
    Function.Bijective (restrictTo (matrixSpace B A) ↑B) := by
  constructor
  · intro x y he
    refine Subtype.ext (funext fun j => ?_)
    rw [← (hA.mem_iff _).mp x.2 j, ← (hA.mem_iff _).mp y.2 j]
    exact Finset.sum_congr rfl fun i hi => congrArg (· * A i j) (congrFun he ⟨i, hi⟩)
  · intro x
    let u : α → K := fun i => if hi : i ∈ B then x ⟨i, hi⟩ else 0
    have hu : ∑ i ∈ B, u i • A i ∈ matrixSpace B A :=
      Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    refine ⟨⟨_, hu⟩, funext fun j => ?_⟩
    change (∑ i ∈ B, u i • A i : α → K) j = x j
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem j.val j.2]
    · simp [u, hA _ j.2 _ j.2]
    · intro i hi hne
      simp [hA i hi _ j.2, hne.symm]

theorem matrixSpace_le_iff {C : Finset α} {D : α → α → K} (hD : HasIdentityColumns D C) :
    matrixSpace B A ≤ matrixSpace C D ↔
      ∀ i ∈ B, ∀ j, ∑ k ∈ C, A i k * D k j = A i j := by
  constructor
  · intro h i hi
    exact (hD.mem_iff _).mp (h (Submodule.subset_span ⟨i, hi, rfl⟩))
  · intro h
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact (hD.mem_iff _).mpr (h i hi)

end B0181
