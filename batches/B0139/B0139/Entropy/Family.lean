module

public import B0139.Entropy.Basic
public import Mathlib.Data.Finset.Lattice.Basic

@[expose] public section

namespace B0139

open Finset Real

variable {Ω ι α : Type*} [Fintype Ω] [DecidableEq ι] [Fintype α] [DecidableEq α]

noncomputable def setEntropy (P : Ω → ℝ) (T : Ω → ι → α) (A : Finset ι) : ℝ :=
  entropyNats P (fun ω => fun i : A => T ω i)

omit [Fintype Ω] [DecidableEq ι] [Fintype α] [DecidableEq α] in
theorem restrict_eq_iff (T : Ω → ι → α) (A : Finset ι) (ω ω' : Ω) :
    ((fun i : A => T ω i) = fun i : A => T ω' i) ↔ ∀ i ∈ A, T ω i = T ω' i := by
  constructor
  · intro h i hi
    exact congrFun h ⟨i, hi⟩
  · intro h
    funext i
    exact h i i.2

variable {P : Ω → ℝ} (T : Ω → ι → α)

theorem setEntropy_mono (hP : ∀ ω, 0 ≤ P ω) {A B : Finset ι} (h : A ⊆ B) :
    setEntropy P T A ≤ setEntropy P T B := by
  refine entropyNats_le_of_determines hP fun ω ω' hω => ?_
  rw [restrict_eq_iff] at hω ⊢
  exact fun i hi => hω i (h hi)

theorem setEntropy_nonneg (hP : IsLaw P) (A : Finset ι) : 0 ≤ setEntropy P T A :=
  entropyNats_nonneg hP _

theorem setEntropy_empty (hP : IsLaw P) : setEntropy P T ∅ = 0 := by
  unfold setEntropy
  rw [entropyNats_congr P (g := fun _ => ()) fun ω ω' => by
    simp only [restrict_eq_iff, notMem_empty, IsEmpty.forall_iff, implies_true]]
  exact entropyNats_const hP ()

theorem setEntropy_pair (P : Ω → ℝ) (A B : Finset ι) :
    entropyNats P (fun ω => ((fun i : A => T ω i), (fun i : B => T ω i))) =
      setEntropy P T (A ∪ B) := by
  refine entropyNats_congr P fun ω ω' => ?_
  rw [Prod.mk.injEq, restrict_eq_iff, restrict_eq_iff, restrict_eq_iff]
  constructor
  · rintro ⟨h1, h2⟩ i hi
    rcases mem_union.mp hi with hi | hi
    · exact h1 i hi
    · exact h2 i hi
  · intro h
    exact ⟨fun i hi => h i (mem_union_left _ hi), fun i hi => h i (mem_union_right _ hi)⟩

theorem setEntropy_union_add_inter (hP : IsLaw P) (A B : Finset ι) :
    setEntropy P T (A ∪ B) + setEntropy P T (A ∩ B) ≤ setEntropy P T A + setEntropy P T B := by
  have h := entropyNats_triple_le hP (fun ω => fun i : A => T ω i) (fun ω => fun i : B => T ω i)
    (fun ω => fun i : ↥(A ∩ B) => T ω i)
  have e1 : entropyNats P (fun ω => ((fun i : A => T ω i), (fun i : B => T ω i),
      (fun i : ↥(A ∩ B) => T ω i))) = setEntropy P T (A ∪ B) := by
    rw [← setEntropy_pair]
    refine entropyNats_congr P fun ω ω' => ?_
    simp only [Prod.mk.injEq, restrict_eq_iff, mem_inter]
    constructor
    · rintro ⟨h1, h2, -⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, h2, fun i hi => h1 i hi.1⟩
  rw [e1, setEntropy_pair T P A (A ∩ B), setEntropy_pair T P B (A ∩ B)] at h
  have h3 : A ∪ A ∩ B = A := union_eq_left.mpr inter_subset_left
  have h4 : B ∪ A ∩ B = B := union_eq_left.mpr inter_subset_right
  rw [h3, h4] at h
  exact h

theorem setEntropy_union_le (hP : IsLaw P) (A B : Finset ι) :
    setEntropy P T (A ∪ B) ≤ setEntropy P T A + setEntropy P T B := by
  have h1 := setEntropy_union_add_inter T hP A B
  have h2 := setEntropy_nonneg T hP (A ∩ B)
  linarith

noncomputable def setDist (P : Ω → ℝ) (A B : Finset ι) : ℝ :=
  2 * setEntropy P T (A ∪ B) - setEntropy P T A - setEntropy P T B

theorem setDist_comm (P : Ω → ℝ) (A B : Finset ι) : setDist T P A B = setDist T P B A := by
  unfold setDist
  rw [union_comm]
  ring

theorem setDist_triangle (hP : IsLaw P) (A B C : Finset ι) :
    setDist T P A C ≤ setDist T P A B + setDist T P B C := by
  unfold setDist
  have h1 := setEntropy_mono T hP.1 (show A ∪ C ⊆ (A ∪ B) ∪ (B ∪ C) by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact mem_union_left _ (mem_union_left _ hx)
    · exact mem_union_right _ (mem_union_right _ hx))
  have h2 := setEntropy_union_add_inter T hP (A ∪ B) (B ∪ C)
  have h3 := setEntropy_mono T hP.1 (show B ⊆ (A ∪ B) ∩ (B ∪ C) from
    subset_inter subset_union_right subset_union_left)
  linarith

end B0139
