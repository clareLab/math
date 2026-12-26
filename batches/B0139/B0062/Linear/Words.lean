module

public import B0062.Linear.Blocks
public import GroupApproximation.Leavitt.ElementaryGroup
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

@[expose] public section

namespace B0062

open Matrix GroupApproximation

noncomputable section

section

variable {R : Type*} [Ring R]

def elemMat (e : Fin 4 × Fin 4 × R) : Matrix (Fin 4) (Fin 4) R :=
  1 + Matrix.single e.1 e.2.1 e.2.2

def wordMat (ω : List (Fin 4 × Fin 4 × R)) : Matrix (Fin 4) (Fin 4) R :=
  (ω.map elemMat).prod

def negWord (ω : List (Fin 4 × Fin 4 × R)) : List (Fin 4 × Fin 4 × R) :=
  (ω.map fun e => (e.1, e.2.1, -e.2.2)).reverse

def IsValidWord (ω : List (Fin 4 × Fin 4 × R)) : Prop :=
  ∀ e ∈ ω, e.1 ≠ e.2.1

theorem wordMat_nil : wordMat ([] : List (Fin 4 × Fin 4 × R)) = 1 := by
  simp [wordMat]

theorem wordMat_cons (e : Fin 4 × Fin 4 × R) (ω : List (Fin 4 × Fin 4 × R)) :
    wordMat (e :: ω) = elemMat e * wordMat ω := by
  simp [wordMat]

theorem wordMat_append (ω ω' : List (Fin 4 × Fin 4 × R)) :
    wordMat (ω ++ ω') = wordMat ω * wordMat ω' := by
  simp [wordMat, List.prod_append]

theorem wordMat_singleton (e : Fin 4 × Fin 4 × R) : wordMat [e] = elemMat e := by
  simp [wordMat]

theorem negWord_nil : negWord ([] : List (Fin 4 × Fin 4 × R)) = [] := rfl

theorem negWord_cons (e : Fin 4 × Fin 4 × R) (ω : List (Fin 4 × Fin 4 × R)) :
    negWord (e :: ω) = negWord ω ++ [(e.1, e.2.1, -e.2.2)] := by
  simp [negWord]

theorem isValidWord_negWord {ω : List (Fin 4 × Fin 4 × R)} (hω : IsValidWord ω) :
    IsValidWord (negWord ω) := by
  intro e he
  rw [negWord, List.mem_reverse, List.mem_map] at he
  obtain ⟨e', he', rfl⟩ := he
  exact hω e' he'

theorem elemMat_mul_neg (p q : Fin 4) (r : R) (h : p ≠ q) :
    elemMat (p, q, r) * elemMat (p, q, -r) = 1 := by
  have h1 : Matrix.single p q r * Matrix.single p q (-r) = 0 :=
    Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm h) _
  show (1 + Matrix.single p q r) * (1 + Matrix.single p q (-r)) = 1
  calc (1 + Matrix.single p q r) * (1 + Matrix.single p q (-r))
      = 1 + (Matrix.single p q r + Matrix.single p q (-r)) +
          Matrix.single p q r * Matrix.single p q (-r) := by noncomm_ring
    _ = 1 := by rw [h1, ← Matrix.single_add, add_neg_cancel, Matrix.single_zero, add_zero,
        add_zero]

theorem wordMat_mul_negWord (ω : List (Fin 4 × Fin 4 × R)) (hω : IsValidWord ω) :
    wordMat ω * wordMat (negWord ω) = 1 := by
  induction ω with
  | nil => rw [negWord_nil, wordMat_nil, Matrix.one_mul]
  | cons e ω ih =>
    have he : e.1 ≠ e.2.1 := hω e (by simp)
    have ih' := ih fun e' he' => hω e' (by simp [he'])
    rw [wordMat_cons, negWord_cons, wordMat_append, wordMat_singleton]
    calc elemMat e * wordMat ω * (wordMat (negWord ω) * elemMat (e.1, e.2.1, -e.2.2))
        = elemMat e * (wordMat ω * wordMat (negWord ω)) * elemMat (e.1, e.2.1, -e.2.2) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [ih', Matrix.mul_one]
          exact elemMat_mul_neg e.1 e.2.1 e.2.2 he

theorem exists_word {g : GL (Fin 4) R} (hg : g ∈ elementaryGroup (Fin 4) R) :
    ∃ ω : List (Fin 4 × Fin 4 × R), IsValidWord ω ∧
      wordMat ω = (g : Matrix (Fin 4) (Fin 4) R) := by
  unfold elementaryGroup at hg
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, j, h, a, rfl⟩ := hx
    refine ⟨[(i, j, a)], fun e he => ?_, ?_⟩
    · rw [List.mem_singleton.mp he]
      exact h
    · rw [wordMat_singleton]
      rfl
  | one => exact ⟨[], fun e he => by simp at he, by rw [wordMat_nil, Units.val_one]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨ω, hω, hx'⟩ := hx
    obtain ⟨ω', hω', hy'⟩ := hy
    refine ⟨ω ++ ω', fun e he => (List.mem_append.mp he).elim (hω e) (hω' e), ?_⟩
    rw [wordMat_append, hx', hy', Units.val_mul]
  | inv x _ hx =>
    obtain ⟨ω, hω, hx'⟩ := hx
    refine ⟨negWord ω, isValidWord_negWord hω, ?_⟩
    have h1 : (x : Matrix (Fin 4) (Fin 4) R) * wordMat (negWord ω) = 1 := by
      rw [← hx']
      exact wordMat_mul_negWord ω hω
    exact (Units.inv_eq_of_mul_eq_one_right h1).symm

end

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : Type*} [Field k]
variable {K : Type*} [CommRing K] {G : Type*} [Group G]
variable (f : K →+* k) (σ : G → Equiv.Perm ι)

def wordModel (ω : List (Fin 4 × Fin 4 × MonoidAlgebra K G)) :
    Matrix (Fin 4 × ι) (Fin 4 × ι) k :=
  (ω.map fun e => blockModel f σ (elemMat e)).prod

theorem wordModel_nil : wordModel f σ ([] : List (Fin 4 × Fin 4 × MonoidAlgebra K G)) = 1 := by
  simp [wordModel]

theorem wordModel_cons (e : Fin 4 × Fin 4 × MonoidAlgebra K G)
    (ω : List (Fin 4 × Fin 4 × MonoidAlgebra K G)) :
    wordModel f σ (e :: ω) = blockModel f σ (elemMat e) * wordModel f σ ω := by
  simp [wordModel]

theorem wordModel_append (ω ω' : List (Fin 4 × Fin 4 × MonoidAlgebra K G)) :
    wordModel f σ (ω ++ ω') = wordModel f σ ω * wordModel f σ ω' := by
  simp [wordModel, List.prod_append]

theorem wordModel_singleton (e : Fin 4 × Fin 4 × MonoidAlgebra K G) :
    wordModel f σ [e] = blockModel f σ (elemMat e) := by
  simp [wordModel]

theorem wordModel_mul_negWord (hσ : σ 1 = 1) (ω : List (Fin 4 × Fin 4 × MonoidAlgebra K G))
    (hω : IsValidWord ω) : wordModel f σ ω * wordModel f σ (negWord ω) = 1 := by
  induction ω with
  | nil => rw [negWord_nil, wordModel_nil, Matrix.one_mul]
  | cons e ω ih =>
    have he : e.1 ≠ e.2.1 := hω e (by simp)
    have ih' := ih fun e' he' => hω e' (by simp [he'])
    rw [wordModel_cons, negWord_cons, wordModel_append, wordModel_singleton]
    calc blockModel f σ (elemMat e) * wordModel f σ ω *
          (wordModel f σ (negWord ω) * blockModel f σ (elemMat (e.1, e.2.1, -e.2.2)))
        = blockModel f σ (elemMat e) * (wordModel f σ ω * wordModel f σ (negWord ω)) *
            blockModel f σ (elemMat (e.1, e.2.1, -e.2.2)) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [ih', Matrix.mul_one]
          exact blockModel_elementary_mul_neg f σ hσ e.1 e.2.1 he e.2.2

def wordCost : List (Fin 4 × Fin 4 × MonoidAlgebra K G) → ℕ
  | [] => 0
  | e :: ω => mulCount (elemMat e) (wordMat ω) + wordCost ω

def wordSupport [DecidableEq G] : List (Fin 4 × Fin 4 × MonoidAlgebra K G) → Finset G
  | [] => ∅
  | e :: ω => entrySupport (elemMat e) ∪ entrySupport (wordMat ω) ∪ wordSupport ω

theorem rank_wordModel_sub_le [DecidableEq G] (hσ : σ 1 = 1) (E : Finset G) (d : ℝ)
    (hd : ∀ v ∈ E, ∀ w ∈ E, (defect σ v w : ℝ) ≤ d)
    (ω : List (Fin 4 × Fin 4 × MonoidAlgebra K G)) (hω : wordSupport ω ⊆ E) :
    ((wordModel f σ ω - blockModel f σ (wordMat ω)).rank : ℝ) ≤ (wordCost ω : ℝ) * d := by
  induction ω with
  | nil =>
    rw [wordModel_nil, wordMat_nil, blockModel_one f σ hσ, sub_self, Matrix.rank_zero]
    simp [wordCost]
  | cons e ω ih =>
    have hsub : wordSupport (e :: ω) =
        entrySupport (elemMat e) ∪ entrySupport (wordMat ω) ∪ wordSupport ω := rfl
    rw [hsub] at hω
    have h1 : entrySupport (elemMat e) ⊆ E :=
      fun x hx => hω (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
    have h2 : entrySupport (wordMat ω) ⊆ E :=
      fun x hx => hω (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
    have h3 : wordSupport ω ⊆ E := fun x hx => hω (Finset.mem_union_right _ hx)
    have ih' := ih h3
    have hstep := rank_blockModel_mul_sub_le f σ (elemMat e) (wordMat ω) E d h1 h2 hd
    have heq : wordModel f σ (e :: ω) - blockModel f σ (wordMat (e :: ω)) =
        blockModel f σ (elemMat e) * (wordModel f σ ω - blockModel f σ (wordMat ω)) +
          (blockModel f σ (elemMat e) * blockModel f σ (wordMat ω) -
            blockModel f σ (elemMat e * wordMat ω)) := by
      rw [wordModel_cons, wordMat_cons, Matrix.mul_sub]
      abel
    rw [heq]
    have h4 := rank_add_le (blockModel f σ (elemMat e) *
      (wordModel f σ ω - blockModel f σ (wordMat ω)))
      (blockModel f σ (elemMat e) * blockModel f σ (wordMat ω) -
        blockModel f σ (elemMat e * wordMat ω))
    have h5 := Matrix.rank_mul_le_right (blockModel f σ (elemMat e))
      (wordModel f σ ω - blockModel f σ (wordMat ω))
    have h6 : ((wordCost (e :: ω) : ℕ) : ℝ) =
        (mulCount (elemMat e) (wordMat ω) : ℝ) + (wordCost ω : ℝ) := by
      simp [wordCost]
    rw [h6]
    have h4' : (((blockModel f σ (elemMat e) *
        (wordModel f σ ω - blockModel f σ (wordMat ω)) +
          (blockModel f σ (elemMat e) * blockModel f σ (wordMat ω) -
            blockModel f σ (elemMat e * wordMat ω))).rank : ℕ) : ℝ) ≤
        (((wordModel f σ ω - blockModel f σ (wordMat ω)).rank : ℕ) : ℝ) +
          (((blockModel f σ (elemMat e) * blockModel f σ (wordMat ω) -
            blockModel f σ (elemMat e * wordMat ω)).rank : ℕ) : ℝ) := by
      exact_mod_cast h4.trans (Nat.add_le_add_right h5 _)
    linarith

end

end

end B0062
