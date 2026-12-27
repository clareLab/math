module

public import B0161.Poly.AffineDegree
public import B0055.CubeExpansion
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Option

@[expose] public section

namespace B0161

open B0055 B0055.Statements
open Finset Function
open scoped BigOperators

noncomputable section

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

theorem cubeDiff_diagonal {j : ℕ} (M : (Fin j → V) →ₘₗ[R] R) (h : Fin j → V) (x : V) :
    cubeDiff (fun y => M (fun _ => y)) h x = ∑ σ : Equiv.Perm (Fin j), M (h ∘ σ) := by
  classical
  let v : Option (Fin j) → V := fun t => Option.elim t x h
  let U : (Fin j → Option (Fin j)) → Finset (Fin j) := fun r => (univ.image r).eraseNone
  have hexp : ∀ S : Finset (Fin j), M (fun _ => x + ∑ i ∈ S, h i) =
      ∑ r ∈ Fintype.piFinset (fun _ : Fin j => S.insertNone), M (fun i => v (r i)) := by
    intro S
    rw [← M.map_sum_finset]
    congr 1
    funext i
    rw [sum_insertNone]
    rfl
  have hmem : ∀ (S : Finset (Fin j)) (r : Fin j → Option (Fin j)),
      r ∈ Fintype.piFinset (fun _ : Fin j => S.insertNone) ↔ U r ⊆ S := by
    intro S r
    simp only [Fintype.mem_piFinset, mem_insertNone, U, subset_iff, mem_eraseNone, mem_image,
      mem_univ, true_and, Option.mem_def]
    constructor
    · rintro hr a ⟨i, hi⟩
      exact hr i a hi
    · intro hr i a hi
      exact hr ⟨i, hi⟩
  have e1 : ∀ S : Finset (Fin j), ((-1 : ℤ) ^ (j - S.card)) • M (fun _ => x + ∑ i ∈ S, h i) =
      ∑ r : Fin j → Option (Fin j), if U r ⊆ S then
        ((-1 : ℤ) ^ (j - S.card)) • M (fun i => v (r i)) else 0 := by
    intro S
    rw [hexp, smul_sum, ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext r
    simp only [mem_filter, mem_univ, true_and, hmem]
  have hsum : cubeDiff (fun y => M (fun _ => y)) h x = ∑ r : Fin j → Option (Fin j),
      (if U r = univ then (1 : ℤ) else 0) • M (fun i => v (r i)) := by
    calc cubeDiff (fun y => M (fun _ => y)) h x =
          ∑ S : Finset (Fin j), ((-1 : ℤ) ^ (j - S.card)) • M (fun _ => x + ∑ i ∈ S, h i) :=
          rfl
      _ = ∑ S : Finset (Fin j), ∑ r : Fin j → Option (Fin j), if U r ⊆ S then
            ((-1 : ℤ) ^ (j - S.card)) • M (fun i => v (r i)) else 0 :=
          sum_congr rfl fun S _ => e1 S
      _ = ∑ r : Fin j → Option (Fin j), ∑ S : Finset (Fin j), if U r ⊆ S then
            ((-1 : ℤ) ^ (j - S.card)) • M (fun i => v (r i)) else 0 := sum_comm
      _ = ∑ r : Fin j → Option (Fin j),
            (∑ S ∈ univ.filter (fun S : Finset (Fin j) => U r ⊆ S), ((-1 : ℤ) ^ (j - S.card))) •
              M (fun i => v (r i)) := by
          refine sum_congr rfl fun r _ => ?_
          rw [sum_smul, sum_filter]
      _ = _ := by
          refine sum_congr rfl fun r _ => ?_
          rw [sum_neg_one_pow_superset]
  rw [hsum]
  simp only [ite_smul, one_smul, zero_smul]
  rw [← sum_filter]
  symm
  refine sum_nbij (fun σ => fun t => some (σ t)) ?_ ?_ ?_ ?_
  · intro σ _
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    ext a
    simp only [U, mem_eraseNone, mem_image, mem_univ, true_and, Option.some.injEq, iff_true]
    exact ⟨σ.symm a, by simp⟩
  · intro σ _ τ _ hστ
    refine Equiv.ext fun t => ?_
    have := congrFun hστ t
    simpa using this
  · intro r hr
    have hr' : U r = univ := (mem_filter.1 (mem_coe.1 hr)).2
    have hex : ∀ a : Fin j, ∃ i, r i = some a := by
      intro a
      have ha : a ∈ U r := by rw [hr']; exact mem_univ a
      simp only [U, mem_eraseNone, mem_image, mem_univ, true_and] at ha
      exact ha
    choose g hg using hex
    have hinj : Injective g := by
      intro a b hab
      have h1 := hg a
      rw [hab, hg b] at h1
      exact (Option.some.inj h1).symm
    let e := Equiv.ofBijective g (Finite.injective_iff_bijective.1 hinj)
    refine ⟨e.symm, mem_coe.2 (mem_univ _), funext fun t => ?_⟩
    have h1 := hg (e.symm t)
    have h2 : g (e.symm t) = t := Equiv.ofBijective_apply_symm_apply g _ t
    rw [h2] at h1
    exact h1.symm
  · intro σ _
    rfl

theorem cubeDiff_diagonal_of_symmetric {j : ℕ} (M : (Fin j → V) →ₘₗ[R] R)
    (hM : ∀ (σ : Equiv.Perm (Fin j)) (h : Fin j → V), M (h ∘ σ) = M h) (h : Fin j → V)
    (x : V) : cubeDiff (fun y => M (fun _ => y)) h x = (j.factorial : R) * M h := by
  rw [cubeDiff_diagonal]
  simp only [hM]
  rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

end

end B0161
