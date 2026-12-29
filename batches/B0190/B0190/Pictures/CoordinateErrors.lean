module

public import B0190.Pictures.CompositePaths
public import Mathlib.Logic.Equiv.Prod

@[expose] public section

namespace B0190

noncomputable section

open scoped Classical
open B0062

variable {V X Y I J : Type*} [Fintype V] [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
  {D M N : ℕ}

theorem card_disagreement [DecidableEq V] (f : Fin D → V) (e : Fin D ≃ V × Y)
    (he : ∀ i, (e i).1 = f i) (σ τ : Equiv.Perm V) (ε : ℝ)
    (h : (hammingDist σ τ : ℝ) ≤ ε * Fintype.card V) :
    ((Finset.univ.filter fun i => σ (f i) ≠ τ (f i)).card : ℝ) ≤ ε * D := by
  have hd : D = Fintype.card V * Fintype.card Y := by
    simpa only [Fintype.card_fin, Fintype.card_prod] using Fintype.card_congr e
  have hh : (Finset.univ.filter fun i => σ (f i) ≠ τ (f i)).card =
      hammingDist σ τ * Fintype.card Y := by
    rw [← hammingDist_prodCongr σ τ (Equiv.refl Y)]
    apply Finset.card_equiv e
    intro i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← he i]
    cases e i
    simp
  rw [hh, hd, Nat.cast_mul, Nat.cast_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)

theorem card_coordinate_error [DecidableEq J] [DecidableEq V] {d : I → Fin (M + 1) → ℕ}
    (e : Configurations d (J → V × Fin N) D ≃ Fin D)
    (j : J) (σ τ : Equiv.Perm V) (ε : ℝ)
    (h : (hammingDist σ τ : ℝ) ≤ ε * Fintype.card V) :
    ((Finset.univ.filter fun i =>
      σ ((e.symm i).1.1 j).1 ≠ τ ((e.symm i).1.1 j).1).card : ℝ) ≤ ε * D := by
  let W := J → V × Fin N
  let S := {k : J // k ≠ j} → V × Fin N
  let Q := Copies D (stateDenominator W (LevelFibre d))
  let a := (configurationEquiv d W D).trans
    ((Equiv.prodCongr (Equiv.funSplitAt j (V × Fin N)) (Equiv.refl Q)).trans
      ((Equiv.prodAssoc (V × Fin N) S Q).trans (Equiv.prodAssoc V (Fin N) (S × Q))))
  exact card_disagreement _ (e.symm.trans a) (fun _ => rfl) σ τ ε h

theorem card_exists_error (P : J → Fin D → Prop)
    [∀ j, DecidablePred (P j)] [DecidablePred fun i => ∃ j, P j i]
    (ε : ℝ) (h : ∀ j, ((Finset.univ.filter (P j)).card : ℝ) ≤ ε) :
    ((Finset.univ.filter fun i => ∃ j, P j i).card : ℝ) ≤ Fintype.card J * ε := by
  have ht : (Finset.univ.filter fun i => ∃ j, P j i) =
      Finset.univ.biUnion (fun j => Finset.univ.filter (P j)) := by
    ext i
    simp
  rw [ht]
  have hb := Finset.card_biUnion_le (s := Finset.univ) (t := fun j => Finset.univ.filter (P j))
  refine le_trans (Nat.cast_le.mpr hb) ?_
  rw [Nat.cast_sum]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)

end

end B0190
