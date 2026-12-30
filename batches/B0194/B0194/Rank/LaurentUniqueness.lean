module

public import B0194.Rank.LaurentCoefficient

@[expose] public noncomputable section

namespace B0194

open MonoidAlgebra

variable {G E U : Type*} [Group G] [DivisionRing E] [Ring U]
  {φ : MonoidAlgebra E G →+* U} {H : Subgroup G} {χ : H →* Multiplicative ℤ}
  {x y : U} {X Y : ℤ → U}

theorem laurentProduct_neg_one (X : ℤ → U) (b : ℕ) (hb : ∀ i : ℤ, i < -(b : ℤ) → X i = 0) :
    laurentProduct (fun i => if i = 0 then -1 else 0) X 0 b = -X := by
  ext i
  simp only [laurentProduct, Nat.cast_zero, add_zero, Pi.neg_apply]
  by_cases hi : i < -(b : ℤ)
  · rw [Finset.Icc_eq_empty (not_le.mpr hi), Finset.sum_empty, hb i hi, neg_zero]
  · have hm : i ∈ Finset.Icc (-(b : ℤ)) i := Finset.mem_Icc.mpr ⟨le_of_not_gt hi, le_rfl⟩
    rw [Finset.sum_eq_single_of_mem i hm]
    · simp
    · intro k _ hki
      simp [sub_eq_zero, Ne.symm hki]

namespace LaurentEvaluation

theorem neg (hx : LaurentEvaluation φ χ x X) : LaurentEvaluation φ χ (-x) (-X) := by
  obtain ⟨b, hb⟩ := hx.boundedBelow
  have hn : LaurentEvaluation φ χ (-1) (fun i => if i = 0 then -1 else 0) := by
    simpa [single_neg, ← MonoidAlgebra.one_def] using
      (LaurentEvaluation.monomial (φ := φ) (χ := χ) (1 : H) (-1 : E))
  have hh : LaurentEvaluation φ χ (-1 * x)
      (laurentProduct (fun i => if i = 0 then -1 else 0) X 0 b) :=
    hn.mul 0 b hx (fun i hi => ite_eq_right (by omega)) hb
  rwa [neg_one_mul, laurentProduct_neg_one X b hb] at hh

theorem sub (hx : LaurentEvaluation φ χ x X) (hy : LaurentEvaluation φ χ y Y) :
    LaurentEvaluation φ χ (x - y) (X - Y) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact hx.add hy.neg

variable (p : SylvesterRank U)
  (hz : ∀ n (A : Mat U n n), p.rank A = 0 → A = 0)
  (hu : ∀ n (A : Mat U n n), p.rank A = n → IsUnit A)
  {r : SylvesterRank (MonoidAlgebra E G)}
  (hr : ∀ m n (A : Mat (MonoidAlgebra E G) m n), r.rank A = p.rank (A.map φ))
  (hc : CyclicInvariant r χ)

include hz hu hr hc in
theorem zero_iff (hx : LaurentEvaluation φ χ x X) : x = 0 ↔ X = 0 := by
  obtain ⟨h0, hh⟩ := hx.rank p hz hu hr hc
  refine ⟨fun he => ?_, h0⟩
  by_contra hn
  obtain ⟨d, hd, hl⟩ := hx.exists_leading hn
  have h := (hh d hl).1
  rw [he, SylvesterRank.scalarRank_zero] at h
  have ht := hz 1 (Matrix.of fun _ _ => X d) (le_antisymm h (p.rank_nonneg _))
  exact hd (congrArg (fun A => A 0 0) ht)

include hz hu hr hc in
theorem eq_iff (hx : LaurentEvaluation φ χ x X) (hy : LaurentEvaluation φ χ y Y) :
    x = y ↔ X = Y := by
  simpa only [sub_eq_zero] using (hx.sub hy).zero_iff p hz hu hr hc

end LaurentEvaluation

end B0194
