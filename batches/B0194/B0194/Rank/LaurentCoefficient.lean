module

public import B0194.Rank.LaurentInverse

@[expose] public noncomputable section

namespace B0194.LaurentEvaluation

open MonoidAlgebra

variable {G E U : Type*} [Group G] [DivisionRing E] [Ring U]
  {φ : MonoidAlgebra E G →+* U} {H : Subgroup G} {χ : H →* Multiplicative ℤ}
  {x : U} {X : ℤ → U}

theorem boundedBelow (h : LaurentEvaluation φ χ x X) :
    ∃ a : ℕ, ∀ i : ℤ, i < -(a : ℤ) → X i = 0 := by
  induction h with
  | monomial g a =>
    exact ⟨(χ g).toAdd.natAbs, fun _ hi => ite_eq_right (by omega)⟩
  | add _ _ h h' =>
    obtain ⟨a, ha⟩ := h
    obtain ⟨b, hb⟩ := h'
    refine ⟨a + b, fun i hi => ?_⟩
    rw [Pi.add_apply, ha i (by omega), hb i (by omega), zero_add]
  | mul a b _ _ _ _ _ _ =>
    refine ⟨a + b, fun i hi => ?_⟩
    have he : Finset.Icc (-(b : ℤ)) (i + a) = ∅ := Finset.Icc_eq_empty (by omega)
    simp only [he, Finset.sum_empty]
  | inv _ b _ _ _ _ hY _ _ => exact ⟨b, hY⟩

theorem exists_leading (h : LaurentEvaluation φ χ x X) (hn : X ≠ 0) :
    ∃ d : ℤ, X d ≠ 0 ∧ ∀ i, i < d → X i = 0 := by
  classical
  obtain ⟨a, ha⟩ := h.boundedBelow
  have he : ∃ n : ℕ, X ((n : ℤ) - a) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
    change X i ≠ 0 at hi
    have hl : -(a : ℤ) ≤ i := le_of_not_gt fun hlt => hi (ha i hlt)
    exact ⟨(i + a).toNat, by rwa [show ((i + a).toNat : ℤ) - a = i by omega]⟩
  refine ⟨(Nat.find he : ℤ) - a, Nat.find_spec he, fun i hi => ?_⟩
  by_cases hl : i < -(a : ℤ)
  · exact ha i hl
  by_contra hn'
  have hu : Nat.find he ≤ (i + a).toNat :=
    Nat.find_min' he (by rwa [show ((i + a).toNat : ℤ) - a = i by omega])
  omega

theorem inverse_of_leading_unit (h : LaurentEvaluation φ χ x X) (d : ℤ)
    (hd : ∀ i, i < d → X i = 0) (u : Uˣ) (hu : X d = u)
    {y : U} (hxy : x * y = 1) (hyx : y * x = 1) :
    ∃ Y : ℤ → U, LaurentEvaluation φ χ y Y ∧ (∀ i, i < -d → Y i = 0) ∧
      Y (-d) = ↑u⁻¹ ∧ ∀ S : Subring U, (∀ i, X i ∈ S) → (↑u⁻¹ : U) ∈ S → ∀ i, Y i ∈ S := by
  obtain ⟨Y, hl, he, hm, _, hs⟩ := exists_laurentInverse X d hd u hu
  exact ⟨Y, h.inv d.natAbs d.natAbs hxy hyx (fun i hi => hd i (by omega))
    (fun i hi => hl i (by omega)) hm, hl, he, hs⟩

variable (p : SylvesterRank U)
  (hz : ∀ n (A : Mat U n n), p.rank A = 0 → A = 0)
  (hu : ∀ n (A : Mat U n n), p.rank A = n → IsUnit A)
  {r : SylvesterRank (MonoidAlgebra E G)}
  (hr : ∀ m n (A : Mat (MonoidAlgebra E G) m n), r.rank A = p.rank (A.map φ))
  (hc : CyclicInvariant r χ)

include hz hu hr hc in
theorem exists_nonunit_coefficient (h : LaurentEvaluation φ χ x X)
    (hx : x ≠ 0) (hn : ¬ IsUnit x) :
    ∃ d : ℤ, X d ≠ 0 ∧ ¬ IsUnit (X d) ∧ (∀ i, i < d → X i = 0) ∧
      p.scalarRank (X d) ≤ p.scalarRank x := by
  obtain ⟨h0, hh⟩ := h.rank p hz hu hr hc
  obtain ⟨d, hd, hl⟩ := h.exists_leading (mt h0 hx)
  exact ⟨d, hd, mt (hh d hl).2 hn, hl, (hh d hl).1⟩

include hz hu hr hc in
theorem exists_inverse (h : LaurentEvaluation φ χ x X) (hx : x ≠ 0)
    (hs : ∀ i, X i ≠ 0 → IsUnit (X i)) :
    ∃ (y : U) (Y : ℤ → U), x * y = 1 ∧ y * x = 1 ∧ LaurentEvaluation φ χ y Y ∧
      ∀ S : Subring U, (∀ i, X i ∈ S) → ∀ i, Y i ∈ divisionClosure S := by
  obtain ⟨h0, hh⟩ := h.rank p hz hu hr hc
  obtain ⟨d, hd, hl⟩ := h.exists_leading (mt h0 hx)
  obtain ⟨y, hxy, hyx⟩ := isUnit_iff_exists.mp ((hh d hl).2 (hs d hd))
  obtain ⟨u, hdu⟩ := hs d hd
  obtain ⟨Y, hY, _, _, hS⟩ := h.inverse_of_leading_unit d hl u hdu.symm hxy hyx
  refine ⟨y, Y, hxy, hyx, hY, fun S hX => hS _ (fun i => le_divisionClosure S (hX i)) ?_⟩
  have hm : (u : U) ∈ divisionClosure S := hdu.symm ▸ le_divisionClosure S (hX d)
  exact inv_mem_divisionClosure S hm u.val_inv u.inv_val

end B0194.LaurentEvaluation
