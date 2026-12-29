module

public import B0187.Envelope.Structure

@[expose] public section

namespace B0187

noncomputable section

open Finsupp

variable {A : Type*} [Ring A]

def diagonalCoefficient (F : Operator A) (x : ℤ) := F (single x 1) x

theorem exists_diagonal_corner {F : Operator A} (hl : IsLocallyConstant F) (x : ℤ) :
    ∃ m : ℕ, ∀ M ≥ m, residueProjection M x * F * residueProjection M x =
      scalar (diagonalCoefficient F x) * residueProjection M x := by
  obtain ⟨m, g, hg⟩ := hl x
  let N := ∑ d ∈ g.support, d.natAbs
  refine ⟨m + N, fun M hM => ?_⟩
  have he : diagonalCoefficient F x = g 0 := by
    rw [diagonalCoefficient, hg x (by simp), translate_apply, sub_self]
  have hsep : ∀ d ∈ g.support, (2 : ℤ) ^ M ∣ d - 0 → d = 0 := by
    intro d hd hdiv
    rw [sub_zero] at hdiv
    have hle : d.natAbs ≤ N :=
      Finset.single_le_sum (f := Int.natAbs) (fun _ _ => Nat.zero_le _) hd
    have hlt : d.natAbs < 2 ^ M :=
      hle.trans_lt ((lt_two_pow_self' N).trans_le (Nat.pow_le_pow_right (by decide)
        (show N ≤ M by omega)))
    exact Int.eq_zero_of_abs_lt_dvd hdiv (by rw [Int.abs_eq_natAbs]; exact_mod_cast hlt)
  have hc := localization_identity hg (show m ≤ M by omega) hsep
  rwa [neg_zero, translation_zero, one_mul, add_zero, ← he] at hc

variable (β : ℕ → A)

def translationUnit (t : ℤ) : (envelopeSubring β)ˣ := by
  obtain ⟨h₁, h₂, _⟩ := generators_mem_closure β
  exact
    { val := ⟨_, translation_mem _ h₁ h₂ t⟩
      inv := ⟨_, translation_mem _ h₁ h₂ (-t)⟩
      val_inv := Subtype.ext (by simp [translation_mul, translation_zero])
      inv_val := Subtype.ext (by simp [translation_mul, translation_zero]) }

theorem translationUnit_val (t : ℤ) :
    ((translationUnit β t).val : Operator A) = translation t := rfl

theorem infinite_envelopeSubring [Nontrivial A] : Infinite (envelopeSubring β) := by
  refine Infinite.of_injective (fun t => (translationUnit β t).val) fun x y h => ?_
  have he := congrArg (fun F : envelopeSubring β => (F : Operator A) (single 0 1) x) h
  by_contra hne
  simp [translationUnit_val, single_apply] at he
  exact hne he.symm

theorem exists_translation_of_ne_zero (F : envelopeSubring β) (hF : F ≠ 0) :
    ∃ (t x : ℤ), diagonalCoefficient (A := A)
      (((translationUnit β t).val * F : envelopeSubring β) : Operator A) x ≠ 0 := by
  by_contra! h
  apply hF
  apply Subtype.ext
  apply Operator.eq_zero_of_single
  intro x
  ext y
  have he := h (x - y) x
  simp only [diagonalCoefficient, Subring.coe_mul, translationUnit_val, mul_apply_eq_comp,
    translation_apply, sub_sub_cancel] at he
  exact he

theorem exists_simultaneous_corner (hβ : Function.Surjective β) {ι : Type*} [Fintype ι]
    (F : ι → envelopeSubring β) (x : ℤ) :
    ∃ p : envelopeSubring β, p * p = p ∧
      (∀ a, p * envelopeRingHom β hβ a = envelopeRingHom β hβ a * p) ∧
      (∀ a, envelopeRingHom β hβ a * p = 0 → a = 0) ∧
      ∀ i, p * F i * p = envelopeRingHom β hβ (diagonalCoefficient (F i) x) * p := by
  classical
  choose m hm using fun i => exists_diagonal_corner
    (F := (F i : Operator A)) (envelopeSubring_le_locallyConstant β (F i).property) x
  let M := Finset.univ.sup m
  obtain ⟨h₁, h₂, hE⟩ := generators_mem_closure β
  let p : envelopeSubring β := ⟨_, residueProjection_mem _ h₁ h₂ hE M x⟩
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · apply Subtype.ext
    apply Operator.ext_single
    intro y
    by_cases h : (2 : ℤ) ^ M ∣ y - x <;> simp [p, residueProjection, mul_apply_eq_comp, h]
  · intro a
    apply Subtype.ext
    apply diagonal_mul_scalar
    intro y
    split <;> simp
  · intro a ha
    have h := congrArg (fun G : envelopeSubring β => (G : Operator A) (single x 1) x) ha
    change (scalar a * residueProjection M x : Operator A) (single x 1) x = 0 at h
    simpa [residueProjection, mul_apply_eq_comp] using h
  · exact fun i => Subtype.ext (hm i M (Finset.le_sup (f := m) (Finset.mem_univ _)))

end

end B0187
