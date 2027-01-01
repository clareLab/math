module

public import B0199.Moment.Cube.LabelConditions
public import B0199.Moment.Means.GoodIdentity

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment B0199.Moment.Cube Finset

variable {D : Datum} {d : LowDatum D} {m : ℕ}

def levelTwoLabels (fr : Shape D d m) (x : ActiveTuple m D.F) : Set (fr.StrictLabel 2) :=
  {ℓ | ∃ θ ∈ representatives D d.lattice 2 (fr.twistAt x), fr.strictLabel 2 x θ = ℓ}

theorem pairs_card_le (hfacts : StrictLabelFactsP) (D : Datum) (d : LowDatum D) (m : ℕ) :
    ∃ C : ℕ, ∀ (fr : Shape D d m)
      (P : Finset ((fr.TablePosition → fr.TablePosition → fr.TableEntry) × fr.StrictLabel 2)),
      (∀ x ∈ P, ∃ t, BaseFixed fr x.1 x.2 t) →
      P.card ≤ C ^ ((1 + fr.inactive.card) ^ 2) * C ^ (1 + fr.inactive.card) := by
  classical
  obtain ⟨-, hdec, -, hcount, -, -, htab⟩ := hfacts
  obtain ⟨C₁, hC₁⟩ := htab D d m
  obtain ⟨C₂, hC₂⟩ := hcount D d m 2
  refine ⟨max C₁ C₂, fun fr P hP => ?_⟩
  rcases P.eq_empty_or_nonempty with hPe | ⟨x₀, hx₀⟩
  · rw [hPe, Finset.card_empty]
    exact Nat.zero_le _
  obtain ⟨t₀, ht₀⟩ := hP x₀ hx₀
  have hsplit := ht₀.2.1
  obtain ⟨hTfin, hTcard⟩ := hC₁ fr
  set Tset := {tb | ∃ x, fr.IsAdmissible x ∧ fr.table x = tb}
  let labelsOf : (fr.TablePosition → fr.TablePosition → fr.TableEntry) →
      Finset (fr.StrictLabel 2) := fun tb =>
    if h : ∃ x, fr.IsAdmissible x ∧ fr.table x = tb then
      (hC₂ fr h.choose h.choose_spec.1).1.toFinset else ∅
  have hlab : ∀ tb, (labelsOf tb).card ≤ C₂ ^ (1 + fr.inactive.card) := by
    intro tb
    by_cases h : ∃ x, fr.IsAdmissible x ∧ fr.table x = tb
    · simp only [labelsOf, dite_eq_left h]
      rw [← Set.ncard_eq_toFinset_card _ (hC₂ fr h.choose h.choose_spec.1).1]
      exact (hC₂ fr h.choose h.choose_spec.1).2
    · simp [labelsOf, h]
  have hsub : P ⊆ hTfin.toFinset.biUnion fun tb => (labelsOf tb).image fun ℓ => (tb, ℓ) := by
    intro x hx
    obtain ⟨t, ht⟩ := hP x hx
    have hex : ∃ y, fr.IsAdmissible y ∧ fr.table y = x.1 := ⟨t, ht.1, ht.2.2.1⟩
    rw [Finset.mem_biUnion]
    refine ⟨x.1, (Set.Finite.mem_toFinset hTfin).mpr hex, ?_⟩
    rw [Finset.mem_image]
    refine ⟨x.2, ?_, rfl⟩
    simp only [labelsOf, dite_eq_left hex, Set.Finite.mem_toFinset]
    have heq := (hdec D d m fr hsplit t hex.choose ht.1 hex.choose_spec.1
      (ht.2.2.1.trans hex.choose_spec.2.symm)).2.2.2.2.1
    obtain ⟨τ, hτ, hτl, hτc, -⟩ := ht.2.2.2.2.2.2.2.2.2.2
    obtain ⟨θ, hθ, -, hθl⟩ := (Set.ext_iff.mp heq x.2).mp ⟨τ, hτ, hτc, hτl⟩
    exact ⟨θ, hθ, hθl⟩
  calc P.card ≤ (hTfin.toFinset.biUnion fun tb => (labelsOf tb).image fun ℓ => (tb, ℓ)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ tb ∈ hTfin.toFinset, ((labelsOf tb).image fun ℓ => (tb, ℓ)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _tb ∈ hTfin.toFinset, C₂ ^ (1 + fr.inactive.card) :=
        Finset.sum_le_sum fun tb _ => Finset.card_image_le.trans (hlab tb)
    _ = hTfin.toFinset.card * C₂ ^ (1 + fr.inactive.card) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ max C₁ C₂ ^ ((1 + fr.inactive.card) ^ 2) * max C₁ C₂ ^ (1 + fr.inactive.card) := by
        refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_left (le_max_right _ _) _)
        rw [← Set.ncard_eq_toFinset_card _ hTfin]
        exact hTcard.trans (Nat.pow_le_pow_left (le_max_left _ _) _)

end B0199.Moment.Means
