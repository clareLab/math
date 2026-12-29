module

public import B0182.Range.CoprimeAbramov
public import B0182.HostKra.PrimeField
public import B0182.Correspondence.QuotientOrder

@[expose] public section

namespace B0182

open MeasureTheory

variable {Γ Λ : Type} [AddCommGroup Γ] [AddCommGroup Λ] [Countable Λ]

theorem hasAbramovProperty_of_surjective {k m : ℕ} [NeZero m] (ht : ∀ a : Λ, m • a = 0)
    (q : Λ →+ Γ) (hq : Function.Surjective q)
    (h : HasAbramovProperty Λ k) : HasAbramovProperty Γ k := by
  intro X _ _ μ hs he ho
  let : AddAction Λ X := AddAction.compHom X q
  have hm : MeasurableConstVAdd Λ X :=
    ⟨fun γ => hs.measurableConstVAdd.measurable_const_vadd (q γ)⟩
  have hi : VAddInvariantMeasure Λ X μ :=
    ⟨fun γ s h => hs.vaddInvariantMeasure.measure_preimage_vadd (q γ) h⟩
  have := hs.measurableConstVAdd
  have := hs.vaddInvariantMeasure
  have := hs.isProbabilityMeasure
  obtain ⟨E, hfin, hE, hcover⟩ := exists_exhaustion_of_torsion ht
  let : ∀ n, Fintype (E n) := fun n => @Fintype.ofFinite _ (hfin n)
  refine (isAbramov_compHom_iff q hq μ k).1
    (h X μ ⟨hs.standardBorelSpace, hs.isProbabilityMeasure, hm, hi⟩
      ((isErgodicAction_compHom_iff q hq μ).2 he) ?_)
  intro f hf h0
  obtain ⟨g, C, hg, hC, e⟩ := exists_measurable_bound_ae_eq hf
  rw [ghkPow_congr_ae (k + 1) e,
    ghkPow_eq_of_surjective q (fun _ => ae_of_all _ fun _ => rfl) hq E hE hcover k hg hC] at h0
  apply ho f hf
  rwa [ghkPow_congr_ae (k + 1) e]

theorem hasAbramovProperty_of_prime [Countable Γ] {p k : ℕ} (hp : p.Prime)
    (ht : ∀ a : Γ, p • a = 0) (hk : k ≤ p + 2) : HasAbramovProperty Γ k := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat Γ
  refine hasAbramovProperty_of_surjective (m := p) (fun x => ?_) (spanHom p ht f) ?_
    (abramovPrimeField p k hk)
  · ext i
    simp
  · intro y
    obtain ⟨i, rfl⟩ := hf y
    refine ⟨Finsupp.single i 1, ?_⟩
    rw [spanHom_single, ZMod.val_one, one_smul]

end B0182
