module

public import B0199.Moment.Local.LocalReciprocity
public import B0199.Moment.Local.PhaseConditions

public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic NumberField B0199.Moment

theorem tameReciprocityConditional : TameReciprocityConditional := by
  intro hR p _ hp2 hCI K L _ _ _ _ _ ζ hζ ω hω hcoc Zs τ φ hZ hout
  classical
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨inv, hinv0, hrec, ⟨c, hnorm⟩, -⟩ := hCI K L
  have hloc : ∀ q ∈ Zs, inv (.inl q) (fun g h => ω g.1 h.1) =
      (c : ZMod p) * rootLog hζ (relationError (φ q) (τ q) (Ideal.absNorm q.asIdeal) ω) := by
    intro q hq'
    obtain ⟨hpq, hN, hτ, hφD, hφ, hinf⟩ := hZ q hq'
    exact local_invariant hR hp2 (inv (.inl q)) (hinv0 (.inl q)) c
      (fun x π φ' hx hxI hπ hφ' => hnorm q x π φ' hpq hN hx hxI hπ hφ') hζ hpq hN (τ q) (φ q)
      hτ hφD hφ ω hω hcoc hinf
  have hzero : ∀ v, (∀ q ∈ Zs, v ≠ .inl q) → inv v (fun g h => ω g.1 h.1) = 0 := by
    intro v hv
    obtain ⟨b, hb, hdb⟩ := hout v hv
    exact hdb ▸ hinv0 v b hb
  have hfs : ∑ᶠ v, inv v (fun g h => ω g.1 h.1) =
      ∑ q ∈ Zs, inv (.inl q) (fun g h => ω g.1 h.1) := by
    rw [finsum_eq_sum_of_support_subset (s := Zs.image Sum.inl)]
    · exact Finset.sum_image (fun a _ b _ h => Sum.inl_injective h)
    · intro v hv
      by_contra hni
      apply hv
      apply hzero v
      intro q hq e
      apply hni
      rw [e]
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hq)
  have hsum := (hrec ω hω hcoc).2
  rw [hfs, Finset.sum_congr rfl hloc, ← Finset.mul_sum] at hsum
  have h1 : ∑ q ∈ Zs, rootLog hζ (relationError (φ q) (τ q) (Ideal.absNorm q.asIdeal) ω) = 0 :=
    (mul_eq_zero.mp hsum).resolve_left c.ne_zero
  rw [← map_sum] at h1
  exact (rootLog hζ).map_eq_zero_iff.mp h1

end B0199.Moment.Local
