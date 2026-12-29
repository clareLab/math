module

public import B0177.Envelope.Example
public import B0177.Envelope.Involution
public import B0177.Realization.Denominators

public section

namespace B0177

universe u

theorem sum_self_mul_eq_zero (n : ℕ) (x : Fin n → ℚ) (h : (∑ i, x i * x i) = 0) :
    ∀ i, x i = 0 := by
  intro i
  have he := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j (_ : j ∈ Finset.univ) => mul_self_nonneg (x j))).mp h i (Finset.mem_univ i)
  exact (mul_eq_zero.mp he).elim id id

theorem IsRingEpi.surjective_of_comp {R U V : Type u} [Ring R] [Ring U] [Ring V]
    {f : R →+* U} {g : R →+* V} (a : U →+* V) (ha : a.comp f = g)
    (hU : IsVonNeumannRegular U) (hg : IsRingEpi g) : Function.Surjective a := by
  have hT : IsVonNeumannRegular a.range := by
    intro y
    obtain ⟨x, hx⟩ := RingHom.mem_range.1 y.2
    obtain ⟨b, hb⟩ := hU x
    refine ⟨a.rangeRestrict b, Subtype.ext ?_⟩
    rw [Subring.coe_mul, Subring.coe_mul, RingHom.coe_rangeRestrict, ← hx, ← map_mul,
      ← map_mul, hb]
  have hc : (RingHom.id V).comp g = a.range.subtype.comp (a.rangeRestrict.comp f) := by
    ext x
    rw [← ha]
    rfl
  obtain ⟨c, _, hc'⟩ := hg.lift (a.rangeRestrict.comp f) (RingHom.id V) a.range.subtype hc
    Subtype.val_injective hT
  intro v
  obtain ⟨x, hx⟩ := RingHom.mem_range.1 (c v).2
  exact ⟨x, hx.trans (RingHom.congr_fun hc' v)⟩

theorem epicFactorization : Statements.EpicFactorization.{u} := by
  obtain ⟨r₀, s₀, hr, hs, hs₀, hf₀, hi₀, hu, hv, he₁, he₂, hn⟩ := nonfaithful_envelopes
  have hr₀ : ¬ r₀.IsFaithful := by
    intro h
    have he : ((0, 1) : ℚ × ℚ) = 0 := hf₀.injective h rfl
    exact one_ne_zero (congrArg Prod.snd he : (1 : ℚ) = 0)
  refine ⟨?_, epi_preserves_involution, r₀, s₀, hr, hs, hs₀, hr₀, hf₀, hi₀, hu, hv, he₁, he₂,
    sum_self_mul_eq_zero, hn⟩
  intro R U V _ _ _ r s t f g hf hg he hV ht
  obtain ⟨W, _, w, j, k, hjk, _, hj, hk⟩ :=
    exists_amalgam f g s t (fun m n A => (hf A).trans (hg A).symm)
  obtain ⟨a, ha, hka⟩ := he.lift g j k hjk (hk.injective ht) hV
  have hu (b : U →+* V) (hb : b.comp f = g) : b = a := he _ b a (hb.trans ha.symm)
  refine ⟨⟨a, ha, hu⟩, fun b hb => ?_⟩
  rw [hu b hb]
  have hi : s.InducedBy a t := by
    intro m n A
    rw [← hk, ← hj A, ← hka, Matrix.map_map]
    rfl
  exact ⟨hi, hi.injective_iff ht, fun hU hg' => hg'.surjective_of_comp a ha hU⟩

end B0177
