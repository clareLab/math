module

public import B0194.Rank.RelativeIntegrality
public import B0194.Rank.TwistedRank
public import B0194.Rank.CyclicCommutation

@[expose] public noncomputable section

namespace B0194

open MonoidAlgebra
open scoped Classical

variable {G Q : Type*} [Group G] [Group Q] {d : ℕ}
  (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ)

theorem cyclicInvariant_twistedRank [NeZero d] (H : Subgroup G) (χ : H →* Multiplicative ℤ) :
    CyclicInvariant (twistedRank π) χ := by
  intro C _ _ b T m n A l s e f
  let L (a : ℕ) := (Fintype.equivFin (Fin a × Fin d)).symm
  let B := fun g : H => Matrix.of fun i : Fin (Fintype.card (Fin m × Fin d)) =>
    fun j : Fin (Fintype.card (Fin n × Fin d)) =>
      A g (L m i).1 (L n j).1 * (π g.val).val (L m i).2 (L n j).2
  have ha : (twistOf π (subgroupSum T A)).submatrix (L m) (L n) = subgroupSum T B := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.submatrix_apply, twistOf, subgroupSum, twistEntry_sum,
      twistEntry_single, B, Matrix.of_apply]
  have he : (twistOf π (cyclicExpansion χ b T A e f)).submatrix (L l) (L s) =
      cyclicExpansion χ b T B (exchangeEquiv (Fin d) e) (exchangeEquiv (Fin d) f) := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.submatrix_apply, twistOf, cyclicExpansion, twistEntry_sum,
      exchangeEquiv_apply, B, Matrix.of_apply, L, Equiv.symm_apply_apply]
    refine Finset.sum_congr rfl fun g _ => ?_
    split
    · rw [twistEntry_single]
    · rw [twistEntry_zero]
  have hh := cyclicInvariant_vnRank H χ C b T _ _ B _ _
    (exchangeEquiv (Fin d) e) (exchangeEquiv (Fin d) f)
  change vnRank (cyclicExpansion χ b T B (exchangeEquiv (Fin d) e) (exchangeEquiv (Fin d) f)) =
    (Fintype.card C : ℝ) * vnRank (subgroupSum T B) at hh
  rw [← he, ← ha, vnRank_submatrix_equiv, vnRank_submatrix_equiv] at hh
  rw [twistedRank_apply, twistedRank_apply, twist_eq_twistOf, twist_eq_twistOf, hh, mul_div_assoc]

theorem LocallyIndicable.twists_of_kernel (hl : LocallyIndicable Q) (f : G →* Q)
    (hi : IntegralRanks f.ker) (ht : Twists (π.comp f.ker.subtype)) : Twists π := by
  by_cases hd : d = 0
  · exact twists_of_dimension_zero π hd
  let : NeZero d := ⟨hd⟩
  let r := twistedRank π
  let s := vnRankSylvester G
  have ha := (twistedRank_agrees_iff π f.ker).mpr ht
  have h (m n) (A : Mat (MonoidAlgebra ℂ G) m n) :
      ∃ z : ℤ, (r.rank A + s.rank A) / 2 = z := by
    refine integral_of_relative_cyclicInvariant (K := f.ker) (r := r.average s) ?_ ?_ m n A
    · intro a c B
      obtain ⟨z, hz⟩ := hi a c B
      refine ⟨z, ?_⟩
      change ((twistedRank π).rank (B.map (mapDomain f.ker.subtype)) +
        vnRank (B.map (mapDomain f.ker.subtype))) / 2 = _
      rw [ha a c B, vnRank_map_injective _ f.ker.subtype_injective, hz]
      ring
    intro H hn hg
    obtain ⟨χ, hp, _⟩ := hl.exists_relative_character f H hg hn
    exact ⟨χ, hp, (cyclicInvariant_twistedRank π H χ).average (cyclicInvariant_vnRank H χ)⟩
  intro m n A
  have he := (r.eq_of_integral_average s h A).1
  change (twistedRank π).rank A = vnRank A at he
  rwa [twistedRank_apply, div_eq_iff (by exact_mod_cast hd : (d : ℝ) ≠ 0),
    mul_comm _ (d : ℝ)] at he

theorem twists_of_indicable_quotient (K : Subgroup G) [K.Normal]
    (hl : LocallyIndicable (G ⧸ K)) (hi : IntegralRanks K)
    (ht : Twists (π.comp K.subtype)) : Twists π := by
  apply hl.twists_of_kernel π (QuotientGroup.mk' K)
  · rwa [QuotientGroup.ker_mk']
  rwa [QuotientGroup.ker_mk']

end B0194
