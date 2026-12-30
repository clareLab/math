module

public import B0194.Rank.LaurentSpecialization
public import B0194.Rank.LaurentRestriction

@[expose] public noncomputable section

namespace B0194

open MonoidAlgebra

variable {M E D : Type*} [Group M] [DivisionRing E] [DivisionRing D]
  {φ : MonoidAlgebra E M →+* D} {G : Subgroup M} {x : D} {X : ℤ → D}

def groupUnit (φ : MonoidAlgebra E M →+* D) : M →* D where
  toFun g := φ (single g 1)
  map_one' := by rw [← MonoidAlgebra.one_def, map_one]
  map_mul' g h := by rw [← map_mul, single_mul_single, mul_one]

theorem commute_groupUnit_iff {t c : M} :
    Commute (x * groupUnit φ t) (groupUnit φ c) ↔
      x * groupUnit φ (t * c * t⁻¹) = groupUnit φ c * x := by
  have he : x * groupUnit φ (t * c * t⁻¹) * groupUnit φ t =
      x * groupUnit φ t * groupUnit φ c := by
    rw [mul_assoc, ← map_mul, mul_assoc (t * c), inv_mul_cancel, mul_one, map_mul, mul_assoc]
  have hn := (Group.isUnit t).map (groupUnit φ)
  constructor
  · intro h
    apply mul_right_cancel₀ hn.ne_zero
    rw [he, mul_assoc (groupUnit φ c)]
    exact h
  · intro h
    change x * groupUnit φ t * groupUnit φ c = groupUnit φ c * (x * groupUnit φ t)
    rw [← he, h, mul_assoc]

theorem LaurentEvaluation.commutes
    (p : M →* G) (hp : ∀ t : G, p t = t)
    (hc : ∀ K : Subgroup M, ∀ ψ : K →* Multiplicative ℤ,
      CyclicInvariant ((divisionRank D).comap φ) ψ)
    {H : Subgroup G} {χ : H →* Multiplicative ℤ}
    (hx : LaurentEvaluation (φ.comp (mapDomainRingHom E G.subtype)) χ x X)
    (t c : M) (hd : p c = 1) (he : Commute (x * groupUnit φ t) (groupUnit φ c)) :
    ∀ d, Commute (X d * groupUnit φ t) (groupUnit φ c) := by
  rw [commute_groupUnit_iff] at he
  intro d
  rw [commute_groupUnit_iff]
  exact hx.intertwines p hp hc (t * c * t⁻¹) c (by simp [hd]) hd he d

theorem LaurentEvaluation.mul_mem_subfield {H : Subgroup G} {χ : H →* Multiplicative ℤ}
    (hx : LaurentEvaluation (φ.comp (mapDomainRingHom E G.subtype)) χ x X)
    (K : Subfield D) (y : D) (hk : ∀ i, X i * y ∈ K) : x * y ∈ K := by
  obtain ⟨n, hn⟩ := hx.boundedBelow
  have he : RegularAtOne (PowerSeries.C y) y := by
    simpa [evaluationAtOne_C] using RegularAtOne.polynomial (Polynomial.C y)
  apply ((hx.regularAtOne n hn).mul he).mem_subfield
  intro i
  rw [PowerSeries.coeff_mul_C, laurentShift_coeff]
  exact hk _

theorem RationalExpression.exists_lower_expansion
    {ψ : MonoidAlgebra E G →+* D} (hl : LocallyIndicable G)
    (hc : ∀ K : Subgroup G, ∀ χ : K →* Multiplicative ℤ,
      CyclicInvariant ((divisionRank D).comap ψ) χ)
    {S : Set G} {a : Weight} (h : RationalExpression ψ true 1 S a x)
    (hs : Subgroup.closure S ≠ ⊥) :
    ∃ (H : Subgroup G) (χ : H →* Multiplicative ℤ) (Y : ℤ → D),
      LaurentEvaluation ψ χ x Y ∧ ∀ i, LowerSum ψ a (Y i) := by
  classical
  let H := Subgroup.closure S
  obtain ⟨χ, t, ht, hn⟩ := exists_character_ne_one hl h.finite hs
  let f (z : G) := if hz : z ∈ H then (χ ⟨z, hz⟩).toAdd else 0
  have hf (z : H) : f z = (χ z).toAdd := by simp [f, z.property]
  obtain ⟨Y, hy, he⟩ := h.expansion (divisionRank D) (divisionRank_faithful D)
    (divisionRank_isUnit D) (fun _ _ _ => rfl) (hc H χ) f hf
    (fun _ _ _ _ => isUnit_iff_ne_zero.mpr) Subgroup.subset_closure H.one_mem le_rfl
  refine ⟨H, χ, Y, hy, fun i => ?_⟩
  rcases he i with hh | ⟨hi, _, hh⟩
  · exact hh
  have hf1 : f 1 = 0 := by simpa using hf 1
  exact (hn (Multiplicative.toAdd.injective
    ((hf t).symm.trans (hh (hi.symm.trans hf1) t ht)))).elim

end B0194
