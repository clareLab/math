module

public import B0194.Rank.CentralizerDescent
public import B0194.Rank.IndicableRank

@[expose] public noncomputable section

namespace B0194

open MonoidAlgebra

variable {M E D : Type*} [Group M] [DivisionRing E] [DivisionRing D]
  (φ : MonoidAlgebra E M →+* D) {G : Subgroup M}
  (p : M →* G) (hp : ∀ t : G, p t = t)
  (hl : LocallyIndicable G)
  (hc : ∀ K : Subgroup M, ∀ ψ : K →* Multiplicative ℤ,
    CyclicInvariant ((divisionRank D).comap φ) ψ)
  (c : M) (hd : p c = 1) (K : Subfield D)
  (hk : ∀ t : G, Commute (groupUnit φ t) (groupUnit φ c) → ∀ e : E, φ (single t.val e) ∈ K)

include hk in
theorem scalar_mul_mem_of_commute (e : E) (t : G)
    (h : Commute (φ (single 1 e) * groupUnit φ t) (groupUnit φ c)) :
    φ (single 1 e) * groupUnit φ t ∈ K := by
  by_cases hz : φ (single 1 e) = 0
  · rw [hz, zero_mul]
    exact K.zero_mem
  have he : Commute (φ (single 1 e)) (groupUnit φ c) := by
    change φ (single 1 e) * φ (single c 1) = φ (single c 1) * φ (single 1 e)
    rw [← map_mul, ← map_mul, single_mul_single, single_mul_single]
    simp
  have ht : Commute (groupUnit φ t) (groupUnit φ c) := by
    apply mul_left_cancel₀ hz
    rw [← mul_assoc, h.eq, ← mul_assoc, ← he.eq, mul_assoc]
  change φ (single 1 e) * φ (single t.val 1) ∈ K
  rw [← map_mul, single_mul_single, one_mul, mul_one]
  exact hk t ht e

include hp hl hc hd hk in
theorem rationalSum_mul_mem_of_commute {a : Weight} {x : D}
    (h : RationalSum (φ.comp (mapDomainRingHom E G.subtype)) a x)
    (t : G) (he : Commute (x * groupUnit φ t) (groupUnit φ c)) : x * groupUnit φ t ∈ K := by
  let ψ := φ.comp (mapDomainRingHom E G.subtype)
  suffices ∀ o : Ordinal.{0}, ∀ b y, Weight.degree b = o → RationalSum ψ b y →
      ∀ u : G, Commute (y * groupUnit φ u) (groupUnit φ c) → y * groupUnit φ u ∈ K from
    this _ a x rfl h t he
  intro o
  induction o using WellFoundedLT.induction with
  | ind o ih =>
    rintro b y rfl ⟨g, S, hy⟩ u hu
    obtain ⟨T, ht⟩ := hy.normalize
    let z := y * homogeneousUnit ψ (g⁻¹, 1)
    let v := g * u
    have hz : z * groupUnit φ v = y * groupUnit φ u := by
      have hv : homogeneousUnit ψ (g⁻¹, 1) = groupUnit φ (g.val⁻¹) := by
        simp [homogeneousUnit, ψ, groupUnit]
      unfold z v
      rw [hv, mul_assoc, ← map_mul, Subgroup.coe_mul, inv_mul_cancel_left]
    rw [← hz] at hu ⊢
    by_cases hT : Subgroup.closure T = ⊥
    · have hs : T ⊆ (⊥ : Subgroup G) := fun _ h => hT.le (Subgroup.subset_closure h)
      obtain ⟨e, hy'⟩ := ht.scalar hs rfl
      have hz' : z = φ (single 1 e) := hy'.trans (by simp [ψ])
      rw [hz'] at hu ⊢
      exact scalar_mul_mem_of_commute φ c K hk e v hu
    obtain ⟨H, χ, Y, hY, hw⟩ :=
      ht.exists_lower_expansion hl (cyclicInvariant_restriction φ hc G) hT
    refine hY.mul_mem_subfield K (groupUnit φ v) fun j => ?_
    have hj := hY.commutes p hp hc v c hd hu j
    obtain ⟨w, hw', ha | ha⟩ := hw j
    · rw [ha.1, zero_mul]
      exact K.zero_mem
    exact ih _ (Weight.degree_lt hw') w _ rfl ha v hj

include hp hl hc hd hk in
theorem mem_of_commute_of_retraction {x : D}
    (hx : x ∈ subgroupDivisionClosure φ G) (he : Commute x (groupUnit φ c)) : x ∈ K := by
  by_cases hz : x = 0
  · exact hz.symm ▸ K.zero_mem
  obtain ⟨a, ha⟩ := exists_rationalSum_of_mem_divisionClosure _ hx hz
  have hh := rationalSum_mul_mem_of_commute φ p hp hl hc c hd K hk ha 1 (by simpa using he)
  simpa using hh

end B0194
