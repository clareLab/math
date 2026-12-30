module

public import B0192.Hughes.GradedIndependence
public import B0192.Hughes.ScalarIndependence
public import B0192.GraphRing.TransportRank

public section

namespace B0192.CrossedProduct

universe u

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)
  {Q I μ ν : Type*} [Group Q] {E : DivRep (X.sub ⊤)}

theorem linearIndependent_translates (he : X.IsHughesFree ⊤ E)
    (π : G →* Q) (hq : IsLocallyIndicable Q)
    (r : μ → Q) (c : ν → Q) (b : I → Q) (S : Finset I) (hs : S.Nonempty)
    (hb : Set.InjOn b S) (A : I → μ → ν →₀ K) (d : I → μ → G)
    (ha : ∀ a ∈ S, ∀ i j, A a i j ≠ 0 → π (d a i) * c j = r i * b a)
    (hl : ∀ a ∈ S, LinearIndependent K (A a)) :
    let f := (X.totalMap E).comp X.coeff
    LinearIndependent E.D (fun i => ∑ a ∈ S,
      X.totalMap E (X.unit (d a i)) • (A a i).mapRange f (map_zero f)) := by
  intro f
  let L : Subgroup G := ⊤
  let v (a i) := X.lift L ⟨d a i, Subgroup.mem_top _⟩
  let M (a : I) (i : μ) :=
    (X.unitHom E (v a i) : E.D) • (A a i).mapRange f (map_zero f)
  refine linearIndependent_sum_of_homogeneous_entries (φ := X.unitHom E)
    (π.comp L.subtype) (X.degree_surjective L) ?_ hq r c b S hs hb M ?_ ?_
  · intro P β _
    exact isPowerIndependent_of_finitely (X.degree_negOne L) (X.unitHom_negOne E)
      (X.isFinitelyPowerIndependent_of_isHughesFree he) β
  · intro a h i j hn
    have hz : A a i j ≠ 0 := by
      intro h0
      apply hn
      simp only [M, Finsupp.smul_apply, Finsupp.mapRange_apply, h0, map_zero, smul_zero]
    obtain ⟨e, he'⟩ := X.conj (d a i) (A a i j)
    have ht : M a i j = X.totalMap E (X.coeff e * X.unit (d a i)) := by
      change X.totalMap E (X.unit (d a i)) * X.totalMap E (X.coeff (A a i j)) = _
      rw [← map_mul, he']
    have hen : e ≠ 0 := fun h0 => hn (by rw [ht, h0, map_zero, zero_mul, map_zero])
    refine ⟨X.termUnit L e hen (Subgroup.mem_top (d a i)), ht, ?_⟩
    rw [MonoidHom.comp_apply, Subgroup.subtype_apply, X.degree_termUnit]
    exact ha a h i j hz
  · exact fun a h => linearIndependent_mul_mapRange (hl a h) f (fun i => X.unitHom E (v a i))

end B0192.CrossedProduct
