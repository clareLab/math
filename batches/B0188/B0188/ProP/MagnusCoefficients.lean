module

public import B0183.ProP.MagnusApproximation

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open MonoidAlgebra IsLocalRing B0176.Series B0183.Series

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {p : ℕ} [Fact p.Prime] {X : Type w}
  {R : Type u} [CommRing R] (I : Ideal R) [IsAdicComplete I R] (hp : (p : R) ∈ I)
  (hG : IsProPGroup p G) (b : FreeProPBasis p G X)

def magnus : G →* Series R X where
  toFun g := magnusExpansion I hp hG b (groupElement R g)
  map_one' := by
    have he : groupElement R (1 : G) = 1 := by
      refine Subtype.ext (funext fun U => ?_)
      change single (QuotientGroup.mk' U.toSubgroup 1) (1 : R) = 1
      rw [map_one, ← one_def]
    rw [he, map_one]
  map_mul' g h := by
    rw [← map_mul]
    apply congrArg
    refine Subtype.ext (funext fun U => ?_)
    change single (QuotientGroup.mk' U.toSubgroup (g * h)) (1 : R) =
      single (QuotientGroup.mk' U.toSubgroup g) 1 * single (QuotientGroup.mk' U.toSubgroup h) 1
    rw [single_mul_single, mul_one, map_mul]

theorem magnus_generator (x : X) :
    magnus I hp hG b (b.generators x) = 1 + letter x :=
  magnusExpansion_generator I hp hG b x

theorem magnus_congr (w : List X) (n : ℕ) :
    ∃ U : OpenNormalSubgroup G, ∀ g h : G,
      QuotientGroup.mk' U.toSubgroup g = QuotientGroup.mk' U.toSubgroup h →
        (magnus I hp hG b g).coeff w - (magnus I hp hG b h).coeff w ∈ I ^ n := by
  obtain ⟨U, hU⟩ := exists_quotientSeriesEval_coeff_mem I hp hG b n w
  refine ⟨U, fun g h he => hU (magnus I hp hG b g - magnus I hp hG b h) ?_⟩
  rw [← quotientEvaluation_basisEvaluation, map_sub, map_sub, sub_eq_zero]
  change quotientEvaluation R U (basisEvaluation I hp hG b
    (magnusExpansion I hp hG b (groupElement R g))) = quotientEvaluation R U
    (basisEvaluation I hp hG b (magnusExpansion I hp hG b (groupElement R h)))
  rw [basisEvaluation_magnusExpansion, basisEvaluation_magnusExpansion]
  exact congrArg (fun z => single z (1 : R)) he

theorem magnus_constant (g : G) : (magnus I hp hG b g).coeff [] = 1 := by
  let f := constantCoeff.toMonoidHom.comp (magnus I hp hG b)
  have hc : Subgroup.closure (Set.range b.generators) ≤ f.ker := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨x, rfl⟩
    change (magnus I hp hG b (b.generators x)).coeff [] = 1
    simp [magnus_generator, B0176.Series.coeff_one, letter]
  rw [IsHausdorff.eq_iff_smodEq (I := I)]
  intro n
  obtain ⟨U, hU⟩ := magnus_congr I hp hG b [] n
  let q := QuotientGroup.mk' U.toSubgroup
  have hm : q g ∈ (Subgroup.closure (Set.range b.generators)).map q := by
    refine (Subgroup.closure_le _).mpr ?_ (b.mem_closure hG U (q g))
    rintro _ ⟨x, rfl⟩
    exact ⟨_, Subgroup.subset_closure ⟨x, rfl⟩, rfl⟩
  obtain ⟨h, hh, he⟩ := hm
  have h1 : (magnus I hp hG b h).coeff [] = 1 := hc hh
  rw [SModEq.sub_mem, ← h1]
  exact mem_adicLevel_self_iff.mpr (hU g h he.symm)

theorem magnus_linear_mul (g h : G) (x : X) :
    (magnus I hp hG b (g * h)).coeff [x] =
      (magnus I hp hG b g).coeff [x] + (magnus I hp hG b h).coeff [x] := by
  rw [map_mul, Series.coeff_mul]
  simp [Finset.sum_range_succ, magnus_constant, add_comm]

end B0188
