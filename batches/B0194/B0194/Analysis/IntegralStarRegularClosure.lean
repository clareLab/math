module

public import B0194.Rank.StarRegularClosure
public import B0194.Analysis.LocallyFiniteLocalization

@[expose] public noncomputable section

namespace B0194

universe u

variable {R U : Type*} [Ring R] [Ring U] [StarRing U]

theorem starRegularClosure_eq_divisionClosure (T : Subring U) (hs : ∀ x ∈ T, star x ∈ T)
    (hu : ∀ x : divisionClosure T, x ≠ 0 → IsUnit x) :
    starRegularClosure T = divisionClosure T := by
  refine le_antisymm (sInf_le ⟨le_divisionClosure T, fun _ => star_mem_divisionClosure T hs,
    ?_⟩) (divisionClosure_le_starRegularClosure T)
  intro x hx
  by_cases hz : x = 0
  · exact ⟨x, hx, by rw [hz, zero_mul, zero_mul]⟩
  let a : divisionClosure T := ⟨x, hx⟩
  obtain ⟨b, hb, _⟩ := isUnit_iff_exists.mp (hu a (fun h => hz (congrArg Subtype.val h)))
  exact ⟨b.val, b.property, by rw [show x * b.val = 1 from congrArg Subtype.val hb, one_mul]⟩

theorem divisionClosure_units_iff (T : Subring U) (hs : ∀ x ∈ T, star x ∈ T) :
    (∀ x : divisionClosure T, x ≠ 0 → IsUnit x) ↔
      ∀ x : starRegularClosure T, x ≠ 0 → IsUnit x := by
  constructor
  · intro hu
    rwa [starRegularClosure_eq_divisionClosure T hs hu]
  intro hu x hx
  let a : starRegularClosure T := ⟨x.val, divisionClosure_le_starRegularClosure T x.property⟩
  have ha : a ≠ 0 := fun h =>
    hx (Subtype.ext (congrArg (fun y : starRegularClosure T => y.val) h))
  obtain ⟨b, hab, hba⟩ := isUnit_iff_exists.mp (hu a ha)
  have he : x.val * b.val = 1 := congrArg Subtype.val hab
  have hf : b.val * x.val = 1 := congrArg Subtype.val hba
  exact isUnit_iff_exists.mpr ⟨⟨b.val, inv_mem_divisionClosure T x.property he hf⟩,
    Subtype.ext he, Subtype.ext hf⟩

namespace GroupVonNeumannAlgebra

variable {G : Type*} [Group G]

theorem integral_map_iff (f : R →+* Unbounded G) :
    (∀ m n (A : Mat R m n), ∃ z : ℤ, (affiliatedRank G).rank (A.map f) = z) ↔
      ∀ x : divisionClosure f.range, x ≠ 0 → IsUnit x := by
  let ρ := affiliatedRank G
  have hz (x : Unbounded G) (hx : ρ.scalarRank x = 0) : x = 0 :=
    congrArg (fun M => M 0 0)
      (affiliatedRank_faithful (Matrix.of fun (_ _ : Fin 1) => x) hx)
  have hu (x : Unbounded G) (hx : ρ.scalarRank x = 1) : IsUnit x :=
    isUnit_of_scalar_matrix _ ((isUnit_iff_rank _).mpr (by rwa [Nat.cast_one]))
  rw [← ρ.integral_iff_isUnit f.range hz hu]
  constructor
  · intro hi a b A ha
    choose B hb using fun i j => show ∃ z, f z = A i j from ha i j
    rw [show A = (Matrix.of B).map f from Matrix.ext fun i j => (hb i j).symm]
    exact hi _ _ _
  exact fun hi _ _ A => hi _ _ _ fun i j => ⟨A i j, rfl⟩

theorem integralStarRegularClosure : Statements.IntegralStarRegularClosure.{u} := by
  intro G _
  refine ⟨Unbounded G, inferInstance, inferInstance, groupAlgebra G, isAffiliatedRing G,
    groupAlgebra_injective, fun k hk => ?_⟩
  let f := subfieldAlgebra G k
  have hs : ∀ x ∈ f.range, star x ∈ f.range := by
    rintro _ ⟨a, rfl⟩
    exact star_mem_subfieldAlgebra k hk a
  have hr (m n) (A : Mat (MonoidAlgebra k G) m n) :
      (affiliatedRank G).rank (A.map f) = tau k A :=
    affiliatedRank_groupAlgebra (A.map (toComplexHom k G))
  have hi := integral_map_iff f
  simp only [hr] at hi
  exact ⟨hi.trans (divisionClosure_units_iff f.range hs),
    fun h => starRegularClosure_eq_divisionClosure f.range hs (hi.mp h)⟩

end GroupVonNeumannAlgebra

end B0194
