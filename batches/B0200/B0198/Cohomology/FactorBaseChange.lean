module

public import B0198.Cohomology.FactorNorm
public import B0198.Cohomology.SplittingTower

public section

namespace B0198.Cohomology

open IntermediateField

variable {K k : Type} [Field K] [Field k] [CharZero K]
  {J : Subgroup Gal(AlgebraicClosure K/K)} {u : AlgebraicClosure K}
  {x : (absoluteUnits K).A} {a b : K}

theorem factor_norm_base (ho : IsOpen (J : Set Gal(AlgebraicClosure K/K)))
    (hu : IsQuadraticGenerator J ⊤ u) (hx : (absoluteUnits K).Invariants ⊤ x)
    (ha : u ^ 2 = algebraMap K (AlgebraicClosure K) a)
    (hb : unitValue (K := K) (L := AlgebraicClosure K) x =
      algebraMap K (AlgebraicClosure K) b) :
    IsBoundary ((absoluteUnits K).factorSet J x) ↔ ∃ z t : K, b = z ^ 2 - a * t ^ 2 := by
  refine (factor_norm_iff two_ne_zero ho hu hx).trans ?_
  rw [ha, hb]
  refine ⟨normForm_top, ?_⟩
  rintro ⟨z, t, rfl⟩
  rw [map_sub, map_mul, map_pow, map_pow]
  exact ⟨_, _, (mem_fixedField_iff _ _).mpr (fun g _ => g.commutes z),
    (mem_fixedField_iff _ _).mpr (fun g _ => g.commutes t), rfl⟩

theorem factor_norm_map (ho : IsOpen (J : Set Gal(AlgebraicClosure K/K)))
    (hu : IsQuadraticGenerator J ⊤ u) (hx : (absoluteUnits K).Invariants ⊤ x)
    (ha : u ^ 2 = algebraMap K (AlgebraicClosure K) a)
    (hb : unitValue (K := K) (L := AlgebraicClosure K) x =
      algebraMap K (AlgebraicClosure K) b)
    {i : K →+* k} {f : AlgebraicClosure K →+* AlgebraicClosure k}
    {r : Localization (absoluteUnits K) (absoluteUnits k)}
    (hf : ExtendsEmbedding i f) (hr : InducedBy r f) :
    IsBoundary (r.pull ((absoluteUnits K).factorSet J x)) ↔
      ∃ z t : k, i b = z ^ 2 - i a * t ^ 2 := by
  classical
  let : CharZero k := charZero_of_inj_zero fun n hn =>
    (Nat.cast_eq_zero (R := K)).mp (i.injective (by rwa [map_natCast, map_zero]))
  have he : r.pull ((absoluteUnits K).factorSet J x) =
      (absoluteUnits k).factorSet (J.comap r.res) (r.incl x) := by
    funext g h
    change r.incl (if r.res g ∈ J ∨ r.res h ∈ J then 0 else x) =
      if r.res g ∈ J ∨ r.res h ∈ J then 0 else r.incl x
    split
    · exact map_zero _
    · rfl
  rw [he]
  refine factor_norm_base (ho.preimage r.continuous)
    (local_generator r f (fun _ => trivial) hr.2 hu) ?_ ?_ ?_
  · intro g _
    rw [← r.equivariant, hx _ trivial]
  · rw [← map_pow, ha, hf]
  · rw [hr.2, hb, hf]

end B0198.Cohomology
