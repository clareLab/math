module

public import B0177.Profile.Polymatroid
public import B0177.Profile.Projection
public import B0177.Realization.Criterion

@[expose] public noncomputable section

namespace B0177

open Matrix PPFormula

universe u

namespace RankProfile

variable {R : Type u} [Ring R] {N m : ℕ} {n l : Fin N → ℕ} (r : SylvesterRank R)
    (A : ∀ i, RM R m (n i)) (B : ∀ i, RM R m (l i))

theorem profile_le (C : ∀ i, RM R (l i) (n i)) (h : ∀ i, B i * C i = A i) :
    profile r A ≤ profile r B := by
  intro S
  rw [← dim_sumImage, ← dim_sumImage]
  refine dim_le_of_implies r (sumImage_implies _ _ _ fun M _ _ i hi x => ?_)
  rw [← h i, mul_smulVec]
  exact mem_sumImage B S i hi _

theorem profile_projection (h : IsVonNeumannRegular R) :
    ∃ e : Fin N → RM R m m, (∀ i, e i * e i = e i) ∧ profile r A =
      profile r (n := fun _ => m) e := by
  choose e C he hA hC using fun i => h.projection (A i)
  exact ⟨e, he, le_antisymm (profile_le r A (l := fun _ => m) e A hA)
    (profile_le r (n := fun _ => m) e A C hC)⟩

theorem profile_map {U : Type u} [Ring U] {s : SylvesterRank U} {f : R →+* U}
    (h : r.InducedBy f s) : profile r A = profile s (n := n) (fun i => (A i).map f) := by
  funext S
  unfold profile
  rw [← h]
  congr 1
  ext i j
  simp only [Matrix.map_apply, Matrix.submatrix_apply, columns, Matrix.of_apply]
  split <;> simp

theorem mem_regularProfiles {r : SylvesterRank R} (h : r.IsRegular) :
    profile r A ∈ regularProfiles.{u} N := by
  obtain ⟨U, _, s, f, hU, hs, hf⟩ := h.faithful
  obtain ⟨e, he, hh⟩ := profile_projection s (n := n) (fun i => (A i).map f) hU
  exact ⟨U, inferInstance, s, m, e, hU, hs, he, (profile_map r A hf).trans hh⟩

theorem mem_regularProfiles_of_algebra (K : Type*) [Field K] [Algebra K R] :
    profile r A ∈ regularProfiles.{u} N := by
  obtain ⟨U, _, _, s, f, hU, _, hf⟩ := algebraRankRegular K R r
  exact mem_regularProfiles A ⟨U, inferInstance, s, f.toRingHom, hU, hf⟩

theorem regularProfiles_polymatroid {h : Profile N} (hh : h ∈ regularProfiles.{u} N) :
    IsPolymatroid h := by
  obtain ⟨U, _, s, m, e, _, _, _, rfl⟩ := hh
  exact matrixRankPolymatroid U s N m (fun _ => m) e

end RankProfile

open RankProfile

theorem regularRankProfiles : Criteria.RegularRankProfiles.{u} := by
  intro N
  ext h
  constructor
  · rintro ⟨R, _, r, m, n, A, hr, rfl⟩
    exact mem_regularProfiles A hr
  · rintro ⟨U, _, s, m, e, hU, _, _, rfl⟩
    exact ⟨U, inferInstance, s, m, fun _ => m, e,
      ⟨U, inferInstance, s, RingHom.id U, hU, fun _ => rfl⟩, rfl⟩

end B0177
