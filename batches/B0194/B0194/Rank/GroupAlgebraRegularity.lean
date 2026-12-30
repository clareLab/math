module

public import B0194.Rank.LocalSubgroups
public import B0194.Rank.InnerInverse
public import B0194.Rank.SubfieldLinearization
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective

@[expose] public noncomputable section

namespace B0194

open Matrix
open scoped Classical

variable {G : Type*} [Group G] {m n : ℕ}

theorem finite_group_inner_inverse {K : Type*} [Field K] [NeZero (Nat.card G : K)]
    (A : Mat (MonoidAlgebra K G) m n) :
    ∃ B : Mat (MonoidAlgebra K G) n m, A * B * A = A := by
  let f := A.toLinearMapRight'
  let V := LinearMap.range f
  obtain ⟨p, hp⟩ := MonoidAlgebra.exists_leftInverse_of_injective V.subtype V.ker_subtype
  have : Module.Projective (MonoidAlgebra K G) V :=
    Module.projective_of_isSemisimpleRing _ _
  obtain ⟨g, hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  refine ⟨LinearMap.toMatrixRight' (g.comp p), ?_⟩
  apply Matrix.toLinearMapRight'.injective
  rw [Matrix.toLinearMapRight'_mul, Matrix.toLinearMapRight'_mul]
  have he : (LinearMap.toMatrixRight' (g.comp p)).toLinearMapRight' = g.comp p :=
    LinearMap.toMatrixRight'.symm_apply_apply _
  rw [he]
  apply LinearMap.ext
  intro x
  have hpx : p (f x) = f.rangeRestrict x := LinearMap.congr_fun hp (f.rangeRestrict x)
  change f (g (p (f x))) = f x
  rw [hpx]
  exact congrArg V.subtype (LinearMap.congr_fun hg (f.rangeRestrict x))

theorem locally_finite_inner_inverse {K : Type*} [Field K] [CharZero K]
    (hl : ∀ S : Finset G, ∃ H : Subgroup G, (∀ g ∈ S, g ∈ H) ∧ Finite H)
    (A : Mat (MonoidAlgebra K G) m n) :
    ∃ B : Mat (MonoidAlgebra K G) n m, A * B * A = A := by
  obtain ⟨H, hH, M, rfl⟩ := exists_subgroup_matrix (fun H => Finite H) hl A
  have : NeZero (Nat.card H : K) := ⟨by exact_mod_cast Nat.card_pos.ne'⟩
  obtain ⟨N, hn⟩ := finite_group_inner_inverse M
  let i := MonoidAlgebra.mapDomainRingHom K H.subtype
  refine ⟨N.map i, ?_⟩
  change M.map i * N.map i * M.map i = M.map i
  rw [← Matrix.map_mul, ← Matrix.map_mul, hn]

theorem eq_zero_of_vnRank_eq_zero (M : Mat (MonoidAlgebra ℂ G) m n)
    (hz : vnRank M = 0) : M = 0 := by
  let V := closedRange M
  have he := eq_bot_of_vnDim_eq_zero V.1 V.2.1 V.2.2 ((dim_closedRange M).trans hz)
  ext a b g
  have h : convolveCLM M (lp.single 2 (b, 1) 1) ∈ V.1 :=
    Submodule.le_topologicalClosure _ ⟨_, rfl⟩
  rw [he, Submodule.mem_bot] at h
  rw [← convolveCLM_single_one (inst := inferInstance), h]
  rfl

theorem eq_zero_of_tau_eq_zero (k : Subfield ℂ) (A : Mat (MonoidAlgebra k G) m n)
    (hz : tau k A = 0) : A = 0 := by
  apply map_toComplexHom_injective k G
  change A.map (toComplexHom k G) = (0 : Mat (MonoidAlgebra k G) m n).map (toComplexHom k G)
  rw [Matrix.map_zero _ (map_zero _)]
  exact eq_zero_of_vnRank_eq_zero _ hz

end B0194
