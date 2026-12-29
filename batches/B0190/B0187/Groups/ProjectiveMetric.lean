module

public import B0187.Groups.Projective
public import B0187.Rank.DiagonalMetric

@[expose] public section

namespace B0187

noncomputable section

open Statements
open scoped commutatorElement

variable {k R G : Type*} [Field k] [Ring R] [Group G] {n : ℕ → ℕ} {ω : Ultrafilter ℕ}
  (f : R →+* RankUltraproduct k n ω) (hn : ∀ i, 0 < n i)

def blockUnitHom : ElementaryGroup 5 R →* (RankUltraproduct k (fiveSize n) ω)ˣ :=
  (Units.map ((blockHom k n ω 5).comp f.mapMatrix).toMonoidHom).comp
    (ElementaryGroup 5 R).subtype

theorem blockUnitHom_val (g : ElementaryGroup 5 R) :
    (blockUnitHom f g).val = blockHom k n ω 5 (g.val.val.map f) := rfl

theorem blockUnitHom_injective (hf : Function.Injective f) :
    Function.Injective (blockUnitHom f) := by
  intro x y he
  have hh := congrArg Units.val he
  rw [blockUnitHom_val, blockUnitHom_val] at hh
  have hm := blockHom_injective hh
  exact Subtype.ext (Units.ext (Matrix.ext fun i j => hf (Matrix.ext_iff.mpr hm i j)))

theorem blockUnitHom_central (hf : Function.Injective f)
    (hc : ∀ z ∈ Set.center R, f z ∈ Set.center _) (g : ElementaryGroup 5 R) :
    (blockUnitHom f g).val ∈ Set.center _ ↔ g ∈ Subgroup.center (ElementaryGroup 5 R) := by
  constructor
  · intro h
    refine Subgroup.mem_center_iff.mpr fun y => blockUnitHom_injective f hf ?_
    rw [map_mul, map_mul]
    exact Units.ext (Semigroup.mem_center_iff.mp h (blockUnitHom f y).val)
  · intro h
    obtain ⟨z, hz, he⟩ := (mem_center_elementaryGroup_iff g).mp h
    rw [blockUnitHom_val, ← he]
    have hmap : (Matrix.scalar (Fin 5) z).map f = Matrix.scalar (Fin 5) (f z) := by
      ext i j
      by_cases h : i = j <;> simp [Matrix.scalar_apply, h]
    rw [hmap]
    exact blockHom_scalar _ (hc _ hz)

def adjointHom (hn : ∀ i, 0 < n i) :
    ElementaryGroup 5 R →* (RankUltraproduct k (squareSize (fiveSize n)) ω)ˣ :=
  (tensorConjugationHom k ω (n := fiveSize n) (fun i => Nat.mul_pos (by decide) (hn i))).comp
    (blockUnitHom f)

include hn in
theorem exists_projective_representation (hf : Function.Injective f)
    (hc : ∀ z ∈ Set.center R, f z ∈ Set.center _) :
    ∃ π : ProjectiveElementaryGroup R →*
        (RankUltraproduct k (squareSize (fiveSize n)) ω)ˣ,
      Function.Injective π ∧ ∀ g, π (projectiveMap R g) = adjointHom f hn g := by
  have he (g : ElementaryGroup 5 R) :
      adjointHom f hn g = 1 ↔ g ∈ Subgroup.center (ElementaryGroup 5 R) :=
    (tensorConjugationHom_eq_one_iff (n := fiveSize n) (fun i => Nat.mul_pos (by decide) (hn i))
      (blockUnitHom f g)).trans (blockUnitHom_central f hf hc g)
  let π := QuotientGroup.lift (Subgroup.center (ElementaryGroup 5 R))
    (adjointHom f hn) fun g hg => (he g).mpr hg
  refine ⟨π, (MonoidHom.ker_eq_bot_iff _).mp (eq_bot_iff.mpr ?_), fun _ => rfl⟩
  intro x hx
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center (ElementaryGroup 5 R)) x
  exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff g).mpr ((he g).mp hx))

theorem blockUnitHom_diagonal (ι : G →* Rˣ) (h : ∀ g, ∃ a b : Rˣ, ⁅a, b⁆ = ι g) (g : G) :
    (blockUnitHom f (elementaryDiagonal ι h g)).val = fiveEmbedding (f (ι g).val) := by
  rw [blockUnitHom_val, fiveEmbedding]
  congr 1
  change (B0062.diagUnit (Function.update (1 : Fin 5 → Rˣ) 0 (ι g))).val.map f = _
  ext i j
  by_cases hij : i = j <;> by_cases hi : i = 0 <;>
    simp [B0062.diagUnit_val, Matrix.diagonal_apply, hij, hi, Function.update_apply]
  all_goals split_ifs <;> simp

end

end B0187
