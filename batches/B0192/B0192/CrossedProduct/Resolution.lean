module

public import B0192.CrossedProduct.ProjectiveKernel
public import B0192.CrossedProduct.SecondSyzygy
public import B0192.CrossedProduct.RowKernel

public section

namespace B0192

universe u

variable {R : Type u} [Ring R] {D : Type*} [DivisionRing D] [Module R D]
  (φ : R →+* D) (hs : ∀ (r : R) (d : D), r • d = φ r * d) (hi : Function.Injective φ)

include hs hi

theorem fg_ker_of_resolution {n : ℕ} (f : (Fin n → R) →ₗ[R] R)
    {C E F L : Type*} [AddCommGroup C] [Module R C] [AddCommGroup E] [Module R E]
    [AddCommGroup F] [Module R F] [AddCommGroup L] [Module R L]
    [Module.Projective R E] [Module.Projective R F] [Module.Projective R L]
    (p : R →ₗ[R] C) (hp : Function.Surjective p) (hf : f.range = p.ker)
    (q : E →ₗ[R] C) (g : F →ₗ[R] E) (d : L →ₗ[R] F)
    (hq : Function.Surjective q) (hg : g.range = q.ker)
    (hd : d.range = g.ker) (hin : Function.Injective d)
    (he : ∀ b : L →ₗ[R] R, ∃ t : F →ₗ[R] D, ∀ x, t (d x) = φ (b x)) :
    f.ker.FG := by
  let e := (LinearEquiv.ofInjective d hin).trans (LinearEquiv.ofEq _ _ hd)
  have : Module.Projective R g.ker := Module.Projective.of_equiv e
  let a : R →ₗ[R] D :=
    { toFun := φ
      map_add' := map_add φ
      map_smul' := fun r x => by
        change φ (r * x) = r • φ x
        rw [hs, map_mul] }
  have ht (l : g.ker →ₗ[R] R) : ∃ t : F →ₗ[R] D, ∀ x : g.ker, t x.val = a (l x) := by
    obtain ⟨t, h⟩ := he (l.comp e.toLinearMap)
    refine ⟨t, fun x => ?_⟩
    obtain ⟨y, rfl⟩ := e.surjective x
    exact h y
  obtain ⟨hP, h⟩ := second_syzygy_transfer a f p g q hp hq hf hg ht
  exact fg_of_projective_of_extend φ hs hi f.ker h

theorem isLeftCoherent_of_resolution
    (h : ∀ I : Ideal R, I.FG →
      ∃ (E F L : Type u) (_ : AddCommGroup E) (_ : Module R E)
        (_ : AddCommGroup F) (_ : Module R F) (_ : AddCommGroup L) (_ : Module R L)
        (_ : Module.Projective R E) (_ : Module.Projective R F) (_ : Module.Projective R L)
        (q : E →ₗ[R] R ⧸ I) (g : F →ₗ[R] E) (d : L →ₗ[R] F),
        Function.Surjective q ∧ g.range = q.ker ∧ d.range = g.ker ∧ Function.Injective d ∧
        ∀ b : L →ₗ[R] R, ∃ t : F →ₗ[R] D, ∀ x, t (d x) = φ (b x)) :
    IsLeftCoherent R := by
  apply isLeftCoherent_iff_fg_row.mpr
  intro n v
  let f := rowMap v
  obtain ⟨E, F, L, _, _, _, _, _, _, hE, hF, hL, q, g, d, hq, hg, hd, hin, he⟩ :=
    h f.range (Submodule.fg_range f)
  exact fg_ker_of_resolution φ hs hi f f.range.mkQ f.range.mkQ_surjective
    (Submodule.ker_mkQ _).symm q g d hq hg hd hin he

end B0192
