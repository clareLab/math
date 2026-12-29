module

public import B0177.Discrete.Countable
public import B0177.Envelope.Uniqueness
public import B0177.Realization.Criterion

@[expose] public noncomputable section

namespace B0177

universe u v

theorem SylvesterRank.InducedBy.injective_iff {R U : Type u} [Ring R] [Ring U]
    {r : SylvesterRank R} {s : SylvesterRank U} {f : R →+* U} (h : r.InducedBy f s)
    (hs : s.IsFaithful) : Function.Injective f ↔ r.IsFaithful := by
  refine ⟨fun hf m n A hA => ?_, h.injective⟩
  have he := hs (A.map f) ((h A).trans hA)
  ext i j
  apply hf
  exact (congrArg (fun M => M i j) he).trans (map_zero f).symm

open Discrete

theorem exists_algebra_denominators (K : Type u) [Field K] (A : Type u) [Ring A]
    [Algebra K A] (r : SylvesterRank A) :
    ∃ (U : Type u) (_ : Ring U) (_ : Algebra K U) (s : SylvesterRank U) (f : A →ₐ[K] U),
      IsVonNeumannRegular U ∧ s.IsFaithful ∧ r.InducedBy f.toRingHom s ∧
        ∀ d, r.HasDenominator d → s.HasDenominator d := by
  let R : RankedAlgebra K := ⟨A, r⟩
  refine ⟨NullQuotient (limitRank R), inferInstance, inferInstance, nullRank (limitRank R),
    (RingCon.mkₐ K (nullCon (limitRank R))).comp (limitHom R), ?_, nullRank_isFaithful _,
    RankedAlgebra.inducedBy_comp (limitHom_inducedBy R) (nullRank_inducedBy _),
    fun _ h => SylvesterRank.HasDenominator.nullRank (limit_hasDenominator R h)⟩
  intro q
  obtain ⟨x, rfl⟩ := RingCon.mkₐ_surjective (α := K) (nullCon (limitRank R)) q
  obtain ⟨y, hy⟩ := limit_inner_inverse R x
  exact ⟨(nullCon (limitRank R)).mk' y, mk_inner_inverse _ hy⟩

theorem SylvesterRank.InducedBy.isRegular_iff {R U : Type u} [Ring R] [Ring U]
    {r : SylvesterRank R} {s : SylvesterRank U} {f : R →+* U} (h : r.InducedBy f s) :
    r.IsRegular ↔ s.IsRegular := by
  have he (x : R) : s.rankOf (f x) = r.rankOf x := h (Matrix.of fun _ _ => x : RM R 1 1)
  rw [regularRankCriterion R r, regularRankCriterion U s]
  refine forall_congr' fun p => imp_congr_right fun _ => ?_
  rw [← he, ← he, map_pow, map_natCast]

theorem regularRealization : Statements.RegularRealization.{u, v} := by
  refine ⟨?_, ?_, fun R U _ _ r s f h => h.isRegular_iff⟩
  · intro R _ r
    refine ⟨regularRankCriterion R r, fun hr => hr.rankOf_natCast_sq, fun hr => ?_⟩
    obtain ⟨U, _, s, f, hu, hs, hf, hc, hd⟩ := faithfulRegularRealization R r hr
    exact ⟨U, inferInstance, s, f, hu, hs, hf, hf.injective_iff hs, hc, hd⟩
  intro k _ A _ _ r
  have := r.nontrivial
  set f : k →+* A := algebraMap k A
  have hf : Function.Injective f := f.injective
  set e₀ : k ≃ Set.range f := Equiv.ofInjective f hf
  let _ : Field (Set.range f) := e₀.symm.field
  let ι : Set.range f →+* A :=
    { toFun := Subtype.val
      map_one' := by
        show f 1 = 1
        rw [map_one]
      map_mul' := fun x y => by
        show f (e₀.symm x * e₀.symm y) = x.val * y.val
        rw [map_mul, Equiv.apply_ofInjective_symm hf x, Equiv.apply_ofInjective_symm hf y]
      map_zero' := by
        show f 0 = 0
        rw [map_zero]
      map_add' := fun x y => by
        show f (e₀.symm x + e₀.symm y) = x.val + y.val
        rw [map_add, Equiv.apply_ofInjective_symm hf x, Equiv.apply_ofInjective_symm hf y] }
  have hι : ∀ c : Set.range f, ∀ a : A, ι c * a = a * ι c := by
    rintro ⟨_, c, rfl⟩ a
    exact Algebra.commutes c a
  let _ : Algebra (Set.range f) A := RingHom.toAlgebra' ι hι
  obtain ⟨U, _, _, s, g, hU, hs, hg, hd⟩ :=
    exists_algebra_denominators (Set.range f) A r
  have hcen : ∀ c : k, ∀ u : U, g (f c) * u = u * g (f c) := by
    intro c u
    have h : f c = algebraMap (Set.range f) A (e₀ c) := rfl
    rw [h, AlgHom.commutes]
    exact Algebra.commutes _ u
  choose b hb using hU
  let V := RingTerm.subring g.toRingHom b
  let φ : A →+* V := g.toRingHom.codRestrict V fun x => ⟨RingTerm.const x, rfl⟩
  have hc : ∀ c : k, ∀ x : V, φ (f c) * x = x * φ (f c) :=
    fun c x => Subtype.ext (hcen c x.val)
  let _ : Algebra k V := RingHom.toAlgebra' (φ.comp f) hc
  let ψ : A →ₐ[k] V := { φ with commutes' := fun c => rfl }
  have ht : (s.comap V.subtype).IsFaithful := by
    intro m n M hM
    have H := hs (M.map V.subtype) hM
    ext i j
    exact congrArg (fun N => N i j) H
  have hψ : r.InducedBy ψ.toRingHom (s.comap V.subtype) := by
    intro m n M
    exact hg M
  refine ⟨V, inferInstance, inferInstance, s.comap V.subtype, ψ, RingTerm.regular g.toRingHom b hb,
    ht, hψ, hψ.injective_iff ht, fun _ => RingTerm.countable g.toRingHom b, ?_⟩
  intro d _ h m n M
  exact hd d (fun X => h _ _ X) (M.map V.subtype)

end B0177
