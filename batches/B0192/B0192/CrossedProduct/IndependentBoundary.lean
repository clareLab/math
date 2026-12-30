module

public import B0192.CrossedProduct.Resolution
public import Mathlib.LinearAlgebra.Basis.VectorSpace

public section

namespace B0192

variable {R D L F U ι : Type*} [Ring R] [DivisionRing D] [Module R D]
  [AddCommGroup L] [Module R L] [AddCommGroup F] [Module R F] [AddCommGroup U] [Module D U]
  (φ : R →+* D) (hs : ∀ (r : R) (x : D), r • x = φ r * x)

include hs

theorem extend_of_independent_boundary (d : L →ₗ[R] F) (e : F →ₛₗ[φ] U) (v : Module.Basis ι R L)
    (h : LinearIndependent D (fun i => e (d (v i)))) (b : L →ₗ[R] R) :
    ∃ t : F →ₗ[R] D, ∀ x, t (d x) = φ (b x) := by
  let c := Finsupp.linearCombination D fun i => e (d (v i))
  have hc : c.ker = ⊥ := linearIndependent_iff_ker.mp h
  obtain ⟨g, hg⟩ := c.exists_leftInverse_of_injective hc
  let m := Finsupp.linearCombination D fun i => φ (b (v i))
  let t : F →ₗ[R] D :=
    { toFun := fun x => m (g (e x))
      map_add' := fun x y => by rw [map_add, map_add, map_add]
      map_smul' := fun r x => by
        change m (g (e (r • x))) = r • m (g (e x))
        rw [map_smulₛₗ, map_smul, map_smul, hs, smul_eq_mul] }
  let a : R →ₗ[R] D :=
    { toFun := φ
      map_add' := map_add φ
      map_smul' := fun r x => by
        change φ (r * x) = r • φ x
        rw [hs, map_mul] }
  have he : t.comp d = a.comp b := by
    apply v.ext
    intro i
    have hh : c (Finsupp.single i 1) = e (d (v i)) := by
      rw [show c = Finsupp.linearCombination D (fun i => e (d (v i))) from rfl,
        Finsupp.linearCombination_single, one_smul]
    change m (g (e (d (v i)))) = φ (b (v i))
    have hgc : g (c (Finsupp.single i 1)) = Finsupp.single i 1 := DFunLike.congr_fun hg _
    rw [← hh, hgc]
    simp [m]
  exact ⟨t, fun x => DFunLike.congr_fun he x⟩

theorem injective_of_independent_boundary (hi : Function.Injective φ)
    (d : L →ₗ[R] F) (e : F →ₛₗ[φ] U) (v : Module.Basis ι R L)
    (h : LinearIndependent D (fun i => e (d (v i)))) : Function.Injective d := by
  intro x y he
  apply v.ext_elem_iff.mpr
  intro i
  obtain ⟨t, ht⟩ := extend_of_independent_boundary φ hs d e v h (v.coord i)
  exact hi ((ht x).symm.trans ((congrArg t he).trans (ht y)))

omit hs

universe u

theorem isLeftCoherent_of_independent_boundary
    {S : Type u} [Ring S] {K : Type*} [DivisionRing K] [Module S K]
    (i : S →+* K) (hi : Function.Injective i) (ha : ∀ (r : S) (x : K), r • x = i r * x)
    (h : ∀ I : Ideal S, I.FG →
      ∃ (E A B V κ : Type u) (_ : AddCommGroup E) (_ : Module S E)
        (_ : AddCommGroup A) (_ : Module S A) (_ : AddCommGroup B) (_ : Module S B)
        (_ : AddCommGroup V) (_ : Module K V) (_ : Module.Projective S E)
        (_ : Module.Projective S A) (v : Module.Basis κ S B)
        (q : E →ₗ[S] S ⧸ I) (g : A →ₗ[S] E) (d : B →ₗ[S] A) (e : A →ₛₗ[i] V),
        Function.Surjective q ∧ g.range = q.ker ∧ d.range = g.ker ∧
        LinearIndependent K (fun j => e (d (v j)))) : IsLeftCoherent S := by
  apply isLeftCoherent_of_resolution i ha hi
  intro I hI
  obtain ⟨E, A, B, V, κ, hE, mE, hA, mA, hB, mB, hV, mV, pE, pA,
    v, q, g, d, e, hq, hg, hd, he⟩ := h I hI
  exact ⟨E, A, B, hE, mE, hA, mA, hB, mB, pE, pA, Module.Projective.of_basis v,
    q, g, d, hq, hg, hd, injective_of_independent_boundary i ha hi d e v he,
    extend_of_independent_boundary i ha d e v he⟩

end B0192
