module

public import B0192.Criteria.ScalarExtension
public import B0192.CrossedProduct.IndependentBoundary

@[expose] public section

namespace B0192

universe u

variable {R D : Type u} [Ring R] [DivisionRing D] (φ : R →+* D)

def HasIndependentResolution (V : Type u) [AddCommGroup V] [Module R V] : Prop :=
  ∃ (E A B U κ : Type u) (_ : AddCommGroup E) (_ : Module R E)
    (_ : AddCommGroup A) (_ : Module R A) (_ : AddCommGroup B) (_ : Module R B)
    (_ : AddCommGroup U) (_ : Module D U) (_ : Module.Projective R E)
    (_ : Module.Projective R A) (v : Module.Basis κ R B)
    (q : E →ₗ[R] V) (g : A →ₗ[R] E) (d : B →ₗ[R] A) (e : A →ₛₗ[φ] U),
      Function.Surjective q ∧ g.range = q.ker ∧ d.range = g.ker ∧
        LinearIndependent D (fun j => e (d (v j)))

section

variable [Module R D] (hs : ∀ (r : R) (x : D), r • x = φ r * x)

include hs

theorem extend_divisionRing_linearMap {B A U κ : Type u}
    [AddCommGroup B] [Module R B] [AddCommGroup A] [Module R A]
    [AddCommGroup U] [Module D U] (v : Module.Basis κ R B)
    (d : B →ₗ[R] A) (e : A →ₛₗ[φ] U) (h : LinearIndependent D (fun j => e (d (v j))))
    (b : B →ₗ[R] D) : ∃ t : A →ₗ[R] D, ∀ x, t (d x) = b x := by
  let c := Finsupp.linearCombination D fun i => e (d (v i))
  obtain ⟨g, hg⟩ := c.exists_leftInverse_of_injective (linearIndependent_iff_ker.mp h)
  let m := Finsupp.linearCombination D fun i => b (v i)
  let t : A →ₗ[R] D :=
    { toFun := fun x => m (g (e x))
      map_add' := fun x y => by rw [map_add, map_add, map_add]
      map_smul' := fun r x => by
        change m (g (e (r • x))) = r • m (g (e x))
        rw [map_smulₛₗ, map_smul, map_smul, hs, smul_eq_mul] }
  have ht : t.comp d = b := by
    apply v.ext
    intro i
    have hc : c (Finsupp.single i 1) = e (d (v i)) := by
      unfold c
      rw [Finsupp.linearCombination_single, one_smul]
    have hgc : g (c (Finsupp.single i 1)) = Finsupp.single i 1 := DFunLike.congr_fun hg _
    change m (g (e (d (v i)))) = b (v i)
    rw [← hc, hgc, Finsupp.linearCombination_single, one_smul]
  exact ⟨t, fun x => DFunLike.congr_fun ht x⟩

theorem second_syzygy_extension (hi : Function.Injective φ)
    {P Q : Type u} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    [Module.Projective R P] [Module.Projective R Q] (f : P →ₗ[R] Q)
    (h : HasIndependentResolution φ (Q ⧸ f.range)) :
    Module.Projective R f.ker ∧
      ∀ b : f.ker →ₗ[R] D, ∃ t : P →ₗ[R] D, ∀ x : f.ker, t x.val = b x := by
  obtain ⟨E, A, B, U, κ, _, _, _, _, _, _, _, _, _, _, v, q, g, d, e, hq, hg, hd, he⟩ := h
  have hin := injective_of_independent_boundary φ hs hi d e v he
  let i := (LinearEquiv.ofInjective d hin).trans (LinearEquiv.ofEq _ _ hd)
  have hB : Module.Projective R B := Module.Projective.of_basis v
  have : Module.Projective R g.ker := Module.Projective.of_equiv i
  obtain ⟨w, t, l, a, ht⟩ := exists_second_syzygy_maps f f.range.mkQ g q
    f.range.mkQ_surjective hq (Submodule.ker_mkQ _).symm hg
  constructor
  · apply Module.Projective.of_split (f.ker.subtype.prod t) (a.coprod l)
    exact LinearMap.ext fun x => (ht x).2
  intro b
  obtain ⟨u, hu⟩ := extend_divisionRing_linearMap φ hs v d e he
    ((b.comp l).comp i.toLinearMap)
  have hl (x : g.ker) : u x.val = b (l x) := by
    obtain ⟨y, rfl⟩ := i.surjective x
    exact hu y
  refine ⟨b.comp a + u.comp w, fun x => ?_⟩
  change b (a x.val) + u (w x.val) = b x
  rw [← (ht x).1, hl, ← map_add, (ht x).2]

theorem extend_free_linearMap {I : Type u} (t : (I →₀ R) →ₗ[R] D) :
    ∃ T : (I →₀ D) →ₗ[D] D, ∀ x, T (freeInclusion φ x) = t x := by
  let T := Finsupp.linearCombination D fun i => t (Finsupp.single i 1)
  refine ⟨T, fun x => ?_⟩
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | single i r =>
    have he : t (Finsupp.single i r) = r • t (Finsupp.single i 1) := by
      rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [freeInclusion_single, Finsupp.linearCombination_single, he, hs, smul_eq_mul]

end

theorem flatDimension_of_independent_resolution (hi : Function.Injective φ)
    (h : ∀ (V : Type u) [AddCommGroup V] [Module R V], HasIndependentResolution φ V) :
    HasRightFlatDimensionLEOne φ := by
  let _ : Module R D := Module.compHom D φ
  have hs : ∀ (r : R) (x : D), r • x = φ r * x := fun _ _ => rfl
  intro I J L g f hg
  obtain ⟨hp, ht⟩ := second_syzygy_extension φ hs hi f (h _)
  obtain ⟨s, hs'⟩ :=
    exists_lift_of_range_le (A := ↥f.ker) f.ker.subtype g (by
    rw [hg]
    rintro _ ⟨x, rfl⟩
    exact x.2)
  refine le_antisymm ?_ (span_ker_le_freeScalarExtension φ g)
  intro x hx
  let W := Submodule.span D (freeInclusion φ '' (g.ker : Set (I →₀ R)))
  change x ∈ W
  by_contra hn
  obtain ⟨l, hl, he⟩ := LinearMap.exists_extend_of_notMem (0 : W →ₗ[D] D) hn 1
  let b : (I →₀ R) →ₗ[R] D :=
    { toFun := fun y => l (freeInclusion φ y)
      map_add' := fun y z => by rw [map_add, map_add]
      map_smul' := fun r y => by
        change l (freeInclusion φ (r • y)) = r • l (freeInclusion φ y)
        rw [map_smulₛₗ, map_smul, hs, smul_eq_mul] }
  obtain ⟨t, htb⟩ := ht (b.comp s)
  have htg (y) : t (g y) = b y := by
    let z : f.ker := ⟨g y, by rw [← hg]; exact LinearMap.mem_range_self g y⟩
    have hy : s z - y ∈ g.ker := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact hs' z
    have hb : b (s z - y) = 0 := LinearMap.congr_fun hl
      ⟨_, Submodule.subset_span ⟨_, hy, rfl⟩⟩
    rw [map_sub, sub_eq_zero] at hb
    exact (htb z).trans hb
  obtain ⟨T, hT⟩ := extend_free_linearMap φ hs t
  have eq : T.comp (freeScalarExtension φ g) = l := by
    apply (Finsupp.basisSingleOne (ι := I) (R := D)).ext
    intro i
    rw [Finsupp.coe_basisSingleOne, LinearMap.comp_apply, freeScalarExtension_single,
      one_smul, hT, htg]
    change l (freeInclusion φ (Finsupp.single i 1)) = _
    rw [freeInclusion_single, map_one]
  have hz : T (freeScalarExtension φ g x) = 1 := (DFunLike.congr_fun eq x).trans he
  rw [LinearMap.mem_ker.mp hx, map_zero] at hz
  exact zero_ne_one hz

end B0192
