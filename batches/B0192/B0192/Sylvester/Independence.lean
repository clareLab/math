module

public import B0192.Sylvester.LinearRelations

@[expose] public section

namespace B0192

universe u

open Matrix LinearRepresentation

variable {R A : Type u} [Ring R] [Ring A] {B : DivRep A} {U : DivRep R}
  {S : Type*} [Ring S]

abbrev LinearRepresentation.mapMul (ρ : LinearRepresentation A) (ι : A →+* R) (r : R) :
    LinearRepresentation R where
  ι := ρ.ι
  matrix := ρ.matrix.map ι
  left i := ι (ρ.left i)
  right i := ι (ρ.right i) * r

theorem LinearRepresentation.solution_mapMul {ρ : LinearRepresentation A}
    (hρ : ρ.IsAdmissible B.map) (ι : A →+* R) (r : R)
    (g : R →+* S) (e : B.D →+* S) (he : ∀ a, e (B.map a) = g (ι a)) :
    IsUnit ((ρ.mapMul ι r).matrix.map g) ∧
      ∃ v, (ρ.mapMul ι r).matrix.map g *ᵥ v = g ∘ (ρ.mapMul ι r).right ∧
        (g ∘ (ρ.mapMul ι r).left) ⬝ᵥ v = e (ρ.value B.map) * g r := by
  let w := Ring.inverse (ρ.matrix.map B.map) *ᵥ (B.map ∘ ρ.right)
  have hw : ρ.matrix.map B.map *ᵥ w = B.map ∘ ρ.right := mulVec_inverse hρ
  have hm : (ρ.mapMul ι r).matrix.map g = (ρ.matrix.map B.map).map e := by
    ext a b
    exact (he _).symm
  refine ⟨?_, fun a => e (w a) * g r, ?_, ?_⟩
  · rw [hm]
    exact IsUnit.map e.mapMatrix hρ
  · funext a
    have hh := congrArg (fun z => e z * g r) (congrFun hw a)
    simpa only [mapMul, mulVec, dotProduct, Matrix.map_apply, Function.comp_apply,
      map_sum, map_mul, he, Finset.sum_mul, mul_assoc] using hh
  · change _ = e ((B.map ∘ ρ.left) ⬝ᵥ w) * g r
    simp only [mapMul, dotProduct, Function.comp_apply, map_sum, map_mul, he,
      Finset.sum_mul, mul_assoc]

theorem SimultaneousValue.mul_of_isEpic (hB : B.IsEpic)
    (ι : A →+* R) (g : R →+* S) (e : B.D →+* S) (j : B.D →+* U.D)
    (he : ∀ a, e (B.map a) = g (ι a)) (hj : ∀ a, j (B.map a) = U.map (ι a))
    (b : B.D) (r : R) :
    SimultaneousValue U g (j b * U.map r) (e b * g r) := by
  obtain ⟨_, ρ, hρ, rfl, _⟩ := exists_corresponds (f := B.map) (g := B.map)
    (fun _ _ _ _ => Iff.rfl) hB b
  obtain ⟨hu, v, hv, hl⟩ := solution_mapMul hρ ι r U.map j hj
  exact ⟨ρ.mapMul ι r, hu, (value_eq hu hv).trans hl, solution_mapMul hρ ι r g e he⟩

theorem sum_eq_zero_of_universal [IsStablyFiniteRing S] (hu : U.IsUniversal)
    (hR : IsSylvesterDomain R) (hB : B.IsEpic)
    (ι : A →+* R) (g : R →+* S) (e : B.D →+* S) (j : B.D →+* U.D)
    (he : ∀ a, e (B.map a) = g (ι a)) (hj : ∀ a, j (B.map a) = U.map (ι a))
    {I : Type*} [Fintype I] (b : I → B.D) (r : I → R)
    (hz : ∑ i, j (b i) * U.map (r i) = 0) : ∑ i, e (b i) * g (r i) = 0 :=
  (SimultaneousValue.sum Finset.univ fun i =>
    SimultaneousValue.mul_of_isEpic hB ι g e j he hj (b i) (r i)).eq_zero hu hR hz

end B0192
