module

public import B0192.CrossedProduct.DiagonalCoordinates
public import B0192.CrossedProduct.DiagonalOrbit

@[expose] public section

namespace B0192

open MonoidAlgebra TensorProduct

universe u

variable {G k : Type u} [Group G] [Field k] (H : Subgroup G)
  {V ι I : Type*} [AddCommGroup V] [Module k V] [Module (MonoidAlgebra k H) V]
  [IsScalarTower k (MonoidAlgebra k H) V]
  (v : Module.Basis ι k V)
  (B : Module.Basis ((G ⧸ H) × ι) (MonoidAlgebra k H)
    (diagonalRepresentation H k (MonoidAlgebra k G) V).asModule)
  (hB : ∀ a i, B (a, i) = diagonalTensor H k (of k G (rightRepresentative H a)) (v i))
  (E : DivRep ((groupAlgebra k H).sub ⊤))

include hB in
theorem diagonalMap_sum_translate (S : Finset I) (g : I → G) (a : I → k) :
    let T := Finsupp.linearCombination E.D fun j =>
      ∑ i ∈ S, inducedTranslation H E (Representation.ofModule' V) v (g i) (a i) j
    let l := scalarCoordinates B (groupAlgebraMap H E)
    let β := ∑ i ∈ S, a i • of k G (g i)
    ∀ z, l (diagonalMap H V (cyclicMap (R := MonoidAlgebra k G) β) z) = T (l z) := by
  intro T l β
  let f := diagonalMap H V (cyclicMap (R := MonoidAlgebra k G) β)
  suffices l.comp f = T.comp l from fun z => DFunLike.congr_fun this z
  apply B.ext
  rintro ⟨x, i⟩
  have he : l (B (x, i)) = Finsupp.single (x, i) 1 := by
    change (B.repr (B (x, i))).mapRange (groupAlgebraMap H E) (map_zero _) = _
    rw [Module.Basis.repr_self, Finsupp.mapRange_single, map_one]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, he, Finsupp.linearCombination_single,
    one_smul, hB]
  unfold f
  rw [diagonalMap_cyclicMap_apply, smul_eq_mul]
  unfold β
  rw [Finset.mul_sum, map_sum, LinearMap.sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_smul_comm, ← map_mul, map_smul, LinearMap.smul_apply, ← map_smul]
  exact scalarCoordinates_translate H v B hB E (g j) (a j) (x, i)

variable {M Q : Type*} [Group Q] [AddCommGroup M] [Module k M]
  [Module (MonoidAlgebra k G) M] [IsScalarTower k (MonoidAlgebra k G) M]

include hB in
theorem linearIndependent_diagonal_boundary [H.Normal] (C : Subgroup G) [Fintype C]
    (hc : ∀ c ∈ C, c ∈ H → c = 1) (he : (groupAlgebra k H).IsHughesFree ⊤ E)
    (π : G →* Q) (hq : IsLocallyIndicable Q) (S : Finset I) (hs : S.Nonempty)
    (g : I → G) (hg : Set.InjOn (π ∘ g) S) (a : I → k) (ha : ∀ i ∈ S, a i ≠ 0)
    (P : M →ₗ[MonoidAlgebra k G] MonoidAlgebra k G)
    (m : M) (hm : P m = ∑ i ∈ S, a i • of k G (g i)) :
    let L := C.map (QuotientGroup.mk' H)
    let x := fun y : (G ⧸ H) ⧸ L => y.out⁻¹
    let l := scalarCoordinates B (groupAlgebraMap H E)
    LinearIndependent E.D (fun j : ((G ⧸ H) ⧸ L) × ι =>
      l (diagonalMap H V P (diagonalTensor H k
        (of k G (rightRepresentative H (x j.1)) • ∑ c : C, of k G c.val • m) (v j.2)))) := by
  intro L x l
  let ρ := Representation.ofModule' (k := k) (G := H) V
  let T := Finsupp.linearCombination E.D fun j =>
    ∑ i ∈ S, inducedTranslation H E ρ v (g i) (a i) j
  have h := linearIndependent_norm_boundary H C hc he ρ v π hq S hs g hg a ha
  convert h using 1
  funext j
  symm
  change T (∑ c : C, inducedTranslation H E ρ v c 1 (x j.1, j.2)) = _
  rw [diagonalMap_apply, map_smul P, map_sum P, Finset.smul_sum, map_sum (diagonalTensor H k),
    LinearMap.sum_apply, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [map_smul P, hm, ← mul_smul, ← map_mul,
    ← scalarCoordinates_translate H v B hB E, one_smul]
  exact (diagonalMap_sum_translate H v B hB E S g a
    (diagonalTensor H k (of k G (rightRepresentative H (x j.1) * c.val)) (v j.2))).symm

end B0192
