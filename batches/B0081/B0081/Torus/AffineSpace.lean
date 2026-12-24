module

public import B0081.Galois.Descent
public import B0081.Variety.Affine
public import Mathlib.Algebra.MvPolynomial.Supported
public import Mathlib.RingTheory.MvPolynomial.Basic
public import B0081.Burnside.OrbitPolynomial
public import B0081.Burnside.Realization
public import B0081.Galois.Transitive
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public noncomputable section

namespace B0081

universe u

open Module IntermediateField MvPolynomial

open scoped Classical

variable (k D : Type u) [Field k] [Field D] [Algebra k D] (S : Type u)
  [MulAction (D ≃ₐ[k] D) S]

def polynomialRingHom (g : D ≃ₐ[k] D) : MvPolynomial S D →+* MvPolynomial S D :=
  (MvPolynomial.map (g : D →+* D)).comp (rename (g • · : S → S)).toRingHom

theorem polynomialRingHom_apply (g : D ≃ₐ[k] D) (p : MvPolynomial S D) :
    polynomialRingHom k D S g p = MvPolynomial.map (g : D →+* D) (rename (g • · : S → S) p) :=
  rfl

theorem polynomialRingHom_X (g : D ≃ₐ[k] D) (s : S) :
    polynomialRingHom k D S g (X s) = X (g • s) := by
  simp [polynomialRingHom_apply]

theorem polynomialRingHom_C (g : D ≃ₐ[k] D) (c : D) :
    polynomialRingHom k D S g (C c) = C (g c) := by
  simp [polynomialRingHom_apply]

theorem polynomialRingHom_mul (g h : D ≃ₐ[k] D) (p : MvPolynomial S D) :
    polynomialRingHom k D S (g * h) p =
      polynomialRingHom k D S g (polynomialRingHom k D S h p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [polynomialRingHom_C]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p s hp => rw [map_mul, map_mul, map_mul, hp, polynomialRingHom_X, polynomialRingHom_X,
      polynomialRingHom_X, mul_smul]

theorem polynomialRingHom_one (p : MvPolynomial S D) : polynomialRingHom k D S 1 p = p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [polynomialRingHom_C]
  | add p q hp hq => rw [map_add, hp, hq]
  | mul_X p s hp => rw [map_mul, hp, polynomialRingHom_X, one_smul]

def polynomialAction : (D ≃ₐ[k] D) →* AddMonoid.End (MvPolynomial S D) where
  toFun g := (polynomialRingHom k D S g).toAddMonoidHom
  map_one' := AddMonoidHom.ext fun p ↦ polynomialRingHom_one k D S p
  map_mul' g h := AddMonoidHom.ext fun p ↦ polynomialRingHom_mul k D S g h p

theorem polynomialAction_apply (g : D ≃ₐ[k] D) (p : MvPolynomial S D) :
    polynomialAction k D S g p = polynomialRingHom k D S g p := rfl

theorem isSemilinear_polynomialAction : IsSemilinear (polynomialAction k D S) := by
  intro g c p
  rw [polynomialAction_apply, polynomialAction_apply, smul_eq_C_mul, smul_eq_C_mul, map_mul,
    polynomialRingHom_C]

variable {k D S} [Fintype S]

def polynomialInvariants (L : Subgroup (D ≃ₐ[k] D)) (W : Finset S) :
    Subalgebra k (MvPolynomial S D) where
  carrier := {p | p ∈ supported D (↑Wᶜ : Set S) ∧ ∀ g ∈ L, polynomialRingHom k D S g p = p}
  mul_mem' {p q} hp hq := ⟨Subalgebra.mul_mem _ hp.1 hq.1, fun g hg ↦ by
    rw [map_mul, hp.2 g hg, hq.2 g hg]⟩
  add_mem' {p q} hp hq := ⟨Subalgebra.add_mem _ hp.1 hq.1, fun g hg ↦ by
    rw [map_add, hp.2 g hg, hq.2 g hg]⟩
  algebraMap_mem' c := ⟨Subalgebra.algebraMap_mem _ (algebraMap k D c), fun g _ ↦ by
    rw [MvPolynomial.algebraMap_apply, polynomialRingHom_C, AlgEquiv.commutes]⟩

section AffineSpace

variable {L : Subgroup (D ≃ₐ[k] D)} {W : Finset S}

variable (D) in
abbrev linearPart (W : Finset S) : Submodule D (MvPolynomial S D) :=
  Submodule.span D (X '' (↑Wᶜ : Set S))

theorem polynomialRingHom_mem_linearPart (hW : IsStable L W) {g : D ≃ₐ[k] D} (hg : g ∈ L)
    {v : MvPolynomial S D} (hv : v ∈ linearPart D W) :
    polynomialRingHom k D S g v ∈ linearPart D W := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, hs, rfl⟩ := hx
    rw [polynomialRingHom_X]
    exact Submodule.subset_span ⟨g • s, Finset.mem_coe.mpr
      (isStable_compl hW g hg s (Finset.mem_coe.mp hs)), rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx =>
    rw [← polynomialAction_apply, isSemilinear_polynomialAction, polynomialAction_apply]
    exact Submodule.smul_mem _ _ hx

theorem linearPart_le_supported : linearPart D W ≤
    Subalgebra.toSubmodule (supported D (↑Wᶜ : Set S)) := by
  rw [linearPart, Submodule.span_le]
  rintro _ ⟨s, hs, rfl⟩
  exact Algebra.subset_adjoin ⟨s, hs, rfl⟩

theorem finrank_linearPart : finrank D (linearPart D W) = Wᶜ.card := by
  have hli : LinearIndependent D (fun s : (↑Wᶜ : Set S) ↦ (X s.1 : MvPolynomial S D)) :=
    (MvPolynomial.linearIndependent_X (R := D) (σ := S)).comp _ Subtype.val_injective
  rw [linearPart, Set.image_eq_range, finrank_span_eq_card hli]
  simp only [Finset.coe_sort_coe, Fintype.card_coe]

variable [FiniteDimensional k D]

theorem exists_basis_linearPart (hW : IsStable L W) :
    ∃ b : Fin Wᶜ.card → MvPolynomial S D, (∀ i, b i ∈ linearPart D W) ∧
      (∀ i, ∀ g ∈ L, polynomialRingHom k D S g (b i) = b i) ∧
      LinearIndependent D b ∧ Submodule.span D (Set.range b) = linearPart D W := by
  have hF := isFixedField_fixedField (k := k) L
  have hρ := isSemilinear_polynomialAction k D S
  let Y : Submodule (fixedField L) (MvPolynomial S D) :=
    invariantSubmodule (polynomialAction k D S) L (fixedField L) hρ hF ⊓
      (linearPart D W).restrictScalars (fixedField L)
  let b := Basis.ofVectorSpace (fixedField L) Y
  let v : _ → MvPolynomial S D := fun i ↦ (b i : MvPolynomial S D)
  have hinv : ∀ i, v i ∈ invariants (polynomialAction k D S) L := fun i ↦ (b i).2.1
  have hV : ∀ i, v i ∈ linearPart D W := fun i ↦ (b i).2.2
  have hli : LinearIndependent D v := linearIndependent_of_mem_invariants hρ hF v hinv
    (b.linearIndependent.map' Y.subtype (by simp))
  have hspan : Submodule.span D (Set.range v) = linearPart D W := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hV i
    · intro x hx
      have h := mem_span_invariants hρ hF (linearPart D W)
        (fun g hg v hv ↦ polynomialRingHom_mem_linearPart hW hg hv) hx
      refine Submodule.span_le.mpr ?_ h
      rintro y ⟨hyV, hyI⟩
      have hyY : (⟨y, hyI, hyV⟩ : Y) ∈ Submodule.span (fixedField L) (Set.range b) := by
        rw [b.span_eq]
        exact Submodule.mem_top
      have h2 := Submodule.span_le_restrictScalars (fixedField L) D _
        ((Submodule.apply_mem_span_image_iff_mem_span (f := Y.subtype)
          Subtype.val_injective).mpr hyY)
      rwa [← Set.range_comp] at h2
  let v' : _ → linearPart D W := fun i ↦ ⟨v i, hV i⟩
  have hli' : LinearIndependent D v' :=
    LinearIndependent.of_comp (linearPart D W).subtype hli
  have : FiniteDimensional D (linearPart D W) := FiniteDimensional.span_of_finite D
    ((Set.toFinite _).image _)
  have hfin : Finite _ := hli'.finite
  have := Fintype.ofFinite (Basis.ofVectorSpaceIndex (fixedField L) Y)
  have hcard : Fintype.card (Basis.ofVectorSpaceIndex (fixedField L) Y) = Wᶜ.card := by
    rw [← finrank_linearPart (D := D) (W := W), ← hspan, finrank_span_eq_card hli]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨v ∘ e.symm, fun i ↦ hV _, fun i g hg ↦ hinv _ g hg, hli.comp _ e.symm.injective, ?_⟩
  rw [Set.range_comp, e.symm.range_eq_univ, Set.image_univ, hspan]

theorem nonempty_polynomialInvariants_equiv (hW : IsStable L W) :
    Nonempty (MvPolynomial (Fin Wᶜ.card) (fixedField L) ≃ₐ[k] polynomialInvariants L W) := by
  obtain ⟨b, hbV, hbI, hli, hspan⟩ := exists_basis_linearPart (k := k) hW
  have hF := isFixedField_fixedField (k := k) L
  have hρ := isSemilinear_polynomialAction k D S
  let v' : Fin Wᶜ.card → linearPart D W := fun i ↦ ⟨b i, hbV i⟩
  have hli' : LinearIndependent D v' := LinearIndependent.of_comp (linearPart D W).subtype hli
  have htop : ⊤ ≤ Submodule.span D (Set.range v') := by
    intro x _
    have hx : (x : MvPolynomial S D) ∈ Submodule.span D (Set.range b) := by
      rw [hspan]
      exact x.2
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun D).mp hx
    rw [(Submodule.mem_span_range_iff_exists_fun D)]
    exact ⟨c, Subtype.ext (by simpa [v'] using hc)⟩
  let bD : Basis (Fin Wᶜ.card) D (linearPart D W) := Basis.mk hli' htop
  let ψ : MvPolynomial S D →ₐ[D] MvPolynomial (Fin Wᶜ.card) D := aeval fun s ↦
    if hs : (X s : MvPolynomial S D) ∈ linearPart D W then
      ∑ i, bD.repr ⟨X s, hs⟩ i • (X i : MvPolynomial (Fin Wᶜ.card) D) else 0
  have hψ : ∀ x (hx : x ∈ linearPart D W), ψ x = ∑ i, bD.repr ⟨x, hx⟩ i • X i := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨s, hs, rfl⟩ := hx
      have hsl : (X s : MvPolynomial S D) ∈ linearPart D W := Submodule.subset_span ⟨s, hs, rfl⟩
      rw [aeval_X]
      simp only [hsl, ↓reduceDIte]
    | zero =>
      rw [map_zero]
      symm
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [show (⟨0, zero_mem _⟩ : linearPart D W) = 0 from rfl, map_zero, Finsupp.zero_apply,
        zero_smul]
    | add x y hx hy ihx ihy =>
      rw [map_add, ihx, ihy, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← add_smul, ← Finsupp.add_apply, ← map_add]
      rfl
    | smul c x hx ih =>
      rw [map_smul, ih, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, ← smul_eq_mul, ← Finsupp.smul_apply, ← map_smul]
      rfl
  let φD : MvPolynomial (Fin Wᶜ.card) D →ₐ[D] MvPolynomial S D := aeval b
  have hψφ : ψ.comp φD = AlgHom.id D _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, AlgHom.id_apply, φD, aeval_X]
    rw [hψ (b i) (hbV i)]
    have : (⟨b i, hbV i⟩ : linearPart D W) = bD i := by rw [Basis.mk_apply]
    rw [this, bD.repr_self]
    simp [Finsupp.single_apply]
  have hφψ : ∀ p ∈ supported D (↑Wᶜ : Set S), φD (ψ p) = p := by
    intro p hp
    induction hp using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨s, hs, rfl⟩ := hx
      have hsl : (X s : MvPolynomial S D) ∈ linearPart D W := Submodule.subset_span ⟨s, hs, rfl⟩
      rw [hψ _ hsl, map_sum]
      simp only [map_smul, φD, aeval_X]
      have := congrArg Subtype.val (bD.sum_repr ⟨X s, hsl⟩)
      simpa [bD, Basis.mk_apply] using this
    | algebraMap c => simp
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]
  let φ : MvPolynomial (Fin Wᶜ.card) (fixedField L) →ₐ[fixedField L] MvPolynomial S D := aeval b
  have hφ : ∀ p, φ p = φD (MvPolynomial.map (algebraMap (fixedField L) D) p) := fun p ↦
    (MvPolynomial.aeval_map_algebraMap D b p).symm
  have hφDsupp : ∀ q, φD q ∈ supported D (↑Wᶜ : Set S) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c =>
      rw [aeval_C]
      exact Subalgebra.algebraMap_mem _ c
    | add p q hp hq => rw [map_add]; exact Subalgebra.add_mem _ hp hq
    | mul_X p i hp =>
      rw [map_mul]
      refine Subalgebra.mul_mem _ hp ?_
      simp only [φD, aeval_X]
      exact linearPart_le_supported (hbV i)
  have hφinv : ∀ p, ∀ g ∈ L, polynomialRingHom k D S g (φ p) = φ p := by
    intro p g hg
    have : (polynomialRingHom k D S g).comp φ.toRingHom = φ.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, φ, aeval_C,
          MvPolynomial.algebraMap_apply, polynomialRingHom_C]
        congr 1
        exact (mem_fixedField_iff L _).mp a.2 g hg
      · intro i
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, φ, aeval_X]
        exact hbI i g hg
    exact DFunLike.congr_fun this p
  have hmem : ∀ p, φ p ∈ polynomialInvariants L W := fun p ↦
    ⟨by rw [hφ]; exact hφDsupp _, hφinv p⟩
  let φ' : MvPolynomial (Fin Wᶜ.card) (fixedField L) →ₐ[k] polynomialInvariants L W :=
    (φ.restrictScalars k).codRestrict _ hmem
  have hinj : Function.Injective φ' := by
    intro p q h
    have h1 : φ p = φ q := congrArg Subtype.val h
    rw [hφ, hφ] at h1
    have h2 := congrArg ψ h1
    rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, hψφ] at h2
    exact MvPolynomial.map_injective _ (algebraMap (fixedField L) D).injective h2
  have hsurj : Function.Surjective φ' := by
    rintro ⟨x, hxs, hxi⟩
    let R : Submodule (fixedField L) (MvPolynomial S D) := LinearMap.range φ.toLinearMap
    have hR : (R : Set (MvPolynomial S D)) ⊆ invariants (polynomialAction k D S) L := by
      rintro _ ⟨p, rfl⟩ g hg
      exact hφinv p g hg
    have hspanR : ∀ q, φD q ∈ Submodule.span D (R : Set (MvPolynomial S D)) := by
      intro q
      rw [q.as_sum, map_sum]
      refine Submodule.sum_mem _ fun α _ ↦ ?_
      rw [show monomial α (q.coeff α) = q.coeff α • monomial α (1 : D) by
        rw [smul_monomial, smul_eq_mul, mul_one], map_smul]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨monomial α 1, ?_⟩)
      change φ (monomial α 1) = φD (monomial α 1)
      rw [hφ, MvPolynomial.map_monomial, map_one]
    have hx : x ∈ R := mem_of_mem_span hρ hF R hR hxi
      (by rw [← hφψ x hxs]; exact hspanR _)
    obtain ⟨p, hp⟩ := hx
    exact ⟨p, Subtype.ext hp⟩
  exact ⟨AlgEquiv.ofBijective φ' ⟨hinj, hsurj⟩⟩

theorem finiteType_polynomialInvariants (hW : IsStable L W) :
    Algebra.FiniteType k (polynomialInvariants L W) :=
  Algebra.FiniteType.equiv inferInstance (nonempty_polynomialInvariants_equiv hW).some

theorem specClass_polynomialInvariants (hW : IsStable L W) :
    letI := finiteType_polynomialInvariants hW
    specClass k (polynomialInvariants L W) =
      lefschetzClass k ^ Wᶜ.card * specClass k (fixedField L) := by
  let := finiteType_polynomialInvariants hW
  rw [← specClass_congr (nonempty_polynomialInvariants_equiv hW).some, specClass_mvPolynomial]

theorem specClass_equivariantMaps_quotient (H : Subgroup (D ≃ₐ[k] D)) :
    specClass k (equivariantMaps k D ((D ≃ₐ[k] D) ⧸ H)) = specClass k (fixedField H) :=
  specClass_congr (equivariantMapsQuotientEquiv k D H)

theorem specClass_polynomialInvariants_eq_realizationEval [IsGalois k D] (hW : IsStable L W) :
    letI := finiteType_polynomialInvariants hW
    specClass k (polynomialInvariants L W) = realizationEval k D
      (Polynomial.X ^ Wᶜ.card * Polynomial.C (burnsideClass _ ((D ≃ₐ[k] D) ⧸ L))) := by
  rw [specClass_polynomialInvariants hW, map_mul, map_pow, realizationEval,
    Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, Polynomial.eval₂_C, realization_burnsideClass,
    specClass_equivariantMaps_quotient]

end AffineSpace

end B0081
