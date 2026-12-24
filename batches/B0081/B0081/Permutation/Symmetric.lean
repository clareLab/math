module

public import B0081.Permutation.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Basic

@[expose] public noncomputable section

namespace B0081

open MvPolynomial Module

variable {R : Type*} [CommRing R] {G : Type*} [Group G]

section DegreeSet

def monomialsOfDegree (S : Type*) (m : ℕ) : Type _ := {d : S →₀ ℕ // d.degree = m}

variable {S T : Type*} [MulAction G S] [MulAction G T] {m : ℕ}

instance : MulAction G (monomialsOfDegree S m) where
  smul g d := ⟨Finsupp.equivMapDomain (MulAction.toPerm g) d.1, by
    rw [Finsupp.equivMapDomain_eq_mapDomain, Finsupp.degree_mapDomain]
    exact d.2⟩
  one_smul d := Subtype.ext (by
    ext s
    change Finsupp.equivMapDomain (MulAction.toPerm 1) d.1 s = d.1 s
    simp [Finsupp.equivMapDomain_apply])
  mul_smul g h d := Subtype.ext (by
    ext s
    change Finsupp.equivMapDomain (MulAction.toPerm (g * h)) d.1 s =
      Finsupp.equivMapDomain (MulAction.toPerm g)
        (Finsupp.equivMapDomain (MulAction.toPerm h) d.1) s
    simp [Finsupp.equivMapDomain_apply, mul_smul])

theorem coe_smul_monomialsOfDegree (g : G) (d : monomialsOfDegree S m) :
    (g • d).1 = Finsupp.mapDomain (g • · : S → S) d.1 :=
  Finsupp.equivMapDomain_eq_mapDomain _ _

theorem smul_monomialsOfDegree_apply (g : G) (d : monomialsOfDegree S m) (s : S) :
    (g • d).1 s = d.1 (g⁻¹ • s) := by
  change Finsupp.equivMapDomain (MulAction.toPerm g) d.1 s = _
  simp [Finsupp.equivMapDomain_apply]

instance [Finite S] : Finite (monomialsOfDegree S m) :=
  (Finsupp.finite_of_degree_eq m).to_subtype

instance : Unique (monomialsOfDegree S 0) where
  default := ⟨0, map_zero _⟩
  uniq d := Subtype.ext ((Finsupp.degree_eq_zero_iff d.1).mp d.2)

theorem exists_eq_single_of_degree_eq_one {d : S →₀ ℕ} (hd : d.degree = 1) :
    ∃ s, d = Finsupp.single s 1 := by
  classical
  have hne : d ≠ 0 := fun h ↦ by rw [h, map_zero] at hd; exact zero_ne_one hd
  obtain ⟨s, hs⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hle : ∀ t, d t ≤ 1 := fun t ↦ hd ▸ Finsupp.le_degree t d
  have hs1 : d s = 1 := by
    have := hle s
    have := Finsupp.mem_support_iff.mp hs
    omega
  refine ⟨s, Finsupp.ext fun t ↦ ?_⟩
  by_cases hts : t = s
  · rw [hts, hs1, Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne hts]
    by_contra ht
    have hsub : ({s, t} : Finset S) ⊆ d.support := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hs
      · rw [Finset.mem_singleton.mp hx]
        exact Finsupp.mem_support_iff.mpr ht
    have h2 := Finset.sum_le_sum_of_subset (f := fun i ↦ d i) hsub
    rw [← Finsupp.degree_apply, hd, Finset.sum_pair (Ne.symm hts), hs1] at h2
    omega

def monomialsOfDegreeOneEquiv : S ≃ monomialsOfDegree S 1 :=
  Equiv.ofBijective (fun s ↦ ⟨Finsupp.single s 1, Finsupp.degree_single s 1⟩)
    ⟨fun s t h ↦ (Finsupp.single_left_inj one_ne_zero).mp (congrArg Subtype.val h),
      fun d ↦ by
        obtain ⟨s, hs⟩ := exists_eq_single_of_degree_eq_one d.2
        exact ⟨s, Subtype.ext hs.symm⟩⟩

theorem monomialsOfDegreeOneEquiv_smul (g : G) (s : S) :
    monomialsOfDegreeOneEquiv (g • s) = g • monomialsOfDegreeOneEquiv s := by
  refine Subtype.ext ?_
  change Finsupp.single (g • s) 1 = Finsupp.equivMapDomain (MulAction.toPerm g) (Finsupp.single s 1)
  rw [Finsupp.equivMapDomain_single]
  rfl

end DegreeSet

section Substitution

variable {S T U : Type*}

variable (R S) in
def linearForm : (S →₀ R) →ₗ[R] MvPolynomial S R := Finsupp.linearCombination R X

theorem linearForm_single (s : S) (r : R) : linearForm R S (Finsupp.single s r) = r • X s :=
  Finsupp.linearCombination_single _ _ _

theorem isHomogeneous_linearForm (v : S →₀ R) : (linearForm R S v).IsHomogeneous 1 := by
  rw [linearForm, Finsupp.linearCombination_apply]
  refine IsHomogeneous.sum _ _ _ fun s _ ↦ ?_
  show (v s • (X s : MvPolynomial S R)).IsHomogeneous 1
  rw [smul_eq_C_mul]
  exact isHomogeneous_C_mul_X _ s

def substitution (E : (S →₀ R) →ₗ[R] (T →₀ R)) : MvPolynomial S R →ₐ[R] MvPolynomial T R :=
  aeval fun s ↦ linearForm R T (E (Finsupp.single s 1))

theorem substitution_X (E : (S →₀ R) →ₗ[R] (T →₀ R)) (s : S) :
    substitution E (X s) = linearForm R T (E (Finsupp.single s 1)) :=
  aeval_X _ _

theorem substitution_linearForm (E : (S →₀ R) →ₗ[R] (T →₀ R)) (v : S →₀ R) :
    substitution E (linearForm R S v) = linearForm R T (E v) := by
  have h : (substitution E).toLinearMap ∘ₗ linearForm R S = linearForm R T ∘ₗ E := by
    refine Finsupp.lhom_ext fun s r ↦ ?_
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, linearForm_single, map_smul,
      substitution_X]
    rw [← map_smul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  exact LinearMap.congr_fun h v

theorem substitution_comp (E : (S →₀ R) →ₗ[R] (T →₀ R)) (F : (T →₀ R) →ₗ[R] (U →₀ R)) :
    (substitution F).comp (substitution E) = substitution (F ∘ₗ E) := by
  refine MvPolynomial.algHom_ext fun s ↦ ?_
  rw [AlgHom.comp_apply, substitution_X, substitution_linearForm, substitution_X]
  rfl

theorem substitution_id : substitution (LinearMap.id : (S →₀ R) →ₗ[R] _) = AlgHom.id R _ := by
  refine MvPolynomial.algHom_ext fun s ↦ ?_
  rw [substitution_X, LinearMap.id_apply, linearForm_single, one_smul, AlgHom.id_apply]

theorem isHomogeneous_substitution (E : (S →₀ R) →ₗ[R] (T →₀ R)) {p : MvPolynomial S R}
    {m : ℕ} (hp : p.IsHomogeneous m) : (substitution E p).IsHomogeneous m := by
  have := hp.aeval (fun s ↦ linearForm R T (E (Finsupp.single s 1)))
    (fun s ↦ isHomogeneous_linearForm _)
  rwa [one_mul] at this

theorem rename_linearForm (f : T → U) (v : T →₀ R) :
    rename f (linearForm R T v) = linearForm R U (Finsupp.lmapDomain R R f v) := by
  have h : (rename f).toLinearMap ∘ₗ linearForm R T =
      linearForm R U ∘ₗ Finsupp.lmapDomain R R f := by
    refine Finsupp.lhom_ext fun t r ↦ ?_
    simp [linearForm_single, Finsupp.mapDomain_single]
  exact LinearMap.congr_fun h v

theorem substitution_rename [MulAction G S] [MulAction G T] {E : (S →₀ R) →ₗ[R] (T →₀ R)}
    (hE : IsEquivariantFinsupp R G S T E) (g : G) (p : MvPolynomial S R) :
    substitution E (rename (g • · : S → S) p) = rename (g • · : T → T) (substitution E p) := by
  have h : (substitution E).comp (rename (g • · : S → S)) =
      (rename (g • · : T → T)).comp (substitution E) := by
    refine MvPolynomial.algHom_ext fun s ↦ ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, substitution_X, substitution_X,
      rename_linearForm]
    have := LinearMap.congr_fun (hE g) (Finsupp.single s 1)
    simp only [LinearMap.comp_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single] at this
    rw [this]
    rfl
  exact DFunLike.congr_fun h p

end Substitution

section Monomials

variable {S T : Type*} [MulAction G S] [MulAction G T]

variable (R S) in
def monomialMap (m : ℕ) : (monomialsOfDegree S m →₀ R) →ₗ[R] MvPolynomial S R :=
  Finsupp.linearCombination R fun d ↦ monomial d.1 1

theorem monomialMap_single (m : ℕ) (d : monomialsOfDegree S m) (r : R) :
    monomialMap R S m (Finsupp.single d r) = monomial d.1 r := by
  rw [monomialMap, Finsupp.linearCombination_single, smul_monomial, smul_eq_mul, mul_one]

theorem monomialMap_injective (m : ℕ) : Function.Injective (monomialMap R S m) := by
  have h : LinearIndependent R fun d : monomialsOfDegree S m ↦ (monomial d.1 (1 : R)) := by
    have := (basisMonomials S R).linearIndependent.comp _ (Subtype.val_injective (p := fun d :
      S →₀ ℕ ↦ d.degree = m))
    rw [coe_basisMonomials] at this
    exact this
  exact h

theorem range_monomialMap (m : ℕ) :
    LinearMap.range (monomialMap R S m) = homogeneousSubmodule S R m := by
  apply le_antisymm
  · rw [monomialMap, Finsupp.range_linearCombination, Submodule.span_le]
    rintro _ ⟨d, rfl⟩
    exact isHomogeneous_monomial _ d.2
  · intro p hp
    rw [mem_homogeneousSubmodule] at hp
    rw [p.as_sum]
    refine Submodule.sum_mem _ fun v hv ↦ ?_
    have hvm : v.degree = m := by
      rw [Finsupp.degree_eq_weight_one]
      exact hp (mem_support_iff.mp hv)
    exact ⟨Finsupp.single ⟨v, hvm⟩ (p.coeff v), monomialMap_single _ _ _⟩

theorem monomialMap_lmapDomain (m : ℕ) (g : G) (v : monomialsOfDegree S m →₀ R) :
    monomialMap R S m (Finsupp.lmapDomain R R (g • · : monomialsOfDegree S m → _) v) =
      rename (g • · : S → S) (monomialMap R S m v) := by
  have h : monomialMap R S m ∘ₗ Finsupp.lmapDomain R R (g • · : monomialsOfDegree S m → _) =
      (rename (g • · : S → S)).toLinearMap ∘ₗ monomialMap R S m := by
    refine Finsupp.lhom_ext fun d r ↦ ?_
    simp only [LinearMap.comp_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      monomialMap_single, AlgHom.toLinearMap_apply, rename_monomial, coe_smul_monomialsOfDegree]
  exact LinearMap.congr_fun h v

theorem isomorphicPermutationModules_monomialsOfDegree (h : IsomorphicPermutationModules R G S T)
    (m : ℕ) : IsomorphicPermutationModules R G (monomialsOfDegree S m) (monomialsOfDegree T m) := by
  obtain ⟨E, hE⟩ := isomorphicPermutationModules_iff.mp h
  let Ψ : MvPolynomial S R ≃ₐ[R] MvPolynomial T R := AlgEquiv.ofAlgHom
    (substitution E.toLinearMap) (substitution E.symm.toLinearMap)
    (by rw [substitution_comp, LinearEquiv.comp_symm, substitution_id])
    (by rw [substitution_comp, LinearEquiv.symm_comp, substitution_id])
  have hΨ : (homogeneousSubmodule S R m).map Ψ.toLinearEquiv.toLinearMap =
      homogeneousSubmodule T R m := by
    apply le_antisymm
    · rintro _ ⟨p, hp, rfl⟩
      exact isHomogeneous_substitution E.toLinearMap hp
    · intro q hq
      refine ⟨Ψ.symm q, isHomogeneous_substitution E.symm.toLinearMap hq, ?_⟩
      exact Ψ.apply_symm_apply q
  let eS := (LinearEquiv.ofInjective _ (monomialMap_injective (R := R) (S := S) m)).trans
    (LinearEquiv.ofEq _ _ (range_monomialMap m))
  let eT := (LinearEquiv.ofInjective _ (monomialMap_injective (R := R) (S := T) m)).trans
    (LinearEquiv.ofEq _ _ (range_monomialMap m))
  let J := eS.trans ((Ψ.toLinearEquiv.ofSubmodules _ _ hΨ).trans eT.symm)
  have hJ : ∀ v, monomialMap R T m (J v) = substitution E.toLinearMap (monomialMap R S m v) := by
    intro v
    have : (eT (J v) : MvPolynomial T R) = monomialMap R T m (J v) := rfl
    rw [← this]
    simp only [J, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    rfl
  refine isomorphicPermutationModules_iff.mpr ⟨J, fun g ↦ LinearMap.ext fun v ↦ ?_⟩
  apply monomialMap_injective (R := R) (S := T) m
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [hJ, monomialMap_lmapDomain, substitution_rename hE, monomialMap_lmapDomain, hJ]

end Monomials

end B0081
