module

public import B0081.Torus.Stratum
public import B0081.Variety.Product

@[expose] public noncomputable section

namespace B0081

universe u

open MvPolynomial Finset IntermediateField MulAction

open scoped Classical Pointwise

variable {k D : Type u} [Field k] [Field D] [Algebra k D] {S : Type u}
  [MulAction (D ≃ₐ[k] D) S] [Fintype S] {L : Subgroup (D ≃ₐ[k] D)} {W : Finset S}

section Representatives

omit [Fintype S] in
theorem exists_smul_eq_orbitRep (L : Subgroup (D ≃ₐ[k] D)) (A : Finset S) :
    ∃ l ∈ L, l • A = orbitRep L A := by
  obtain ⟨⟨l, hl⟩, h⟩ := orbitRep_mem_orbit L A
  exact ⟨l, hl, h⟩

variable (L) in
def orbitElement (A : Finset S) : D ≃ₐ[k] D := (exists_smul_eq_orbitRep L A).choose

omit [Fintype S] in
theorem orbitElement_mem (A : Finset S) : orbitElement L A ∈ L :=
  (exists_smul_eq_orbitRep L A).choose_spec.1

omit [Fintype S] in
theorem orbitElement_smul (A : Finset S) : orbitElement L A • A = orbitRep L A :=
  (exists_smul_eq_orbitRep L A).choose_spec.2

omit [Fintype S] in
theorem orbitRep_orbitRep (A : Finset S) : orbitRep L (orbitRep L A) = orbitRep L A :=
  (orbitRep_eq_iff L _ _).mpr (orbitRep_mem_orbit L A)

omit [Fintype S] in
theorem orbitRep_smul {l : D ≃ₐ[k] D} (hl : l ∈ L) (A : Finset S) :
    orbitRep L (l • A) = orbitRep L A :=
  (orbitRep_eq_iff L _ _).mpr ⟨⟨l, hl⟩, rfl⟩

omit [Fintype S] in
theorem orbitRep_eq_self_of_isStable (hW : IsStable L W) : orbitRep L W = W := by
  obtain ⟨l, hl, h⟩ := exists_smul_eq_orbitRep L W
  rw [← h, smul_finset_eq_of_isStable hW hl]

omit [Fintype S] in
theorem stabilizerIn_eq_of_isStable (hW : IsStable L W) : stabilizerIn L W = L :=
  inf_eq_left.mpr ((le_stabilizer_iff_isStable L W).mpr hW)

variable (L W) in
def strataReps (j : ℕ) : Finset (Finset S) := (strata W j).image (orbitRep L)

theorem orbitRep_mem_strata (hW : IsStable L W) {j : ℕ} {A : Finset S} (hA : A ∈ strata W j) :
    orbitRep L A ∈ strata W j := by
  rw [← orbitElement_smul (L := L)]
  exact smul_mem_strata hW (orbitElement_mem A) hA

theorem mem_strata_of_mem_strataReps (hW : IsStable L W) {j : ℕ} {r : Finset S}
    (hr : r ∈ strataReps L W j) : r ∈ strata W j := by
  obtain ⟨A, hA, rfl⟩ := mem_image.mp hr
  exact orbitRep_mem_strata hW hA

theorem orbitRep_eq_self_of_mem_strataReps {j : ℕ} {r : Finset S}
    (hr : r ∈ strataReps L W j) : orbitRep L r = r := by
  obtain ⟨A, _, rfl⟩ := mem_image.mp hr
  exact orbitRep_orbitRep A

end Representatives

section Shapiro

variable (L W) in
abbrev stratumProduct (j : ℕ) : Type u :=
  ∀ r : strataReps L W j, torusInvariants k (stabilizerIn L r.1) r.1

def stratumProjection (hW : IsStable L W) (j : ℕ) (r : strataReps L W j) :
    stratumInvariants L W j →ₐ[k] torusInvariants k (stabilizerIn L r.1) r.1 :=
  ((Pi.evalAlgHom k _ ⟨r.1, mem_strata_of_mem_strataReps hW r.2⟩).comp
    (stratumInvariants L W j).val).codRestrict
    (torusInvariants k (stabilizerIn L r.1) r.1) fun F ↦ by
      let i : strata W j := ⟨r.1, mem_strata_of_mem_strataReps hW r.2⟩
      have h1 : F.1 i ∈ laurentSupported D r.1 := F.2.1 i
      have h2 : ∀ g ∈ stabilizerIn L r.1, laurentRingHom k D S g (F.1 i) = F.1 i :=
        fun g hg ↦ F.2.2 g (Subgroup.mem_inf.mp hg).1 i i
          (mem_stabilizer_iff.mp (Subgroup.mem_inf.mp hg).2).symm
      exact (⟨h1, h2⟩ : _ ∧ _)

def shapiroMap (hW : IsStable L W) (j : ℕ) :
    stratumInvariants L W j →ₐ[k] stratumProduct (k := k) L W j :=
  AlgHom.pi fun r ↦ stratumProjection hW j r

theorem shapiroMap_apply (hW : IsStable L W) (j : ℕ) (F : stratumInvariants L W j)
    (r : strataReps L W j) :
    (shapiroMap hW j F r).1 = F.1 ⟨r.1, mem_strata_of_mem_strataReps hW r.2⟩ := rfl

theorem eq_laurentRingHom_orbitElement (hW : IsStable L W) {j : ℕ} (F : stratumInvariants L W j)
    (W' : strata W j) : F.1 W' = laurentRingHom k D S (orbitElement L W'.1)⁻¹
      (F.1 ⟨orbitRep L W'.1, orbitRep_mem_strata hW W'.2⟩) := by
  refine (F.2.2 _ (L.inv_mem (orbitElement_mem W'.1)) _ _ ?_).symm
  change W'.1 = (orbitElement L W'.1)⁻¹ • orbitRep L W'.1
  rw [← orbitElement_smul (L := L) W'.1, inv_smul_smul]

theorem shapiroMap_injective (hW : IsStable L W) (j : ℕ) :
    Function.Injective (shapiroMap hW j) := by
  intro F G h
  refine Subtype.ext (funext fun W' ↦ ?_)
  rw [eq_laurentRingHom_orbitElement hW F W', eq_laurentRingHom_orbitElement hW G W']
  congr 1
  have := congrArg Subtype.val (congrFun h ⟨orbitRep L W'.1, mem_image_of_mem _ W'.2⟩)
  rwa [shapiroMap_apply, shapiroMap_apply] at this

theorem shapiroMap_surjective [Finite (D ≃ₐ[k] D)] (hW : IsStable L W) (j : ℕ) :
    Function.Surjective (shapiroMap hW j) := by
  intro c
  have hc : ∀ r r' : strataReps L W j, r = r' → (c r).1 = (c r').1 := by
    rintro r _ rfl
    rfl
  let rep : strata W j → strataReps L W j := fun W' ↦
    ⟨orbitRep L W'.1, mem_image_of_mem _ W'.2⟩
  let F : strata W j → MvLaurentPolynomial S D := fun W' ↦
    laurentRingHom k D S (orbitElement L W'.1)⁻¹ (c (rep W')).1
  have hF : F ∈ stratumInvariants L W j := by
    refine ⟨fun W' ↦ ?_, fun g hg W' W'' h ↦ ?_⟩
    · have h1 := laurentRingHom_mem_laurentSupported (orbitElement L W'.1)⁻¹ (c (rep W')).2.1
      have h2 : (orbitElement L W'.1)⁻¹ • orbitRep L W'.1 = W'.1 := by
        rw [← orbitElement_smul (L := L), inv_smul_smul]
      change _ ∈ laurentSupported D ((orbitElement L W'.1)⁻¹ • orbitRep L W'.1) at h1
      rwa [h2] at h1
    · have hrep : rep W'' = rep W' := Subtype.ext (by
        change orbitRep L W''.1 = orbitRep L W'.1
        rw [h, orbitRep_smul hg])
      have hmem : orbitElement L W''.1 * g * (orbitElement L W'.1)⁻¹ ∈
          stabilizerIn L (rep W').1 := by
        refine Subgroup.mem_inf.mpr ⟨L.mul_mem (L.mul_mem (orbitElement_mem _) hg)
          (L.inv_mem (orbitElement_mem _)), ?_⟩
        rw [mem_stabilizer_iff, mul_smul, mul_smul]
        change orbitElement L W''.1 • g • (orbitElement L W'.1)⁻¹ • orbitRep L W'.1 =
          orbitRep L W'.1
        have e1 : (orbitElement L W'.1)⁻¹ • orbitRep L W'.1 = W'.1 := by
          rw [← orbitElement_smul (L := L) W'.1, inv_smul_smul]
        rw [e1, ← h, orbitElement_smul, h, orbitRep_smul hg]
      have hinv := (c (rep W')).2.2 _ hmem
      have key : g * (orbitElement L W'.1)⁻¹ = (orbitElement L W''.1)⁻¹ *
          (orbitElement L W''.1 * g * (orbitElement L W'.1)⁻¹) := by group
      change laurentRingHom k D S g (laurentRingHom k D S (orbitElement L W'.1)⁻¹
        (c (rep W')).1) = laurentRingHom k D S (orbitElement L W''.1)⁻¹ (c (rep W'')).1
      rw [hc _ _ hrep, ← laurentRingHom_mul, key, laurentRingHom_mul, hinv]
  refine ⟨⟨F, hF⟩, funext fun r ↦ Subtype.ext ?_⟩
  rw [shapiroMap_apply]
  have hr : orbitRep L r.1 = r.1 := orbitRep_eq_self_of_mem_strataReps r.2
  have hrep : rep ⟨r.1, mem_strata_of_mem_strataReps hW r.2⟩ = r := Subtype.ext hr
  change laurentRingHom k D S (orbitElement L r.1)⁻¹ (c (rep ⟨r.1, _⟩)).1 = (c r).1
  rw [hc _ _ hrep]
  refine (c r).2.2 _ (Subgroup.mem_inf.mpr ⟨L.inv_mem (orbitElement_mem _), ?_⟩)
  rw [mem_stabilizer_iff, inv_smul_eq_iff, orbitElement_smul, hr]

def shapiroEquiv [Finite (D ≃ₐ[k] D)] (hW : IsStable L W) (j : ℕ) :
    stratumInvariants L W j ≃ₐ[k] stratumProduct (k := k) L W j :=
  AlgEquiv.ofBijective (shapiroMap hW j) ⟨shapiroMap_injective hW j, shapiroMap_surjective hW j⟩

end Shapiro

section Classes

variable [FiniteDimensional k D]

theorem finiteType_stratumInvariants (hW : IsStable L W) (j : ℕ) :
    Algebra.FiniteType k (stratumInvariants L W j) := by
  let := finiteType_polynomialInvariants hW
  exact Algebra.FiniteType.of_surjective (stratumLocalizationMap hW j)
    (stratumLocalizationMap_surjective hW j)

theorem finiteType_stratumProduct (hW : IsStable L W) (j : ℕ) :
    Algebra.FiniteType k (stratumProduct (k := k) L W j) :=
  (finiteType_stratumInvariants hW j).equiv (shapiroEquiv hW j)

theorem finiteType_torusInvariants (hW : IsStable L W) :
    Algebra.FiniteType k (torusInvariants k L W) := by
  have hmem : W ∈ strata W 0 := mem_strata.mpr ⟨subset_refl W, rfl⟩
  have hr : W ∈ strataReps L W 0 :=
    mem_image.mpr ⟨W, hmem, orbitRep_eq_self_of_isStable hW⟩
  let := finiteType_stratumProduct hW 0
  have h := Algebra.FiniteType.of_surjective
    (Pi.evalAlgHom k (fun r : strataReps L W 0 ↦ torusInvariants k (stabilizerIn L r.1) r.1)
      ⟨W, hr⟩) fun x ↦ ⟨Pi.single (⟨W, hr⟩ : strataReps L W 0) x, Pi.single_eq_same _ _⟩
  change Algebra.FiniteType k (torusInvariants k (stabilizerIn L W) W) at h
  rwa [stabilizerIn_eq_of_isStable hW] at h

variable (L W) in
def torusClass : GrothendieckRing k :=
  if h : IsStable L W then
    letI := finiteType_torusInvariants h
    specClass k (torusInvariants k L W)
  else 0

theorem torusClass_eq (hW : IsStable L W) :
    letI := finiteType_torusInvariants hW
    torusClass L W = specClass k (torusInvariants k L W) := by
  simp only [torusClass, hW, ↓reduceDIte]

theorem specClass_stratumRing (hW : IsStable L W) (j : ℕ) :
    letI := finiteType_polynomialInvariants hW
    specClass k (stratumRing L W hW j) =
      ∑ r ∈ strataReps L W j, torusClass (stabilizerIn L r) r := by
  let := finiteType_polynomialInvariants hW
  let := finiteType_stratumInvariants hW j
  let : ∀ r : strataReps L W j, Algebra.FiniteType k
      (torusInvariants k (stabilizerIn L r.1) r.1) := fun r ↦
    finiteType_torusInvariants (isStable_stabilizerIn L r.1)
  rw [← specClass_quotient_of_le_nilradical _ (ker_stratumLocalizationMap_le hW j),
    specClass_congr (Ideal.quotientKerAlgEquivOfSurjective
      (stratumLocalizationMap_surjective hW j)),
    specClass_congr (shapiroEquiv hW j), specClass_pi, ← sum_coe_sort (strataReps L W j)]
  refine Fintype.sum_congr _ _ fun r ↦ ?_
  rw [torusClass_eq (isStable_stabilizerIn L r.1)]

end Classes

end B0081
