module

public import B0081.Torus.Restriction
public import B0081.Burnside.OrbitClass
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Nilpotent.Defs
public import Mathlib.Algebra.Algebra.Operations

@[expose] public noncomputable section

namespace B0081

universe u

open MvPolynomial Finset IntermediateField

open scoped Classical Pointwise

variable {k D : Type u} [Field k] [Field D] [Algebra k D] {S : Type u}
  [MulAction (D ≃ₐ[k] D) S] [Fintype S] {L : Subgroup (D ≃ₐ[k] D)} {W : Finset S}

section Invariants

theorem polynomialRingHom_mem_supported (hW : IsStable L W) {g : D ≃ₐ[k] D} (hg : g ∈ L)
    {p : MvPolynomial S D} (hp : p ∈ supported D (↑Wᶜ : Set S)) :
    polynomialRingHom k D S g p ∈ supported D (↑Wᶜ : Set S) := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨s, hs, rfl⟩ := hx
    rw [polynomialRingHom_X]
    exact Algebra.subset_adjoin ⟨g • s, Finset.mem_coe.mpr
      (isStable_compl hW g hg s (Finset.mem_coe.mp hs)), rfl⟩
  | algebraMap c =>
    rw [MvPolynomial.algebraMap_eq, polynomialRingHom_C]
    exact Subalgebra.algebraMap_mem _ (g c)
  | add x y _ _ hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact Subalgebra.mul_mem _ hx hy

theorem mem_span_polynomialInvariants [FiniteDimensional k D] (hW : IsStable L W)
    {p : MvPolynomial S D} (hp : p ∈ supported D (↑Wᶜ : Set S)) :
    p ∈ Submodule.span D (polynomialInvariants L W : Set (MvPolynomial S D)) := by
  have h := mem_span_invariants (isSemilinear_polynomialAction k D S)
    (isFixedField_fixedField (k := k) L) (Subalgebra.toSubmodule (supported D (↑Wᶜ : Set S)))
    (fun g hg v hv ↦ polynomialRingHom_mem_supported hW hg hv) hp
  refine Submodule.span_mono ?_ h
  rintro x ⟨hx1, hx2⟩
  exact ⟨hx1, hx2⟩

def esymmInvariant (hW : IsStable L W) (m : ℕ) : polynomialInvariants L W :=
  ⟨esymmOn D Wᶜ m, esymmOn_mem_supported Wᶜ m, fun _ hg ↦
    polynomialRingHom_esymmOn (isStable_compl hW) hg m⟩

def constantInvariant (c : fixedField L) : polynomialInvariants L W :=
  ⟨C (c : D), Subalgebra.algebraMap_mem _ (c : D), fun g hg ↦ by
    rw [polynomialRingHom_C, (mem_fixedField_iff L _).mp c.2 g hg]⟩

def strataInvariantIdeal (hW : IsStable L W) (j : ℕ) : Ideal (polynomialInvariants L W) :=
  Ideal.span (esymmInvariant hW '' {m | Wᶜ.card < m + j})

end Invariants

section StratumInvariants

omit [Fintype S] in
theorem smul_mem_strata [Fintype S] (hW : IsStable L W) {g : D ≃ₐ[k] D} (hg : g ∈ L)
    {j : ℕ} {W' : Finset S} (h : W' ∈ strata W j) : g • W' ∈ strata W j := by
  rw [mem_strata] at h ⊢
  refine ⟨?_, by rw [card_smul_finset, h.2]⟩
  rw [← smul_finset_eq_of_isStable hW hg]
  exact smul_finset_subset_smul_finset h.1

variable (L W) in
def stratumInvariants (j : ℕ) : Subalgebra k (strata W j → MvLaurentPolynomial S D) where
  carrier := {F | (∀ W', F W' ∈ laurentSupported D W'.1) ∧ ∀ g ∈ L, ∀ W' W'' : strata W j,
    W''.1 = g • W'.1 → laurentRingHom k D S g (F W') = F W''}
  mul_mem' {F G} hF hG := ⟨fun W' ↦ by
      simpa only [Pi.mul_apply] using Subalgebra.mul_mem _ (hF.1 W') (hG.1 W'),
    fun g hg W' W'' h ↦ by
      simp only [Pi.mul_apply]
      rw [map_mul, hF.2 g hg W' W'' h, hG.2 g hg W' W'' h]⟩
  add_mem' {F G} hF hG := ⟨fun W' ↦ by
      simpa only [Pi.add_apply] using Subalgebra.add_mem _ (hF.1 W') (hG.1 W'),
    fun g hg W' W'' h ↦ by
      simp only [Pi.add_apply]
      rw [map_add, hF.2 g hg W' W'' h, hG.2 g hg W' W'' h]⟩
  algebraMap_mem' c := ⟨fun W' ↦ Subalgebra.algebraMap_mem _ (algebraMap k D c),
    fun g _ W' W'' _ ↦ by
      change laurentRingHom k D S g (algebraMap k _ c) = algebraMap k _ c
      rw [IsScalarTower.algebraMap_apply k D, laurentRingHom_algebraMap, AlgEquiv.commutes]⟩

variable (L W) in
def stratumMap (j : ℕ) :
    polynomialInvariants L W →ₐ[k] stratumInvariants L W j :=
  (AlgHom.pi fun W' : strata W j ↦
    ((torusRestriction D W'.1).restrictScalars k).comp (polynomialInvariants L W).val).codRestrict
    _ fun b ↦ ⟨fun W' ↦ torusRestriction_mem_laurentSupported W'.1 b.1, fun g hg W' W'' h ↦ by
      change laurentRingHom k D S g (torusRestriction D W'.1 b.1) =
        torusRestriction D W''.1 b.1
      rw [← torusRestriction_polynomialRingHom, b.2.2 g hg, h]⟩

theorem stratumMap_apply (j : ℕ) (b : polynomialInvariants L W)
    (W' : strata W j) : (stratumMap L W j b).1 W' = torusRestriction D W'.1 b.1 := rfl

theorem stratumMap_strataInvariantIdeal (hW : IsStable L W) (j : ℕ) :
    strataInvariantIdeal hW j ≤ RingHom.ker (stratumMap L W j) := by
  rw [strataInvariantIdeal, Ideal.span_le]
  rintro _ ⟨m, hm, rfl⟩
  refine Subtype.ext (funext fun W' ↦ ?_)
  rw [stratumMap_apply]
  exact torusRestriction_esymmOn_eq_zero W'.2 hm

variable (L W) in
def stratumUnitInverse (j : ℕ) : stratumInvariants L W j :=
  ⟨fun W' ↦ ∏ s ∈ W'.1ᶜ, laurentVariableInv D s,
    fun W' ↦ Subalgebra.prod_mem _ fun s hs ↦
      laurentVariableInv_mem_laurentSupported (mem_compl.mp hs),
    fun g _ W' W'' h ↦ by
      change laurentRingHom k D S g (∏ s ∈ W'.1ᶜ, laurentVariableInv D s) =
        ∏ s ∈ W''.1ᶜ, laurentVariableInv D s
      rw [map_prod, h, compl_smul_finset, smul_finset_def,
        prod_image fun a _ b _ hab ↦ smul_left_cancel g hab]
      exact prod_congr rfl fun s _ ↦ laurentRingHom_laurentVariableInv g s⟩

theorem stratumMap_mul_stratumUnitInverse (hW : IsStable L W) (j : ℕ) :
    stratumMap L W j (esymmInvariant hW (Wᶜ.card - j)) * stratumUnitInverse L W j = 1 := by
  refine Subtype.ext (funext fun W' ↦ ?_)
  rw [Subalgebra.coe_mul, Pi.mul_apply, Subalgebra.coe_one, Pi.one_apply, stratumMap_apply]
  change torusRestriction D W'.1 (esymmOn D Wᶜ (Wᶜ.card - j)) *
    ∏ s ∈ W'.1ᶜ, laurentVariableInv D s = 1
  rw [torusRestriction_esymmOn_eq_prod W'.2, ← prod_mul_distrib]
  exact prod_eq_one fun s _ ↦ laurentVariable_mul_inv s

theorem isUnit_stratumMap (hW : IsStable L W) (j : ℕ) :
    IsUnit (stratumMap L W j (esymmInvariant hW (Wᶜ.card - j))) :=
  ⟨Units.mkOfMulEqOne _ _ (stratumMap_mul_stratumUnitInverse hW j), rfl⟩

variable (L W) in
abbrev stratumRing (hW : IsStable L W) (j : ℕ) : Type u :=
  Localization.Away (Ideal.Quotient.mk (strataInvariantIdeal hW j)
    (esymmInvariant hW (Wᶜ.card - j)))

def stratumQuotientMap (hW : IsStable L W) (j : ℕ) :
    polynomialInvariants L W ⧸ strataInvariantIdeal hW j →ₐ[k] stratumInvariants L W j :=
  Ideal.Quotient.liftₐ (strataInvariantIdeal hW j) (stratumMap L W j) fun _ hx ↦
    RingHom.mem_ker.mp (stratumMap_strataInvariantIdeal hW j hx)

def stratumLocalizationMap (hW : IsStable L W) (j : ℕ) :
    stratumRing L W hW j →ₐ[k] stratumInvariants L W j :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (Ideal.Quotient.mk (strataInvariantIdeal hW j)
    (esymmInvariant hW (Wᶜ.card - j)))) (f := stratumQuotientMap hW j) (by
      rintro ⟨_, n, rfl⟩
      rw [map_pow]
      exact (isUnit_stratumMap hW j).pow n)

def stratumRingMap (hW : IsStable L W) (j : ℕ) (b : polynomialInvariants L W) :
    stratumRing L W hW j :=
  IsLocalization.mk' (stratumRing L W hW j) (Ideal.Quotient.mk (strataInvariantIdeal hW j) b)
    (1 : Submonoid.powers (Ideal.Quotient.mk (strataInvariantIdeal hW j)
      (esymmInvariant hW (Wᶜ.card - j))))

theorem stratumLocalizationMap_stratumRingMap (hW : IsStable L W) (j : ℕ)
    (b : polynomialInvariants L W) :
    stratumLocalizationMap hW j (stratumRingMap hW j b) = stratumMap L W j b := by
  unfold stratumLocalizationMap stratumRingMap
  rw [IsLocalization.mk'_one, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  rfl

theorem stratumLocalizationMap_invSelf (hW : IsStable L W) (j : ℕ) :
    stratumLocalizationMap hW j (IsLocalization.Away.invSelf (Ideal.Quotient.mk
      (strataInvariantIdeal hW j) (esymmInvariant hW (Wᶜ.card - j)))) =
      stratumUnitInverse L W j := by
  have h0 : stratumRingMap hW j (esymmInvariant hW (Wᶜ.card - j)) *
      IsLocalization.Away.invSelf (Ideal.Quotient.mk (strataInvariantIdeal hW j)
        (esymmInvariant hW (Wᶜ.card - j))) = 1 := by
    unfold stratumRingMap
    rw [IsLocalization.mk'_one]
    exact IsLocalization.Away.mul_invSelf _
  have h1 := congrArg (stratumLocalizationMap hW j) h0
  rw [map_mul, stratumLocalizationMap_stratumRingMap, map_one] at h1
  have h2 := stratumMap_mul_stratumUnitInverse hW j
  exact (isUnit_stratumMap hW j).mul_left_cancel (h1.trans h2.symm)

end StratumInvariants

section Descent

variable (k D S) in
def subsetFunctionAction : (D ≃ₐ[k] D) →* AddMonoid.End (Finset S → MvLaurentPolynomial S D) where
  toFun g :=
    { toFun := fun F W' ↦ laurentRingHom k D S g (F (g⁻¹ • W'))
      map_zero' := funext fun _ ↦ map_zero _
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _ }
  map_one' := AddMonoidHom.ext fun F ↦ funext fun W' ↦ by
    change laurentRingHom k D S 1 (F (1⁻¹ • W')) = F W'
    rw [inv_one, one_smul, laurentRingHom_one]
  map_mul' g h := AddMonoidHom.ext fun F ↦ funext fun W' ↦ by
    change laurentRingHom k D S (g * h) (F ((g * h)⁻¹ • W')) =
      laurentRingHom k D S g (laurentRingHom k D S h (F (h⁻¹ • g⁻¹ • W')))
    rw [laurentRingHom_mul, mul_inv_rev, mul_smul]

omit [Fintype S] in
theorem subsetFunctionAction_apply (g : D ≃ₐ[k] D) (F : Finset S → MvLaurentPolynomial S D)
    (W' : Finset S) :
    subsetFunctionAction k D S g F W' = laurentRingHom k D S g (F (g⁻¹ • W')) := rfl

omit [Fintype S] in
theorem isSemilinear_subsetFunctionAction : IsSemilinear (subsetFunctionAction k D S) := by
  intro g c F
  funext W'
  rw [subsetFunctionAction_apply, Pi.smul_apply, laurentRingHom_smul, Pi.smul_apply,
    subsetFunctionAction_apply]

def extendByZero {W : Finset S} {j : ℕ} (F : strata W j → MvLaurentPolynomial S D) :
    Finset S → MvLaurentPolynomial S D :=
  fun W' ↦ if h : W' ∈ strata W j then F ⟨W', h⟩ else 0

theorem extendByZero_injective {j : ℕ} :
    Function.Injective (extendByZero (D := D) (W := W) (j := j)) := by
  intro F G h
  funext W'
  have := congrFun h W'.1
  simpa [extendByZero, W'.2] using this

theorem extendByZero_add {j : ℕ} (F G : strata W j → MvLaurentPolynomial S D) :
    extendByZero (F + G) = extendByZero F + extendByZero G := by
  funext W'
  by_cases h : W' ∈ strata W j <;> simp [extendByZero, h]

theorem extendByZero_smul {j : ℕ} (c : D) (F : strata W j → MvLaurentPolynomial S D) :
    extendByZero (c • F) = c • extendByZero F := by
  funext W'
  by_cases h : W' ∈ strata W j <;> simp [extendByZero, h]

theorem extendByZero_mem_invariants (hW : IsStable L W) {j : ℕ} {F : strata W j → _}
    (hF : F ∈ stratumInvariants L W j) :
    extendByZero F ∈ invariants (subsetFunctionAction k D S) L := by
  intro g hg
  funext W'
  rw [subsetFunctionAction_apply]
  by_cases h : W' ∈ strata W j
  · have h' : g⁻¹ • W' ∈ strata W j := smul_mem_strata hW (L.inv_mem hg) h
    simp only [extendByZero, h, h', ↓reduceDIte]
    exact hF.2 g hg ⟨_, h'⟩ ⟨W', h⟩ (smul_inv_smul g W').symm
  · have h' : g⁻¹ • W' ∉ strata W j := fun h'' ↦ h (by
      simpa using smul_mem_strata hW hg h'')
    simp only [extendByZero, h, h', ↓reduceDIte, map_zero]

variable [FiniteDimensional k D]

theorem stratumLocalizationMap_surjective (hW : IsStable L W) (j : ℕ) :
    Function.Surjective (stratumLocalizationMap hW j) := by
  intro F
  set ψ := stratumLocalizationMap hW j
  set σB := Ideal.Quotient.mk (strataInvariantIdeal hW j) (esymmInvariant hW (Wᶜ.card - j))
  have hρ := isSemilinear_subsetFunctionAction (k := k) (D := D) (S := S)
  have hF := isFixedField_fixedField (k := k) L
  have hconst : ∀ (c : fixedField L) (y : stratumRing L W hW j),
      (ψ (stratumRingMap hW j (constantInvariant c) * y)).1 = (c : D) • (ψ y).1 := by
    intro c y
    rw [map_mul, stratumLocalizationMap_stratumRingMap]
    funext W'
    change torusRestriction D W'.1 (C (c : D)) * (ψ y).1 W' = (c : D) • (ψ y).1 W'
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.smul_def]
  let R : Submodule (fixedField L) (Finset S → MvLaurentPolynomial S D) :=
    { carrier := Set.range fun y ↦ extendByZero (ψ y).1
      add_mem' := by
        rintro _ _ ⟨y, rfl⟩ ⟨z, rfl⟩
        refine ⟨y + z, ?_⟩
        change extendByZero (ψ (y + z)).1 = extendByZero (ψ y).1 + extendByZero (ψ z).1
        rw [map_add, Subalgebra.coe_add, extendByZero_add]
      zero_mem' := ⟨0, by
        change extendByZero (ψ 0).1 = 0
        rw [map_zero, Subalgebra.coe_zero]
        funext W'
        by_cases h : W' ∈ strata W j <;> simp [extendByZero, h]⟩
      smul_mem' := by
        rintro c _ ⟨y, rfl⟩
        refine ⟨stratumRingMap hW j (constantInvariant c) * y, ?_⟩
        change extendByZero (ψ (stratumRingMap hW j (constantInvariant c) * y)).1 =
          c • extendByZero (ψ y).1
        rw [hconst, extendByZero_smul]
        exact (algebraMap_smul D c _) }
  have hRinv : (R : Set _) ⊆ invariants (subsetFunctionAction k D S) L := by
    rintro _ ⟨y, rfl⟩
    exact extendByZero_mem_invariants hW (ψ y).2
  obtain ⟨p, hp, N, hpN⟩ := exists_mul_pow_eq_torusRestriction_strata (extendByZero F.1)
    (fun W' h ↦ by
      have : extendByZero F.1 W' = F.1 ⟨W', h⟩ := dite_eq_left h
      rw [this]
      exact F.2.1 ⟨W', h⟩)
  let G : MvPolynomial S D →ₗ[D] (Finset S → MvLaurentPolynomial S D) :=
    { toFun := fun q W' ↦ if W' ∈ strata W j then
        torusRestriction D W' q * (∏ s ∈ W'ᶜ, laurentVariableInv D s) ^ N else 0
      map_add' := fun q q' ↦ funext fun W' ↦ by
        by_cases h : W' ∈ strata W j <;> simp [h, add_mul]
      map_smul' := fun c q ↦ funext fun W' ↦ by
        by_cases h : W' ∈ strata W j <;> simp [h] }
  have hGF : G p = extendByZero F.1 := by
    funext W'
    by_cases h : W' ∈ strata W j
    · simp only [G, LinearMap.coe_mk, AddHom.coe_mk, h, ↓reduceIte, extendByZero, ↓reduceDIte]
      rw [← hpN W' h, torusRestriction_esymmOn_eq_prod h]
      simp only [extendByZero, h, ↓reduceDIte]
      rw [mul_assoc, ← mul_pow, ← prod_mul_distrib]
      rw [prod_eq_one fun s _ ↦ laurentVariable_mul_inv s, one_pow, mul_one]
    · simp [G, h, extendByZero]
  have hGB : ∀ b ∈ polynomialInvariants L W, G b ∈ R := by
    intro b hb
    refine ⟨stratumRingMap hW j ⟨b, hb⟩ * IsLocalization.Away.invSelf σB ^ N, ?_⟩
    simp only
    rw [map_mul, map_pow, stratumLocalizationMap_stratumRingMap, stratumLocalizationMap_invSelf]
    funext W'
    by_cases h : W' ∈ strata W j
    · simp only [extendByZero, h, ↓reduceDIte, G, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte]
      rfl
    · simp [extendByZero, h, G]
  have hspan : extendByZero F.1 ∈ Submodule.span D (R : Set (Finset S → _)) := by
    rw [← hGF]
    have := Submodule.apply_mem_span_image_of_mem_span G (mem_span_polynomialInvariants hW hp)
    refine Submodule.span_mono ?_ this
    rintro _ ⟨b, hb, rfl⟩
    exact hGB b hb
  obtain ⟨y, hy⟩ := mem_of_mem_span hρ hF R hRinv (extendByZero_mem_invariants hW F.2) hspan
  exact ⟨y, Subtype.ext (extendByZero_injective hy)⟩

theorem coordinateRestriction_mem_span (hW : IsStable L W) (j : ℕ) {z : MvPolynomial S D}
    (hz : z ∈ strataIdeal D W j) : coordinateRestriction D W z ∈ Submodule.span D
      (Subtype.val '' (strataInvariantIdeal hW j : Set (polynomialInvariants L W))) := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨m, hm, rfl⟩ | ⟨s, hs, rfl⟩
    · rw [coordinateRestriction_esymmOn, sdiff_eq_self_of_disjoint disjoint_compl_left]
      have hmem : esymmInvariant hW m ∈ strataInvariantIdeal hW j :=
        Ideal.subset_span (Set.mem_image_of_mem _ hm)
      exact Submodule.subset_span ⟨esymmInvariant hW m, hmem, rfl⟩
    · rw [coordinateRestriction_X, ite_eq_left (by simpa using hs)]
      exact zero_mem _
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx =>
    rw [smul_eq_mul, map_mul]
    have ha := mem_span_polynomialInvariants hW (coordinateRestriction_mem_supported W a)
    have hmul := Submodule.mul_mem_mul ha hx
    rw [Submodule.span_mul_span] at hmul
    refine Submodule.span_mono ?_ hmul
    rintro _ ⟨a', ha', x', ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨⟨a', ha'⟩ * y, Ideal.mul_mem_left _ _ hy, rfl⟩

theorem mem_strataInvariantIdeal_of_mem (hW : IsStable L W) (j : ℕ) (x : polynomialInvariants L W)
    (hx : x.1 ∈ strataIdeal D W j) : x ∈ strataInvariantIdeal hW j := by
  have hρ := isSemilinear_polynomialAction k D S
  have hF := isFixedField_fixedField (k := k) L
  let R : Submodule (fixedField L) (MvPolynomial S D) :=
    { carrier := Subtype.val '' (strataInvariantIdeal hW j : Set (polynomialInvariants L W))
      add_mem' := by
        rintro _ _ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩
        exact ⟨y + z, add_mem hy hz, rfl⟩
      zero_mem' := ⟨0, zero_mem _, rfl⟩
      smul_mem' := by
        rintro c _ ⟨y, hy, rfl⟩
        refine ⟨constantInvariant c * y, Ideal.mul_mem_left _ _ hy, ?_⟩
        change C (c : D) * y.1 = c • y.1
        rw [← smul_eq_C_mul]
        exact (algebraMap_smul D c y.1) }
  have hR : (R : Set (MvPolynomial S D)) ⊆ invariants (polynomialAction k D S) L := by
    rintro _ ⟨y, _, rfl⟩
    exact y.2.2
  have hspan : x.1 ∈ Submodule.span D (R : Set (MvPolynomial S D)) := by
    rw [← coordinateRestriction_eq_self x.2.1]
    exact coordinateRestriction_mem_span hW j hx
  obtain ⟨y, hy, hyx⟩ := mem_of_mem_span hρ hF R hR x.2.2 hspan
  rwa [← Subtype.ext hyx]

theorem ker_stratumLocalizationMap_le (hW : IsStable L W) (j : ℕ) :
    RingHom.ker (stratumLocalizationMap hW j) ≤ nilradical (stratumRing L W hW j) := by
  intro y hy
  set σB := Ideal.Quotient.mk (strataInvariantIdeal hW j) (esymmInvariant hW (Wᶜ.card - j))
  obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers σB)
    (S := stratumRing L W hW j) y
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h0 : stratumMap L W j b = 0 := by
    have h1 := congrArg (stratumLocalizationMap hW j)
      (IsLocalization.mk'_spec (stratumRing L W hW j) (Ideal.Quotient.mk _ b) s)
    rw [map_mul, RingHom.mem_ker.mp hy, zero_mul,
      ← IsLocalization.mk'_one (M := Submonoid.powers σB) (stratumRing L W hW j)] at h1
    change 0 = stratumLocalizationMap hW j (stratumRingMap hW j b) at h1
    rw [stratumLocalizationMap_stratumRingMap] at h1
    exact h1.symm
  have h2 : ∀ W' ∈ strata W j, torusRestriction D W' b.1 = 0 := fun W' h ↦
    congrFun (congrArg Subtype.val h0) ⟨W', h⟩
  obtain ⟨m, M, hmM⟩ := exists_pow_mul_mem_strataIdeal h2
  have h3 : esymmInvariant hW (Wᶜ.card - j) ^ M * b ^ m ∈ strataInvariantIdeal hW j :=
    mem_strataInvariantIdeal_of_mem hW j _ hmM
  rw [mem_nilradical]
  refine ⟨m, ?_⟩
  rw [← IsLocalization.mk'_pow, IsLocalization.mk'_eq_zero_iff]
  refine ⟨⟨σB ^ M, Submonoid.pow_mem _ (Submonoid.mem_powers _) M⟩, ?_⟩
  change σB ^ M * (Ideal.Quotient.mk _ b) ^ m = 0
  rw [← map_pow, ← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact h3

end Descent

end B0081
