module

public import B0198.Moment.Local.EnlargedGenerators
public import B0198.Moment.Local.LocalSquareRoots
public import B0198.Moment.Local.ResidualFields
public import B0198.Moment.Supports
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.Module.Hom

@[expose] public section

noncomputable section

namespace B0198.Moment.Local

open B0198.Arithmetic B0198.Twists NumberField B0198.Moment IsDedekindDomain
open scoped Pointwise

theorem isSquare_of_stabilizer_fixed {F L : Type} [Field F] [NumberField F] [Field L]
    [Algebra F L] [IsAlgClosure F L] (K : IntermediateField F L) [NumberField K]
    (q : PrimeIdeal K) (P : Ideal (𝓞 L)) (prime : P.IsPrime) (lies : P.LiesOver q.asIdeal)
    (u : Kˣ) (y : L) (hy : y ^ 2 = algebraMap K L u.val)
    (fix : ∀ g ∈ MulAction.stabilizer Gal(L/F) P, g y = y) :
    IsSquare (algebraMap K (q.adicCompletion K) u.val) := by
  have : IsAlgClosure K L :=
    ⟨IsAlgClosure.isAlgClosed F, Algebra.IsAlgebraic.tower_top (K := F) K⟩
  have : CharZero (q.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (q.adicCompletion K)).injective
  obtain ⟨j, ρ, hj, -, act⟩ := B0198.RamifiedCharacters.adic_embedding K L q P prime lies
    (AlgebraicClosure (q.adicCompletion K))
  have hfix (g : Gal(AlgebraicClosure (q.adicCompletion K)/q.adicCompletion K)) :
      g (j y) = j y := by
    rw [act g y]
    congr 1
    let σ := K.fixingSubgroupEquiv.symm (ρ g).val
    have hs : σ.val ∈ MulAction.stabilizer Gal(L/F) P := (ρ g).property
    exact fix σ.val hs
  obtain ⟨r, hr⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (j y)).mpr hfix
  refine ⟨r, (algebraMap (q.adicCompletion K)
    (AlgebraicClosure (q.adicCompletion K))).injective ?_⟩
  rw [← hj, ← hy, map_mul, hr, pow_two, map_mul]

theorem exists_additive_selection {U M : Type} [AddCommGroup U] [Module (ZMod 2) U]
    [AddCommGroup M] [Module (ZMod 2) M] (A : AddSubgroup U) (X : AddSubgroup (U × M))
    (h : ∀ a ∈ A, ∃ m, (a, m) ∈ X) : ∃ R : U →+ M, ∀ a ∈ A, (a, R a) ∈ X := by
  let A' : Submodule (ZMod 2) U := AddSubgroup.toZModSubmodule 2 A
  let X' : Submodule (ZMod 2) (U × M) := AddSubgroup.toZModSubmodule 2 X ⊓ A'.prod ⊤
  have memX (x : U × M) : x ∈ X' ↔ x ∈ X ∧ x.1 ∈ A :=
    ⟨fun hx => ⟨hx.1, hx.2.1⟩, fun hx => ⟨hx.1, hx.2, Submodule.mem_top⟩⟩
  let f : X' →ₗ[ZMod 2] A' := LinearMap.codRestrict A'
    ((LinearMap.fst (ZMod 2) U M).comp X'.subtype) fun x => ((memX _).mp x.2).2
  have hf : LinearMap.range f = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨a, ha⟩
    obtain ⟨m, hm⟩ := h a ha
    exact ⟨⟨(a, m), (memX _).mpr ⟨hm, ha⟩⟩, rfl⟩
  obtain ⟨g, hg⟩ := f.exists_rightInverse_of_surjective hf
  obtain ⟨R, hR⟩ := LinearMap.exists_extend
    ((LinearMap.snd (ZMod 2) U M).comp (X'.subtype.comp g))
  refine ⟨R.toAddMonoidHom, fun a ha => ?_⟩
  have ha' : a ∈ A' := ha
  have e1 : ((g ⟨a, ha'⟩ : X') : U × M).1 = a :=
    congrArg Subtype.val (LinearMap.congr_fun hg ⟨a, ha'⟩)
  have e2 : R a = ((g ⟨a, ha'⟩ : X') : U × M).2 := LinearMap.congr_fun hR ⟨a, ha'⟩
  have e : (a, R a) = ((g ⟨a, ha'⟩ : X') : U × M) := Prod.ext e1.symm e2
  change (a, R a) ∈ X
  rw [e]
  exact ((memX _).mp (g ⟨a, ha'⟩).2).1

abbrev distribActionOf {G U : Type} [Monoid G] [AddCommGroup U] (act : G → U →+ U)
    (one : ∀ x, act 1 x = x) (mul : ∀ g h x, act (g * h) x = act g (act h x)) :
    DistribMulAction G U where
  smul g x := act g x
  one_smul := one
  mul_smul := mul
  smul_zero g := map_zero (act g)
  smul_add g := map_add (act g)

variable {D : Datum}

def sectionPairs (d : LowDatum D) {U : Type} [AddCommGroup U] (act : Gal(D.L/D.F) → U →+ U)
    (p : PrimeIdeal D.F) : AddSubgroup (U × (Gal(D.L/D.F) → U)) where
  carrier := {x | IsLocallyConstant x.2 ∧ (∀ g h, x.2 (g * h) = x.2 g + act g (x.2 h)) ∧
    x.2 (selTau D.L p) = x.1 ∧
    (∀ q : PrimeIdeal D.F, q ∉ enlargedSet D → q ≠ p →
      ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), x.2 g = 0) ∧
    (IsSplitIn (referenceField d) p → ∀ v : Place D.F, IsOld (enlargedSet D) v →
      ∃ b : U, ∀ g ∈ decomposition D.L v, x.2 g = act g b - b)}
  zero_mem' := ⟨IsLocallyConstant.const 0, fun g h => by simp, rfl, fun _ _ _ _ _ => rfl,
    fun _ _ _ => ⟨0, fun g _ => by simp⟩⟩
  add_mem' := by
    rintro x y ⟨hx1, hx2, hx3, hx4, hx5⟩ ⟨hy1, hy2, hy3, hy4, hy5⟩
    refine ⟨hx1.add hy1, fun g h => ?_, ?_, fun q hq ne g hg => ?_, fun hs v hv => ?_⟩
    · simp only [Prod.snd_add, Pi.add_apply, hx2, hy2, map_add]
      abel
    · simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, hx3, hy3]
    · simp only [Prod.snd_add, Pi.add_apply, hx4 q hq ne g hg, hy4 q hq ne g hg, add_zero]
    · obtain ⟨b, hb⟩ := hx5 hs v hv
      obtain ⟨b', hb'⟩ := hy5 hs v hv
      refine ⟨b + b', fun g hg => ?_⟩
      simp only [Prod.snd_add, Pi.add_apply, hb g hg, hb' g hg, map_add]
      abel
  neg_mem' := by
    rintro x ⟨hx1, hx2, hx3, hx4, hx5⟩
    refine ⟨hx1.neg, fun g h => ?_, ?_, fun q hq ne g hg => ?_, fun hs v hv => ?_⟩
    · simp only [Prod.snd_neg, Pi.neg_apply, hx2, map_neg]
      abel
    · simp only [Prod.snd_neg, Prod.fst_neg, Pi.neg_apply, hx3]
    · simp only [Prod.snd_neg, Pi.neg_apply, hx4 q hq ne g hg, neg_zero]
    · obtain ⟨b, hb⟩ := hx5 hs v hv
      refine ⟨-b, fun g hg => ?_⟩
      simp only [Prod.snd_neg, Pi.neg_apply, hb g hg, map_neg]
      abel

theorem mem_sectionPairs (d : LowDatum D) {U : Type} [AddCommGroup U]
    (act : Gal(D.L/D.F) → U →+ U) (p : PrimeIdeal D.F) (x : U × (Gal(D.L/D.F) → U)) :
    x ∈ sectionPairs d act p ↔ IsLocallyConstant x.2 ∧
      (∀ g h, x.2 (g * h) = x.2 g + act g (x.2 h)) ∧ x.2 (selTau D.L p) = x.1 ∧
      (∀ q : PrimeIdeal D.F, q ∉ enlargedSet D → q ≠ p →
        ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), x.2 g = 0) ∧
      (IsSplitIn (referenceField d) p → ∀ v : Place D.F, IsOld (enlargedSet D) v →
        ∃ b : U, ∀ g ∈ decomposition D.L v, x.2 g = act g b - b) :=
  Iff.rfl

theorem residualField_le_referenceField (d : LowDatum D) :
    residualField D d.lattice ≤ referenceField d :=
  (IntermediateField.le_fixedField_iff_le_fixingSubgroup _ _).mpr
    ((Subgroup.closure_le _).mpr fun _ hg => hg.2.2.2.1)

theorem mem_residual_of_split (d : LowDatum D) {p : PrimeIdeal D.F}
    (hs : IsSplitIn (referenceField d) p) {g : Gal(D.L/D.F)}
    (hg : g ∈ decomposition D.L (.inl p)) : g ∈ (residualField D d.lattice).fixingSubgroup :=
  (IntermediateField.mem_fixingSubgroup_iff _ g).mpr fun x hx =>
    (IntermediateField.mem_fixingSubgroup_iff _ g).mp (hs g hg) x
      (residualField_le_referenceField d hx)

theorem exists_section_value (hS : IsEnlargedSet D (enlargedSet D)) (d : LowDatum D)
    {U : Type} [AddCommGroup U] [Module (ZMod 2) U] (act : Gal(D.L/D.F) → U →+ U)
    (one : ∀ x, act 1 x = x) (mul : ∀ g h x, act (g * h) x = act g (act h x))
    (triv : ∀ g ∈ (residualField D d.lattice).fixingSubgroup, ∀ x, act g x = x)
    (p : PrimeIdeal D.F) (odd : (2 : 𝓞 D.F) ∉ p.asIdeal) (hp : p ∉ enlargedSet D)
    (t : U) (ht : act (selPhi D.L p) t = t) : ∃ c, (t, c) ∈ sectionPairs d act p := by
  classical
  let : DistribMulAction Gal(D.L/D.F) U := distribActionOf act one mul
  have hT := lowDatum_stable d
  have hpS : p ∉ D.S := fun h => hp (hS.1 h)
  have : IsGalois D.F D.L := {}
  have : FiniteDimensional D.F (residualField D d.lattice) := finiteDimensional_residualField hT
  set H := Subgroup.closure (insert (selPhi D.L p)
    ((residualField D d.lattice).fixingSubgroup : Set Gal(D.L/D.F))) with hH
  have hHo : IsOpen (H : Set Gal(D.L/D.F)) :=
    Subgroup.isOpen_mono (fun g hg => Subgroup.subset_closure (Set.mem_insert_of_mem _ hg))
      (residualField D d.lattice).fixingSubgroup_isOpen
  set K := IntermediateField.fixedField H with hKdef
  have : FiniteDimensional D.F K := finiteDimensional_of_isOpen hHo
  have : NumberField K := NumberField.of_module_finite D.F K
  have hKH : K.fixingSubgroup = H := fixingSubgroup_fixedField_of_isOpen hHo
  have hK : K ∈ classFields D := Or.inr ⟨d, selPhi D.L p, rfl⟩
  have over := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) p
  have hpr : (primeAbove D.L p).IsPrime := over.1
  have hli : (primeAbove D.L p).LiesOver p.asIdeal := over.2
  have hD : MulAction.stabilizer Gal(D.L/D.F) (primeAbove D.L p) ≤ K.fixingSubgroup :=
    stabilizer_le_classField d.lattice hpS
  obtain ⟨hτ, mov⟩ := selTau_spec (L := D.L) p odd
  have fixed : ∀ g ∈ K.fixingSubgroup, g • t = t := by
    rw [hKH]
    have hle : H ≤ MulAction.stabilizer Gal(D.L/D.F) t := by
      rw [hH, Subgroup.closure_le]
      rintro g (rfl | hg)
      · exact ht
      · exact triv g hg t
    exact fun g hg => hle hg
  have unram : ∀ g ∈ (primeAbove D.L p).inertia Gal(D.L/D.F), ∀ x : U, g • x = x :=
    fun g hg x => triv g (inertia_le_residualField hpS d.lattice _ over.1 over.2 hg) x
  let q : PrimeIdeal K := ⟨(primeAbove D.L p).under (𝓞 K), inferInstance,
    Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot _⟩
  have hq : (primeAbove D.L p).LiesOver q.asIdeal := ⟨rfl⟩
  have qp : q.asIdeal.LiesOver p.asIdeal :=
    Ideal.LiesOver.tower_bot (primeAbove D.L p) q.asIdeal _
  have hqS : q ∉ primesOverSet K (enlargedSet D) :=
    not_mem_primesOverSet.mpr (under_ne_of_liesOver _ q p qp hp)
  have vanish (c : Gal(D.L/D.F) → U) (hc : ∀ r : PrimeIdeal D.F, (2 : 𝓞 D.F) ∉ r.asIdeal →
      r ∉ enlargedSet D → r ≠ p → ∀ Q : Ideal (𝓞 D.L), Q.IsPrime → Q.LiesOver r.asIdeal →
        ∃ b : U, ∀ g ∈ Q.inertia Gal(D.L/D.F), c g = g • b - b) :
      ∀ r : PrimeIdeal D.F, r ∉ enlargedSet D → r ≠ p →
        ∀ g ∈ (primeAbove D.L r).inertia Gal(D.L/D.F), c g = 0 := by
    intro r hr ne g hg
    have hrS : r ∉ D.S := fun h => hr (hS.1 h)
    have odd' : (2 : 𝓞 D.F) ∉ r.asIdeal := fun h => hrS (D.dyadic r h)
    have ov := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) r
    obtain ⟨b, hb⟩ := hc r odd' hr ne _ ov.1 ov.2
    rw [hb g hg]
    change act g b - b = 0
    rw [triv g (inertia_le_residualField hrS d.lattice _ ov.1 ov.2 hg) b, sub_self]
  by_cases hsplit : IsSplitIn (referenceField d) p
  swap
  · obtain ⟨a, ha⟩ := exists_outside_generator K (enlargedSet D) (hS.2.1 K hK) q
    obtain ⟨c, cl, cr, cτ, ci, -⟩ := prescribed_inertia_cocycle K (enlargedSet D) p
      (primeAbove D.L p) over.1 over.2 odd hp hD (selTau D.L p) hτ mov a ha t fixed unram
    exact ⟨c, cl, cr, cτ, vanish c ci, fun h => absurd h hsplit⟩
  have hKK : K ≤ residualField D d.lattice := by
    intro x hx
    rw [residualField, IntermediateField.mem_fixedField_iff]
    intro f hf
    have hf' : f ∈ H := Subgroup.subset_closure (Set.mem_insert_of_mem _
      ((IntermediateField.le_fixedField_iff_le_fixingSubgroup _ _).mp le_rfl hf))
    exact (IntermediateField.mem_fixedField_iff _ x).mp hx f hf'
  have fixunit : ∀ y : D.L, y ^ 2 ∈ residualField D d.lattice →
      IsSUnitOver (enlargedSet D) (y ^ 2) →
        ∀ g ∈ MulAction.stabilizer Gal(D.L/D.F) (primeAbove D.L p), g y = y := by
    intro y hy hU g hg
    have h2 : y ∈ referenceField d := by
      rw [referenceField, IntermediateField.mem_fixedField_iff]
      intro f hf
      have hle : Subgroup.closure (referenceKernel d) ≤ MulAction.stabilizer Gal(D.L/D.F) y := by
        rw [Subgroup.closure_le]
        intro f hf
        exact hf.2.2.2.2 y hy hU
      exact hle hf
    exact (IntermediateField.mem_fixingSubgroup_iff _ g).mp (hsplit g hg) y h2
  have hs : ∀ u : sUnits (primesOverSet K (enlargedSet D)), ¬ nonsplit u.val (.inl q) := by
    intro u hn
    have : IsAlgClosed D.L := IsAlgClosure.isAlgClosed D.F
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (((u.val : K) : D.L)) two_pos
    have hu1 := isSIntegral_of_ord K (enlargedSet D) u.val
      fun r hr => (mem_sUnits _ _).mp u.property r hr
    have hu2 := isSIntegral_of_ord K (enlargedSet D) u.val⁻¹
      fun r hr => (mem_sUnits _ _).mp ((sUnits _).inv_mem u.property) r hr
    have e : (((u.val⁻¹ : Kˣ) : K) : D.L) = (((u.val : Kˣ) : K) : D.L)⁻¹ := by
      rw [Units.val_inv_eq_inv_val, IntermediateField.coe_inv]
    have hU : IsSUnitOver (enlargedSet D) (y ^ 2) := by
      refine ⟨?_, ?_, ?_⟩
      · rw [hy]
        exact_mod_cast u.val.ne_zero
      · rw [hy]
        exact hu1
      · rw [hy, ← e]
        exact hu2
    have hfix := fixunit y (by rw [hy]; exact hKK (u.val : K).2) hU
    exact hn (isSquare_of_stabilizer_fixed K q (primeAbove D.L p) over.1 hq u.val y hy hfix)
  have hdy : ∀ s : PrimeIdeal D.F, (2 : 𝓞 D.F) ∈ s.asIdeal → s ∈ enlargedSet D :=
    fun s h => hS.1 (D.dyadic s h)
  obtain ⟨x, hx1, hx2⟩ := exists_generator_locally_square
    (outsidePrincipal_primesOverSet K (enlargedSet D) (hS.2.1 K hK))
    (dyadic_mem_primesOverSet K hdy) q hqS hs
  have ha : ∀ r : PrimeIdeal K, (∀ s ∈ enlargedSet D, r.asIdeal.under (𝓞 D.F) ≠ s.asIdeal) →
      ord r x = if r.asIdeal = (primeAbove D.L p).under (𝓞 K) then 1 else 0 := by
    intro r hr
    rw [hx2 r (not_mem_primesOverSet.mpr hr)]
    by_cases h : r = q
    · subst h
      have e : q.asIdeal = (primeAbove D.L p).under (𝓞 K) := rfl
      rw [ite_eq_left rfl, ite_eq_left e]
    · have h' : ¬ r.asIdeal = (primeAbove D.L p).under (𝓞 K) :=
        fun e => h (HeightOneSpectrum.ext e)
      rw [ite_eq_right h, ite_eq_right h']
  obtain ⟨c, cl, cr, cτ, ci, cV⟩ := prescribed_inertia_cocycle K (enlargedSet D) p
    (primeAbove D.L p) over.1 over.2 odd hp hD (selTau D.L p) hτ mov x ha t fixed unram
  have sqfin (w : PrimeIdeal K) (hw : w ∈ primesOverSet K (enlargedSet D)) :
      IsSquare (algebraMap K (w.adicCompletion K) x.val) := by
    have h1 : localClass (w.adicCompletion K) (QuotientGroup.mk x) = 1 :=
      congrFun (congrArg Prod.fst hx1) ⟨w, hw⟩
    rw [localClass_mk, squareClass_one_iff] at h1
    simpa using h1
  have sqinf (v : InfinitePlace K) : IsSquare (algebraMap K v.Completion x.val) := by
    have h1 : localClass v.Completion (QuotientGroup.mk x) = 1 :=
      congrFun (congrArg Prod.snd hx1) v
    rw [localClass_mk, squareClass_one_iff] at h1
    simpa using h1
  refine ⟨c, cl, cr, cτ, vanish c ci, fun _ v hv => cV _ ?_⟩
  intro y hy u hu g hmem
  rcases v with q' | v
  · have hq' : q' ∈ enlargedSet D := hv
    have ov := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) q'
    have hpr' : (primeAbove D.L q').IsPrime := ov.1
    have hli' : (primeAbove D.L q').LiesOver q'.asIdeal := ov.2
    have hQ : (g⁻¹ • primeAbove D.L q').IsPrime := ov.1.smul _
    have hQo : (g⁻¹ • primeAbove D.L q').LiesOver q'.asIdeal := by
      constructor
      ext z
      rw [Ideal.mem_under, Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]
      have fix : g • algebraMap (𝓞 D.F) (𝓞 D.L) z = algebraMap (𝓞 D.F) (𝓞 D.L) z :=
        RingOfIntegers.ext (g.commutes z.val)
      rw [fix]
      exact Ideal.mem_of_liesOver (primeAbove D.L q') q'.asIdeal z
    let w : PrimeIdeal K := ⟨(g⁻¹ • primeAbove D.L q').under (𝓞 K), inferInstance,
      Ideal.ne_bot_of_liesOver_of_ne_bot q'.ne_bot _⟩
    have hw : w ∈ primesOverSet K (enlargedSet D) := mem_primesOverSet.mpr
      ⟨q', hq', (Ideal.LiesOver.tower_bot (g⁻¹ • primeAbove D.L q') w.asIdeal _).over.symm⟩
    have hs' : (g⁻¹ * u * g) • (g⁻¹ • primeAbove D.L q') = g⁻¹ • primeAbove D.L q' := by
      rw [mul_smul, mul_smul, smul_inv_smul, MulAction.mem_stabilizer_iff.mp hu]
    exact root_fixed_of_isSquare K w x (sqfin w hw) _ hQ ⟨rfl⟩ _ hmem hs' y hy
  · obtain ⟨ι, hι, -⟩ := embeddingAbove_spec D.L v
    have hu' : ∀ z, ‖ι (u z)‖ = ‖ι z‖ := by
      have e : decomposition D.L (.inr v) = infiniteDecomposition D.L ι := by
        simp [decomposition, hι]
      rw [e] at hu
      exact hu
    let ι' : D.L →+* ℂ := ι.comp (g : D.L →+* D.L)
    have hn : ∀ z, ‖ι' ((g⁻¹ * u * g) z)‖ = ‖ι' z‖ := by
      intro z
      change ‖ι (g ((g⁻¹ * u * g) z))‖ = ‖ι (g z)‖
      rw [← AlgEquiv.mul_apply, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul,
        AlgEquiv.mul_apply, hu']
    exact root_fixed_of_isSquare_infinite K ι' x (sqinf _) _ hmem hn y hy

end B0198.Moment.Local
