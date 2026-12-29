module

public import B0178.Flock.Derivations
public import B0178.Representation.CharacteristicZero
public import Mathlib.FieldTheory.KummerPolynomial
public import Mathlib.FieldTheory.SeparablyGenerated
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.LinearAlgebra.TensorProduct.Lift

@[expose] public section

noncomputable section

namespace B0178

open Polynomial TrivSqZeroExt Module

variable {Ω : Type} [Field Ω] {k : Type} [Field k] [Algebra k Ω]

def dualNumberHom (F : IntermediateField k Ω) {D : Ω → Ω} (hD : IsDerivationOn k F D) :
    F →+* TrivSqZeroExt Ω Ω where
  toFun c := inl (c : Ω) + inr (D c)
  map_one' := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp
    · simp [hD.map_one]
  map_mul' a b := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp
    · simp only [IntermediateField.coe_mul, snd_add, snd_inl, snd_inr, zero_add, snd_mul,
        fst_add, fst_inl, fst_inr, add_zero, smul_eq_mul, op_smul_eq_mul,
        hD.map_mul a.2 b.2]
      ring
  map_zero' := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp
    · simp [hD.map_zero]
  map_add' a b := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp
    · simp [hD.map_add a.2 b.2]

theorem dualNumberHom_apply (F : IntermediateField k Ω) {D : Ω → Ω} (hD : IsDerivationOn k F D)
    (c : F) : dualNumberHom F hD c = inl (c : Ω) + inr (D c) :=
  rfl

theorem exists_isDerivationOn_adjoin_root {p : ℕ} [hp : Fact p.Prime] [CharP Ω p]
    {F : IntermediateField k Ω} {D : Ω → Ω} (hD : IsDerivationOn k F D) {z : Ω}
    (hz : z ^ p ∈ F) (hDz : D (z ^ p) = 0) :
    ∃ D' : Ω → Ω, IsDerivationOn k (IntermediateField.adjoin F {z} : Set Ω) D' ∧
      ∀ y ∈ F, D' y = D y := by
  classical
  by_cases hzF : z ∈ F
  · refine ⟨D, hD.mono ?_, fun _ _ => rfl⟩
    intro y hy
    have hbot : IntermediateField.adjoin F {z} = ⊥ :=
      IntermediateField.adjoin_simple_eq_bot_iff.2 (IntermediateField.mem_bot.2 ⟨⟨z, hzF⟩, rfl⟩)
    rw [SetLike.mem_coe, hbot, IntermediateField.mem_bot] at hy
    obtain ⟨c, rfl⟩ := hy
    exact c.2
  set c : F := ⟨z ^ p, hz⟩ with hc
  have hirr : Irreducible (X ^ p - C c) := by
    refine irreducible_X_pow_sub_C_of_prime hp.out fun b hb => hzF ?_
    have h1 : (b : Ω) ^ p = z ^ p := by
      have := congrArg Subtype.val hb
      simpa [hc] using this
    have h2 : (b : Ω) = z := frobenius_inj Ω p (by rw [frobenius_def, frobenius_def]; exact h1)
    exact h2 ▸ b.2
  have hmon : (X ^ p - C c : F[X]).Monic := monic_X_pow_sub_C c hp.out.ne_zero
  have hroot : aeval z (X ^ p - C c) = 0 := by
    simp [hc]
  have hint : IsIntegral F z := ⟨_, hmon, by rwa [← aeval_def]⟩
  have hmin : X ^ p - C c = minpoly F z := minpoly.eq_of_irreducible_of_monic hirr hroot hmon
  have heval : (minpoly F z).eval₂ (dualNumberHom F hD) (inl z) = 0 := by
    rw [← hmin, eval₂_sub, eval₂_X_pow, eval₂_C, inl_pow, dualNumberHom_apply]
    refine TrivSqZeroExt.ext ?_ ?_
    · simp [hc]
    · simp [hc, hDz]
  obtain ⟨Λ, hΛof, hΛroot⟩ : ∃ Λ : AdjoinRoot (minpoly F z) →+* TrivSqZeroExt Ω Ω,
      (∀ y : F, Λ (AdjoinRoot.of (minpoly F z) y) = dualNumberHom F hD y) ∧
        Λ (AdjoinRoot.root (minpoly F z)) = inl z :=
    ⟨AdjoinRoot.lift _ _ heval, fun _ => AdjoinRoot.lift_of heval, AdjoinRoot.lift_root heval⟩
  obtain ⟨e, he⟩ : ∃ e : AdjoinRoot (minpoly F z) ≃ₐ[F] IntermediateField.adjoin F {z},
      e (AdjoinRoot.root (minpoly F z)) = IntermediateField.AdjoinSimple.gen F z :=
    ⟨_, IntermediateField.adjoinRootEquivAdjoin_apply_root F hint⟩
  let Φ : IntermediateField.adjoin F {z} →+* TrivSqZeroExt Ω Ω :=
    Λ.comp (e.symm : IntermediateField.adjoin F {z} →+* AdjoinRoot (minpoly F z))
  have hΦF : ∀ y : F, Φ (algebraMap F (IntermediateField.adjoin F {z}) y) =
      dualNumberHom F hD y := by
    intro y
    change Λ (e.symm (algebraMap F _ y)) = _
    rw [AlgEquiv.commutes, AdjoinRoot.algebraMap_eq]
    exact hΛof y
  let fstRingHom : TrivSqZeroExt Ω Ω →+* Ω := (TrivSqZeroExt.fstHom Ω Ω Ω).toRingHom
  let G₂ : AdjoinRoot (minpoly F z) →ₐ[F] Ω :=
    { fstRingHom.comp Λ with
      commutes' := fun y => by
        change (Λ (algebraMap F (AdjoinRoot (minpoly F z)) y)).fst = _
        rw [AdjoinRoot.algebraMap_eq, hΛof, dualNumberHom_apply]
        simp }
  let G₁ : AdjoinRoot (minpoly F z) →ₐ[F] Ω :=
    (IntermediateField.adjoin F {z}).val.comp e.toAlgHom
  have hG : G₁ = G₂ := by
    refine AdjoinRoot.algHom_ext ?_
    change ((e (AdjoinRoot.root (minpoly F z)) : IntermediateField.adjoin F {z}) : Ω) =
      (Λ (AdjoinRoot.root (minpoly F z))).fst
    rw [he, hΛroot]
    simp
  have hfst : ∀ y : IntermediateField.adjoin F {z}, (Φ y).fst = y := by
    intro y
    have h1 := congrArg (fun G : AdjoinRoot (minpoly F z) →ₐ[F] Ω => G (e.symm y)) hG
    change ((e (e.symm y) : IntermediateField.adjoin F {z}) : Ω) = (Λ (e.symm y)).fst at h1
    rw [AlgEquiv.apply_symm_apply] at h1
    exact h1.symm
  let D' : Ω → Ω := fun y =>
    if hy : y ∈ IntermediateField.adjoin F {z} then (Φ ⟨y, hy⟩).snd else 0
  have hD' : ∀ y : IntermediateField.adjoin F {z}, D' y = (Φ y).snd := by
    intro y
    simp only [D', dite_eq_left y.2, Subtype.coe_eta]
  refine ⟨D', ⟨fun d => ?_, fun a ha b hb => ?_, fun a ha b hb => ?_⟩, fun y hy => ?_⟩
  · have h1 : algebraMap k Ω d = ((algebraMap F (IntermediateField.adjoin F {z})
        (algebraMap k F d) : IntermediateField.adjoin F {z}) : Ω) := rfl
    rw [h1, hD', hΦF, dualNumberHom_apply, snd_add, snd_inl, snd_inr, zero_add]
    exact hD.map_algebraMap d
  · calc D' (a + b) = (Φ (⟨a, ha⟩ + ⟨b, hb⟩)).snd := hD' (⟨a, ha⟩ + ⟨b, hb⟩)
      _ = (Φ ⟨a, ha⟩).snd + (Φ ⟨b, hb⟩).snd := by rw [_root_.map_add, snd_add]
      _ = D' a + D' b := (congrArg₂ (· + ·) (hD' ⟨a, ha⟩) (hD' ⟨b, hb⟩)).symm
  · calc D' (a * b) = (Φ (⟨a, ha⟩ * ⟨b, hb⟩)).snd := hD' (⟨a, ha⟩ * ⟨b, hb⟩)
      _ = (Φ ⟨a, ha⟩).fst * (Φ ⟨b, hb⟩).snd + (Φ ⟨a, ha⟩).snd * (Φ ⟨b, hb⟩).fst := by
        rw [_root_.map_mul, snd_mul, smul_eq_mul, op_smul_eq_mul]
      _ = a * D' b + b * D' a := by
        rw [hfst, hfst, ← hD', ← hD']
        ring
  · calc D' y = (Φ (algebraMap F (IntermediateField.adjoin F {z}) ⟨y, hy⟩)).snd :=
        hD' (algebraMap F (IntermediateField.adjoin F {z}) ⟨y, hy⟩)
      _ = D y := by rw [hΦF, dualNumberHom_apply, snd_add, snd_inl, snd_inr, zero_add]

open scoped Classical in
theorem isDerivationOn_of_derivation (F : IntermediateField k Ω) (D : Derivation k F F) :
    IsDerivationOn k (F : Set Ω) (fun z => if h : z ∈ F then ((D ⟨z, h⟩ : F) : Ω) else 0) := by
  refine ⟨fun c => ?_, fun a ha' b hb' => ?_, fun a ha' b hb' => ?_⟩
  · dsimp only
    rw [dite_eq_left (F.algebraMap_mem c)]
    have h1 : (⟨algebraMap k Ω c, F.algebraMap_mem c⟩ : F) = algebraMap k F c := rfl
    rw [h1, D.map_algebraMap]
    rfl
  · have ha : a ∈ F := ha'
    have hb : b ∈ F := hb'
    dsimp only
    rw [dite_eq_left (add_mem ha hb), dite_eq_left ha, dite_eq_left hb]
    have h1 : (⟨a + b, add_mem ha hb⟩ : F) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
    rw [h1, D.map_add]
    rfl
  · have ha : a ∈ F := ha'
    have hb : b ∈ F := hb'
    dsimp only
    rw [dite_eq_left (mul_mem ha hb), dite_eq_left ha, dite_eq_left hb]
    have h1 : (⟨a * b, mul_mem ha hb⟩ : F) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
    rw [h1, D.leibniz]
    rfl

open scoped IntermediateField.algebraAdjoinAdjoin Classical in
theorem exists_derivation_of_isTranscendenceBasis {L : Type} [Field L] [Algebra k L]
    {s : Set L} (hs : IsTranscendenceBasis k ((↑) : s → L))
    [Algebra.IsSeparable (IntermediateField.adjoin k (Set.range ((↑) : s → L))) L] (i : s) :
    ∃ D : Derivation k L L, ∀ j : s, D j = if j = i then 1 else 0 := by
  classical
  set S : Set L := Set.range ((↑) : s → L)
  set E := IntermediateField.adjoin k S
  set A := Algebra.adjoin k S
  let g : s → TrivSqZeroExt E E := fun u =>
    inl ⟨u, IntermediateField.subset_adjoin k S ⟨u, rfl⟩⟩ + (if u = i then inr 1 else 0)
  let ψ₀ : A →ₐ[k] TrivSqZeroExt E E :=
    (MvPolynomial.aeval g).comp hs.1.aevalEquiv.symm.toAlgHom
  have hcomp : (TrivSqZeroExt.fstHom k E E).comp (MvPolynomial.aeval g) =
      (IsScalarTower.toAlgHom k A E).comp hs.1.aevalEquiv.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro u
    rw [AlgHom.comp_apply, AlgHom.comp_apply, MvPolynomial.aeval_X]
    apply Subtype.ext
    change ((g u).fst : L) = ((hs.1.aevalEquiv (MvPolynomial.X u) : A) : L)
    rw [AlgebraicIndependent.aevalEquiv_apply_coe, MvPolynomial.aeval_X]
    simp only [g, fst_add, fst_inl]
    split_ifs <;> simp
  have hfst : ∀ a : A, (ψ₀ a).fst = algebraMap A E a := by
    intro a
    have := congrArg (fun f => f (hs.1.aevalEquiv.symm a)) hcomp
    simpa [ψ₀] using this
  have hunit : ∀ z : nonZeroDivisors A, IsUnit (ψ₀.toRingHom z) := by
    intro z
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, isUnit_iff_isUnit_fst, hfst]
    exact IsLocalization.map_units E z
  let ψ : E →+* TrivSqZeroExt E E := IsLocalization.lift (M := nonZeroDivisors A) hunit
  have hψa : ∀ a : A, ψ (algebraMap A E a) = ψ₀ a := fun a => IsLocalization.lift_eq hunit a
  have hψ : ∀ e : E, (ψ e).fst = e := by
    have h : (TrivSqZeroExt.fstHom k E E).toRingHom.comp ψ = RingHom.id E := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors A)
      ext a
      simp [hψa, hfst]
    intro e
    exact RingHom.congr_fun h e
  let D₀ := derivationOfDualNumber ψ hψ
  have hD₀t : ∀ u : s, D₀ ⟨u, IntermediateField.subset_adjoin k S ⟨u, rfl⟩⟩ =
      if u = i then 1 else 0 := by
    intro u
    have h1 : (⟨u, IntermediateField.subset_adjoin k S ⟨u, rfl⟩⟩ : E) =
        algebraMap A E (hs.1.aevalEquiv (MvPolynomial.X u)) := by
      apply Subtype.ext
      change (u : L) = ((hs.1.aevalEquiv (MvPolynomial.X u) : A) : L)
      rw [AlgebraicIndependent.aevalEquiv_apply_coe, MvPolynomial.aeval_X]
    rw [derivationOfDualNumber_apply, h1, hψa]
    change ((MvPolynomial.aeval g) (hs.1.aevalEquiv.symm
      (hs.1.aevalEquiv (MvPolynomial.X u)))).snd = _
    rw [AlgEquiv.symm_apply_apply, MvPolynomial.aeval_X]
    simp only [g, snd_add, snd_inl, zero_add]
    split_ifs <;> simp
  have hD₀K : ∀ c : k, D₀ (algebraMap k E c) = 0 := by
    intro c
    rw [derivationOfDualNumber_apply, IsScalarTower.algebraMap_apply k A E, hψa,
      AlgHom.commutes]
    rfl
  let D₁ : Derivation k E E := derivationOfAlgebraMap D₀ hD₀K
  have : Algebra.FormallyEtale E L := Algebra.FormallyEtale.of_isSeparable E L
  let D₂ : Derivation k E L := (Algebra.linearMap E L).compDer D₁
  let f₂ : KaehlerDifferential k L →ₗ[L] L :=
    (D₂.liftKaehlerDifferential.liftBaseChange L).comp
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k E L).symm.toLinearMap
  let D : Derivation k L L := f₂.compDer (KaehlerDifferential.D k L)
  have hD : ∀ a : E, D (algebraMap E L a) = algebraMap E L (D₁ a) := by
    intro a
    change f₂ (KaehlerDifferential.D k L (algebraMap E L a)) = _
    simp only [f₂, LinearMap.comp_apply, LinearEquiv.coe_coe,
      KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
      LinearMap.liftBaseChange_one_tmul, Derivation.liftKaehlerDifferential_comp_D]
    rfl
  refine ⟨D, fun j => ?_⟩
  have hj : (j : L) = algebraMap E L ⟨j, IntermediateField.subset_adjoin k S ⟨j, rfl⟩⟩ := rfl
  rw [hj, hD]
  change algebraMap E L (D₀ ⟨j, IntermediateField.subset_adjoin k S ⟨j, rfl⟩⟩) = _
  rw [hD₀t j]
  split_ifs <;> simp

theorem card_le_finrank_derivationValues [PerfectField k] {E : Type} [Finite E] (y : E → Ω)
    {ι : Type} [Fintype ι] {z : ι → Ω}
    (hz : ∀ i, z i ∈ IntermediateField.adjoin k (Set.range y)) (hind : AlgebraicIndependent k z) :
    Fintype.card ι ≤
      finrank Ω (derivationValues k (IntermediateField.adjoin k (Set.range y) : Set Ω) y) := by
  classical
  have : Fintype E := Fintype.ofFinite E
  set F := IntermediateField.adjoin k (Set.range y)
  obtain ⟨s, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k F
  set s' : Set F := (s : Set F) with hs'def
  have hsep' : Algebra.IsSeparable
      (IntermediateField.adjoin k (Set.range ((↑) : s' → F))) F := by
    rw [Subtype.range_coe]
    exact hsep
  have hs' : IsTranscendenceBasis k ((↑) : s' → F) := hs
  choose Dj hDj using fun i : s' => exists_derivation_of_isTranscendenceBasis hs' i
  let Dt : s' → Ω → Ω := fun i z =>
    if h : z ∈ F then ((Dj i ⟨z, h⟩ : F) : Ω) else 0
  have hDt : ∀ i, IsDerivationOn k (F : Set Ω) (Dt i) := fun i => isDerivationOn_of_derivation F _
  let w : s' → derivationValues k (F : Set Ω) y := fun i =>
    ⟨fun e => Dt i (y e), Dt i, hDt i, rfl⟩
  have hw : LinearIndependent Ω w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i0
    have hsum := IsDerivationOn.sum Finset.univ c (fun i _ => hDt i)
    have hzero : ∀ e, ∑ i, c i * Dt i (y e) = 0 := by
      intro e
      have := congrArg (fun v : derivationValues k (F : Set Ω) y => (v : E → Ω) e) hc
      simpa [w, Finset.sum_apply] using this
    have hF := hsum.eq_zero_of_mem_adjoin (F := F) le_rfl (by
      rintro _ ⟨e, rfl⟩
      exact hzero e) (i0 : F).2
    have hval : ∀ i, Dt i ((i0 : F) : Ω) = if i0 = i then 1 else 0 := by
      intro i
      simp only [Dt, dite_eq_left (i0 : F).2, Subtype.coe_eta, hDj i i0]
      split_ifs <;> simp
    simp only [hval, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true] at hF
    exact hF
  have h1 : Fintype.card s' ≤ finrank Ω (derivationValues k (F : Set Ω) y) :=
    hw.fintype_card_le_finrank
  let z' : ι → F := fun i => ⟨z i, hz i⟩
  have hind' : AlgebraicIndependent k z' := AlgebraicIndependent.of_comp F.val hind
  have h2 : Cardinal.mk ι ≤ Cardinal.mk s' :=
    hind'.cardinalMk_le_trdeg.trans hs'.cardinalMk_eq_trdeg.symm.le
  have h3 : Fintype.card ι ≤ Fintype.card s' := by
    rw [Cardinal.mk_fintype, Cardinal.mk_fintype] at h2
    exact_mod_cast h2
  exact h3.trans h1

theorem totalDegree_pderiv_lt {ι : Type} {f : MvPolynomial ι k} (i : ι)
    (h : MvPolynomial.pderiv i f ≠ 0) :
    (MvPolynomial.pderiv i f).totalDegree < f.totalDegree := by
  classical
  have key : ∀ m ∈ (MvPolynomial.pderiv i f).support,
      (m.sum fun _ e => e) < f.totalDegree := by
    intro m hm
    have hc : f.coeff (m + Finsupp.single i 1) ≠ 0 := by
      intro h0
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv, h0, zero_mul] at hm
      exact hm rfl
    have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.2 hc)
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl] at hle
    omega
  obtain ⟨m, hm⟩ :=
    Finset.nonempty_iff_ne_empty.2 fun h0 => h (MvPolynomial.support_eq_empty.1 h0)
  have hpos : (⊥ : ℕ) < f.totalDegree := (Nat.zero_le _).trans_lt (key m hm)
  exact (Finset.sup_lt_iff hpos).2 key

theorem algebraicIndependent_of_surjective [PerfectField k] {p : ℕ} [hp : Fact p.Prime]
    [CharP Ω p] {E : Type} {F : IntermediateField k Ω} {u : E → Ω} (hu : ∀ e, u e ∈ F)
    {B : Set E} [Finite B]
    (h : Function.Surjective (restrictTo (derivationValues k (F : Set Ω) u) B)) :
    AlgebraicIndependent k (fun b : B => u b) := by
  classical
  have : Fintype B := Fintype.ofFinite B
  have : CharP k p := (algebraMap k Ω).charP (algebraMap k Ω).injective p
  by_contra hind
  have hex : ∃ n, ∃ f : MvPolynomial B k, f.totalDegree = n ∧ f ≠ 0 ∧
      MvPolynomial.aeval (fun b : B => u b) f = 0 := by
    rw [algebraicIndependent_iff] at hind
    push Not at hind
    obtain ⟨f, hf, hf0⟩ := hind
    exact ⟨_, f, rfl, hf0, hf⟩
  obtain ⟨f, hfn, hf0, hfa⟩ := Nat.find_spec hex
  have hmin : ∀ G : MvPolynomial B k, G ≠ 0 → MvPolynomial.aeval (fun b : B => u b) G = 0 →
      f.totalDegree ≤ G.totalDegree := fun G hG hGa => by
    rw [hfn]
    exact Nat.find_min' hex ⟨G, rfl, hG, hGa⟩
  have H : ∀ s : Finset Ω, LinearIndepOn k id (s : Set Ω) →
      LinearIndepOn k (· ^ p) (s : Set Ω) := fun s hs => by
    refine hs.map_of_injective_injective (frobeniusEquiv k p).symm
      (frobenius Ω p).toAddMonoidHom (fun r hr => ?_) (fun m hm => ?_) (fun r m => ?_)
    · simpa using congrArg (frobeniusEquiv k p) hr
    · exact (pow_eq_zero_iff hp.out.ne_zero).1 hm
    · change ((frobeniusEquiv k p).symm r • m) ^ p = r • m ^ p
      rw [Algebra.smul_def, Algebra.smul_def, mul_pow, ← map_pow, frobeniusEquiv_symm_pow_p]
  obtain ⟨i, σ, hσ, hi⟩ :=
    MvPolynomial.exists_mem_support_not_dvd_of_forall_totalDegree_le p hp.out H hmin hf0 hfa
  have hσi : 1 ≤ σ i := Nat.pos_of_ne_zero fun h0 => hi (h0 ▸ dvd_zero p)
  have hle : Finsupp.single i 1 ≤ σ := Finsupp.single_le_iff.2 hσi
  have hm : σ - Finsupp.single i 1 + Finsupp.single i 1 = σ := tsub_add_cancel_of_le hle
  have hpd : MvPolynomial.pderiv i f ≠ 0 := by
    intro h0
    have := congrArg (fun q : MvPolynomial B k => q.coeff (σ - Finsupp.single i 1)) h0
    rw [MvPolynomial.coeff_pderiv, hm, AddMonoidAlgebra.coeff_zero] at this
    have hσi' : ((((σ - Finsupp.single i 1 : B →₀ ℕ) i : ℕ) : k) + 1) = (σ i : k) := by
      have := congrArg (fun m : B →₀ ℕ => m i) hm
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at this
      rw [← this, Nat.cast_add, Nat.cast_one]
    rw [hσi'] at this
    rcases mul_eq_zero.1 this with h1 | h1
    · exact (MvPolynomial.mem_support_iff.1 hσ) h1
    · exact hi ((CharP.cast_eq_zero_iff k p _).1 h1)
  have hci : MvPolynomial.aeval (fun b : B => u b) (MvPolynomial.pderiv i f) ≠ 0 := by
    intro h0
    have := hmin _ hpd h0
    have := totalDegree_pderiv_lt i hpd
    omega
  obtain ⟨⟨w, hw⟩, hwB⟩ := h (Pi.single i 1)
  obtain ⟨D, hD, rfl⟩ := hw
  have hchain := (hD.map_aeval_mvPolynomial (F := F) (fun b : B => hu b) f).2
  rw [hfa, hD.map_zero] at hchain
  have hval : ∀ b : B, D (u b) = (Pi.single i (1 : Ω) : B → Ω) b := fun b => congrFun hwB b
  simp only [hval] at hchain
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp)] at hchain
  simp only [Pi.single_eq_same, mul_one] at hchain
  exact hci hchain.symm

end B0178
