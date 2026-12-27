module

public import Mathlib.RingTheory.Spectrum.Prime.Chevalley
public import B0078.OrbitClosure.ExactSequence
public import B0078.OrbitClosure.Descent
public import B0078.OrbitClosure.ValuationRing
public import B0078.OrbitClosure.CurveSelection

@[expose] public section

open Module MvPolynomial
open scoped Matrix

namespace B0078

noncomputable section

namespace OrbitClosure

variable {d₀ d₁ : ℕ}

abbrev σ (d₀ d₁ : ℕ) : Type := (Fin d₀ × Fin d₀) ⊕ (Fin d₁ × Fin d₁)

abbrev Sm (d₀ d₁ : ℕ) : Type := MvPolynomial (σ d₀ d₁) ℂ

abbrev Ar (d₀ d₁ : ℕ) : Type := MvPolynomial (Fin 3 × Fin d₁ × Fin d₀) ℂ

variable (d₀ d₁) in

def XA : Matrix (Fin d₀) (Fin d₀) (Sm d₀ d₁) :=
  (Matrix.mvPolynomialX (Fin d₀) (Fin d₀) ℂ).map (rename Sum.inl)

variable (d₀ d₁) in

def XB : Matrix (Fin d₁) (Fin d₁) (Sm d₀ d₁) :=
  (Matrix.mvPolynomialX (Fin d₁) (Fin d₁) ℂ).map (rename Sum.inr)

variable (d₀ d₁) in

def Δ : Sm d₀ d₁ := (XA d₀ d₁).det * (XB d₀ d₁).det

lemma det_XA_ne_zero : (XA d₀ d₁).det ≠ 0 := by
  rw [XA, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det]
  intro h
  exact Matrix.det_mvPolynomialX_ne_zero (Fin d₀) ℂ
    ((rename_injective _ Sum.inl_injective) (h.trans (map_zero _).symm))

lemma det_XB_ne_zero : (XB d₀ d₁).det ≠ 0 := by
  rw [XB, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det]
  intro h
  exact Matrix.det_mvPolynomialX_ne_zero (Fin d₁) ℂ
    ((rename_injective _ Sum.inr_injective) (h.trans (map_zero _).symm))

lemma Δ_ne_zero : Δ d₀ d₁ ≠ 0 := mul_ne_zero det_XA_ne_zero det_XB_ne_zero

abbrev Bg (d₀ d₁ : ℕ) : Type := Localization.Away (Δ d₀ d₁)

instance : IsDomain (Bg d₀ d₁) :=
  IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors Δ_ne_zero)

variable (m : Rep ℂ d₀ d₁)

def phiS : Ar d₀ d₁ →ₐ[ℂ] Sm d₀ d₁ :=
  aeval fun x => (XB d₀ d₁ * (m x.1).map (algebraMap ℂ (Sm d₀ d₁)) * (XA d₀ d₁).adjugate) x.2.1
      x.2.2

def ψ : Ar d₀ d₁ →ₐ[ℂ] Bg d₀ d₁ := (IsScalarTower.toAlgHom ℂ (Sm d₀ d₁) (Bg d₀ d₁)).comp (phiS m)

lemma ψ_apply (f : Ar d₀ d₁) : ψ m f = algebraMap (Sm d₀ d₁) (Bg d₀ d₁) (phiS m f) := rfl

def pt (g : GL (Fin d₀) ℂ × GL (Fin d₁) ℂ) : σ d₀ d₁ → ℂ :=
  Sum.elim (fun ab => (g.1 : Matrix (Fin d₀) (Fin d₀) ℂ) ab.1 ab.2)
    (fun ab => ((g.1 : Matrix (Fin d₀) (Fin d₀) ℂ).det)⁻¹ * (g.2 : Matrix (Fin d₁) (Fin d₁) ℂ) ab.1
        ab.2)

def ev (g : GL (Fin d₀) ℂ × GL (Fin d₁) ℂ) : Sm d₀ d₁ →+* ℂ := (aeval (pt g)).toRingHom

lemma map_XA_ev (g : GL (Fin d₀) ℂ × GL (Fin d₁) ℂ) :
    (XA d₀ d₁).map (ev g) = (g.1 : Matrix (Fin d₀) (Fin d₀) ℂ) := by
  ext a b; simp [XA, ev, pt, Matrix.mvPolynomialX_apply]

lemma map_XB_ev (g : GL (Fin d₀) ℂ × GL (Fin d₁) ℂ) :
    (XB d₀ d₁).map (ev g) =
      ((g.1 : Matrix (Fin d₀) (Fin d₀) ℂ).det)⁻¹ • (g.2 : Matrix (Fin d₁) (Fin d₁) ℂ) := by
  ext a b; simp [XB, ev, pt, Matrix.mvPolynomialX_apply]

lemma ev_phiS (g : GL (Fin d₀) ℂ × GL (Fin d₁) ℂ) (f : Ar d₀ d₁) :
    ev g (phiS m f) = eval (Rep.flat (Rep.act g m)) f := by
  have : (aeval (pt g)).comp (phiS m) = aeval (Rep.flat (Rep.act g m)) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨j, r, c⟩
    rw [AlgHom.comp_apply, phiS, aeval_X, aeval_X]
    change ((XB d₀ d₁ * (m j).map (algebraMap ℂ (Sm d₀ d₁)) * (XA d₀ d₁).adjugate).map (ev g)) r c =
      Rep.act g m j r c
    have hm : ((m j).map (algebraMap ℂ (Sm d₀ d₁))).map (ev g) = m j := by
      ext a b; simp [ev]
    have hadj : (XA d₀ d₁).adjugate.map (ev g) = ((XA d₀ d₁).map (ev g)).adjugate := by
      rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate]; rfl
    rw [Matrix.map_mul, Matrix.map_mul, hm, hadj, map_XA_ev, map_XB_ev, Rep.act,
      Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv']
    simp only [Matrix.smul_mul]
    exact congrFun (congrFun (Matrix.mul_smul _ _ _).symm r) c
  rw [← coe_aeval_eq_eval, ← this]
  rfl

lemma ev_Δ_isUnit (g : GL (Fin d₀) ℂ × GL (Fin d₁) ℂ) : IsUnit (ev g (Δ d₀ d₁)) := by
  rw [Δ, map_mul, RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply,
    RingHom.mapMatrix_apply, map_XA_ev, map_XB_ev, Matrix.det_smul, isUnit_iff_ne_zero]
  have h0 := (Matrix.isUnit_iff_isUnit_det _).mp g.1.isUnit
  have h1 := (Matrix.isUnit_iff_isUnit_det _).mp g.2.isUnit
  exact mul_ne_zero h0.ne_zero (mul_ne_zero (pow_ne_zero _ (inv_ne_zero h0.ne_zero)) h1.ne_zero)

lemma eval_eq_zero_of_degenerates {n : Rep ℂ d₀ d₁} (h : Rep.Degenerates m n) {f : Ar d₀ d₁}
    (hf : ψ m f = 0) : eval (Rep.flat n) f = 0 := by
  have h' : ∀ f : Ar d₀ d₁, (∀ y ∈ Rep.flat '' Set.range fun g => Rep.act g m, eval y f = 0) →
      eval (Rep.flat n) f = 0 := h
  refine h' f ?_
  rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
  rw [← ev_phiS, ← IsLocalization.Away.lift_eq (S := Bg d₀ d₁) (Δ d₀ d₁) (ev_Δ_isUnit g),
    ← ψ_apply, hf, map_zero]

lemma ψ_finitePresentation : (ψ m).toRingHom.FinitePresentation := by
  refine (RingHom.FinitePresentation.of_finiteType).mp ?_
  refine RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℂ (Ar d₀ d₁)) ?_
  rw [show (ψ m).toRingHom.comp (algebraMap ℂ (Ar d₀ d₁)) = algebraMap ℂ (Bg d₀ d₁) from
    RingHom.ext fun c => (ψ m).commutes c]
  have := IsLocalization.Away.finitePresentation (Δ d₀ d₁) (S := Bg d₀ d₁)
  exact RingHom.finiteType_algebraMap.mpr
    (Algebra.FiniteType.trans (S := Sm d₀ d₁) inferInstance inferInstance)

lemma exists_h : ∃ h : Ar d₀ d₁, ψ m h ≠ 0 ∧ ∀ q : Ideal (Ar d₀ d₁), q.IsPrime →
    RingHom.ker (ψ m) ≤ q → h ∉ q → ∃ Q : Ideal (Bg d₀ d₁), Q.IsPrime ∧ Q.comap (ψ m) = q := by
  obtain ⟨S, hS⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr
    (PrimeSpectrum.isConstructible_range_comap (ψ_finitePresentation m))
  have hP : (⟨RingHom.ker (ψ m), RingHom.ker_isPrime _⟩ : PrimeSpectrum (Ar d₀ d₁)) ∈ S.toSet := by
    rw [hS]
    refine ⟨⟨⊥, Ideal.isPrime_bot⟩, PrimeSpectrum.ext ?_⟩
    rw [PrimeSpectrum.comap_asIdeal, ← RingHom.ker_eq_comap_bot]
    rfl
  simp only [PrimeSpectrum.ConstructibleSetData.toSet, Set.mem_iUnion] at hP
  obtain ⟨C, hC, hPC⟩ := hP
  simp only [PrimeSpectrum.BasicConstructibleSetData.toSet, Set.mem_sdiff,
    PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff, Set.range_subset_iff,
    SetLike.mem_coe] at hPC
  refine ⟨C.f, fun h0 => hPC.2 (RingHom.mem_ker.mpr h0), fun q hq hPq hfq => ?_⟩
  have hq' : (⟨q, hq⟩ : PrimeSpectrum (Ar d₀ d₁)) ∈ S.toSet := by
    simp only [PrimeSpectrum.ConstructibleSetData.toSet, Set.mem_iUnion]
    refine ⟨C, hC, ?_⟩
    simp only [PrimeSpectrum.BasicConstructibleSetData.toSet, Set.mem_sdiff,
      PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff, Set.range_subset_iff,
      SetLike.mem_coe]
    exact ⟨fun i => hPq (hPC.1 i), hfq⟩
  rw [hS] at hq'
  obtain ⟨Q, hQ⟩ := hq'
  refine ⟨Q.asIdeal, Q.isPrime, ?_⟩
  have := congrArg PrimeSpectrum.asIdeal hQ
  rw [PrimeSpectrum.comap_asIdeal] at this
  exact this

def yq (q : Ideal (Ar d₀ d₁)) : Rep (Ar d₀ d₁ ⧸ q) d₀ d₁ :=
  fun j => Matrix.of fun r c => Ideal.Quotient.mk q (X (j, r, c))

lemma map_injective' {α β : Type*} {f : α → β} (hf : Function.Injective f) {a b : ℕ} :
    Function.Injective fun M : Matrix (Fin a) (Fin b) α => M.map f :=
  fun _ _ h => Matrix.ext fun i j => hf (congrFun (congrFun h i) j)

lemma lift_mats_aux {D T : Type*} [CommRing D] [IsDomain D] [Algebra ℂ D] [CommRing T] [IsDomain T]
    [Algebra ℂ T] (ι : D →+* T) (hι : Function.Injective ι)
    (hιC : ∀ c : ℂ, ι (algebraMap ℂ D c) = algebraMap ℂ T c) (y : Rep D d₀ d₁)
    (Ab : Matrix (Fin d₀) (Fin d₀) T) (Bb : Matrix (Fin d₁) (Fin d₁) T) (hdetA : Ab.det ≠ 0)
    (hdetB : Bb.det ≠ 0) (hyT : ∀ j, (y j).map ι = Bb * (m j).map (algebraMap ℂ T) * Ab.adjugate) :
    ∃ (J₀ : Matrix (Fin d₀) (Fin d₀) D) (J₁ : Matrix (Fin d₁) (Fin d₁) D),
      J₀.det ≠ 0 ∧ J₁.det ≠ 0 ∧ ∀ j, y j * J₀ = J₁ * (m j).map (algebraMap ℂ D) := by
  classical
  have hrelT : ∀ j, (y j).map ι * Ab = (Ab.det • Bb) * (m j).map (algebraMap ℂ T) := by
    intro j
    rw [hyT, Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul]
  let K := FractionRing D
  let F := FractionRing T
  let τ : K →+* F := IsFractionRing.map hι
  have hτ : ∀ x : D,
      τ (algebraMap D K x) = algebraMap T F (ι x) := fun x => IsLocalization.map_eq _ x
  have : Infinite K := Infinite.of_injective (algebraMap ℂ K) (algebraMap ℂ K).injective
  have hinjF : Function.Injective (algebraMap T F) := IsFractionRing.injective T F
  have hinjK : Function.Injective (algebraMap D K) := IsFractionRing.injective D K
  let y' : Fin 3 → Matrix (Fin d₁) (Fin d₀) K := fun j => (y j).map (algebraMap D K)
  let m' : Fin 3 → Matrix (Fin d₁) (Fin d₀) K :=
    fun j => ((m j).map (algebraMap ℂ D)).map (algebraMap D K)
  have hdetAF : (Ab.map (algebraMap T F)).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero_iff _ hinjF).mpr hdetA
  have hdetBF : ((Ab.det • Bb).map (algebraMap T F)).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, Matrix.det_smul]
    exact (map_ne_zero_iff _ hinjF).mpr (mul_ne_zero (pow_ne_zero _ hdetA) hdetB)
  have hrelF : ∀ j, (y' j).map τ * Ab.map (algebraMap T F) =
      (Ab.det • Bb).map (algebraMap T F) * (m' j).map τ := by
    intro j
    have h1 : (y' j).map τ = ((y j).map ι).map (algebraMap T F) := by
      ext a b; simp [y', hτ]
    have h2 : (m' j).map τ = ((m j).map (algebraMap ℂ T)).map (algebraMap T F) := by
      ext a b; simp [m', hτ, hιC]
    rw [h1, h2, ← Matrix.map_mul, ← Matrix.map_mul, hrelT]
  obtain ⟨Xm, Ym, hX, hY, hXY⟩ :=
    exists_inv_solution τ y' m' _ _ hdetAF hdetBF hrelF
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors D)
    (fun x : (Fin d₀ × Fin d₀) ⊕ (Fin d₁ × Fin d₁) =>
      Sum.elim (fun ab : Fin d₀ × Fin d₀ => Xm ab.1 ab.2) (fun ab : Fin d₁ × Fin d₁ => Ym ab.1 ab.2)
        x : _ → K)
  set β := algebraMap D K (b : D) with hβ
  have hb' : ∀ x : (Fin d₀ × Fin d₀) ⊕ (Fin d₁ × Fin d₁), ∃ r : D, algebraMap D K r = β *
      Sum.elim (fun ab : Fin d₀ × Fin d₀ => Xm ab.1 ab.2) (fun ab : Fin d₁ × Fin d₁ => Ym ab.1 ab.2)
          x :=
    fun x => by
      obtain ⟨r, hr⟩ := RingHom.mem_rangeS.mp (hb x)
      exact ⟨r, by rw [hr, Algebra.smul_def]⟩
  choose J hJ using hb'
  let J₀ : Matrix (Fin d₀) (Fin d₀) D := Matrix.of fun a c => J (Sum.inl (a, c))
  let J₁ : Matrix (Fin d₁) (Fin d₁) D := Matrix.of fun a c => J (Sum.inr (a, c))
  have hJ₀ : J₀.map (algebraMap D K) = β • Xm := by
    ext a c; simp [J₀, hJ]
  have hJ₁ : J₁.map (algebraMap D K) = β • Ym := by
    ext a c; simp [J₁, hJ]
  have hb0 : β ≠ 0 := (map_ne_zero_iff _ hinjK).mpr (nonZeroDivisors.coe_ne_zero b)
  refine ⟨J₀, J₁, ?_, ?_, fun j => ?_⟩
  · intro h0
    have := congrArg (algebraMap D K) h0
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hJ₀, Matrix.det_smul, map_zero] at this
    exact mul_ne_zero (pow_ne_zero _ hb0) hX this
  · intro h0
    have := congrArg (algebraMap D K) h0
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hJ₁, Matrix.det_smul, map_zero] at this
    exact mul_ne_zero (pow_ne_zero _ hb0) hY this
  · apply map_injective' hinjK
    simp only
    rw [Matrix.map_mul, Matrix.map_mul, hJ₀, hJ₁, Matrix.mul_smul, Matrix.smul_mul]
    exact congrArg _ (hXY j)

lemma lift_mats (q : Ideal (Ar d₀ d₁)) [q.IsPrime] (Q : Ideal (Bg d₀ d₁)) [Q.IsPrime]
    (hQ : Q.comap (ψ m) = q) :
    ∃ (J₀ : Matrix (Fin d₀) (Fin d₀) (Ar d₀ d₁ ⧸ q)) (J₁ : Matrix (Fin d₁) (Fin d₁) (Ar d₀ d₁ ⧸ q)),
      J₀.det ≠ 0 ∧ J₁.det ≠ 0 ∧ ∀ j,
          yq q j * J₀ = J₁ * (m j).map (algebraMap ℂ (Ar d₀ d₁ ⧸ q)) := by
  classical
  have hle : q ≤ Q.comap (ψ m).toRingHom := le_of_eq (by rw [← hQ]; rfl)
  have hge : Q.comap (ψ m).toRingHom ≤ q := le_of_eq (by rw [← hQ]; rfl)
  let ι : Ar d₀ d₁ ⧸ q →+* Bg d₀ d₁ ⧸ Q := Ideal.quotientMap Q (ψ m).toRingHom hle
  have hι : Function.Injective ι := Ideal.quotientMap_injective' hge
  have hιC : ∀ c : ℂ, ι (algebraMap ℂ (Ar d₀ d₁ ⧸ q) c) = algebraMap ℂ (Bg d₀ d₁ ⧸ Q) c := by
    intro c
    rw [← Ideal.Quotient.mk_algebraMap, Ideal.quotientMap_mk]
    change Ideal.Quotient.mk Q ((ψ m) (algebraMap ℂ _ c)) = _
    rw [AlgHom.commutes, Ideal.Quotient.mk_algebraMap]
  let πT : Sm d₀ d₁ →+* Bg d₀ d₁ ⧸ Q :=
    (Ideal.Quotient.mk Q).comp (algebraMap (Sm d₀ d₁) (Bg d₀ d₁))
  have hπC : ∀ c : ℂ, πT (algebraMap ℂ (Sm d₀ d₁) c) = algebraMap ℂ (Bg d₀ d₁ ⧸ Q) c := by
    intro c
    simp only [πT, RingHom.comp_apply]
    rw [← IsScalarTower.algebraMap_apply, Ideal.Quotient.mk_algebraMap]
  have hyT : ∀ j, (yq q j).map ι = (XB d₀ d₁).map πT *
      (m j).map (algebraMap ℂ (Bg d₀ d₁ ⧸ Q)) * ((XA d₀ d₁).map πT).adjugate := by
    intro j
    have hm : (m j).map (algebraMap ℂ (Bg d₀ d₁ ⧸ Q)) =
        ((m j).map (algebraMap ℂ (Sm d₀ d₁))).map πT := by
      ext a b; simp only [Matrix.map_apply]; exact (hπC _).symm
    have hadj : ((XA d₀ d₁).map πT).adjugate = (XA d₀ d₁).adjugate.map πT := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]; rfl
    rw [hm, hadj, ← Matrix.map_mul, ← Matrix.map_mul]
    ext r c
    simp only [Matrix.map_apply, yq, Matrix.of_apply]
    rw [Ideal.quotientMap_mk]
    change Ideal.Quotient.mk Q (ψ m (X (j, r, c))) = _
    rw [ψ_apply, phiS, aeval_X]
    rfl
  have hunit : IsUnit (πT ((XA d₀ d₁).det * (XB d₀ d₁).det)) :=
    (IsLocalization.Away.algebraMap_isUnit (S := Bg d₀ d₁) (Δ d₀ d₁)).map (Ideal.Quotient.mk Q)
  rw [map_mul] at hunit
  have hdetA : ((XA d₀ d₁).map πT).det ≠ 0 := by
    have e : ((XA d₀ d₁).map πT).det = πT (XA d₀ d₁).det := (RingHom.map_det πT _).symm
    rw [e]; exact (isUnit_of_mul_isUnit_left hunit).ne_zero
  have hdetB : ((XB d₀ d₁).map πT).det ≠ 0 := by
    have e : ((XB d₀ d₁).map πT).det = πT (XB d₀ d₁).det := (RingHom.map_det πT _).symm
    rw [e]; exact (isUnit_of_mul_isUnit_right hunit).ne_zero
  exact lift_mats_aux m ι hι hιC (yq q) _ _ hdetA hdetB hyT

lemma toLin'_injective_of_det {d : ℕ} {J : Matrix (Fin d) (Fin d) ℂ} (h : J.det ≠ 0) :
    Function.Injective (Matrix.toLin' J) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hv' : J *ᵥ v = 0 := hv
  have h1 : J.adjugate *ᵥ (J *ᵥ v) = J.det • v := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [hv', Matrix.mulVec_zero] at h1
  exact (smul_eq_zero.mp h1.symm).resolve_left h

def isoOfMats {m n : Rep ℂ d₀ d₁} {J₀ : Matrix (Fin d₀) (Fin d₀) ℂ}
    {J₁ : Matrix (Fin d₁) (Fin d₁) ℂ} (h₀ : J₀.det ≠ 0) (h₁ : J₁.det ≠ 0)
    (h : ∀ j, n j * J₀ = J₁ * m j) : KMod.Iso (Rep.toKMod m) (Rep.toKMod n) where
  e₀ := LinearEquiv.ofInjectiveEndo (Matrix.toLin' J₀) (toLin'_injective_of_det h₀)
  e₁ := LinearEquiv.ofInjectiveEndo (Matrix.toLin' J₁) (toLin'_injective_of_det h₁)
  comm j := LinearMap.ext fun v => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_ofInjectiveEndo,
      Rep.toKMod, Matrix.toLin'_apply, Matrix.mulVec_mulVec, h j]

def sesOfIso {U V : KMod} (e : KMod.Iso V U) : KMod.SES U (KMod.sum V KMod.zero) KMod.zero where
  i := ⟨LinearMap.inl ℂ _ _ ∘ₗ (e.e₀.symm : U.V₀ →ₗ[ℂ] V.V₀),
    LinearMap.inl ℂ _ _ ∘ₗ (e.e₁.symm : U.V₁ →ₗ[ℂ] V.V₁),
    fun j => LinearMap.ext fun u => Prod.ext (e.symm_comm_apply j u) (Subsingleton.elim _ _)⟩
  p := ⟨LinearMap.snd ℂ _ _, LinearMap.snd ℂ _ _,
      fun j => LinearMap.ext fun _ => Subsingleton.elim _ _⟩
  inj₀ := LinearMap.inl_injective.comp e.e₀.symm.injective
  inj₁ := LinearMap.inl_injective.comp e.e₁.symm.injective
  surj₀ := fun z => ⟨(0, z), rfl⟩
  surj₁ := fun z => ⟨(0, z), rfl⟩
  exact₀ := fun x => ⟨fun _ => ⟨e.e₀ x.1, Prod.ext (by simp) (Subsingleton.elim _ _)⟩,
    fun _ => Subsingleton.elim _ _⟩
  exact₁ := fun x => ⟨fun _ => ⟨e.e₁ x.1, Prod.ext (by simp) (Subsingleton.elim _ _)⟩,
    fun _ => Subsingleton.elim _ _⟩

lemma iso_of_maximal {n : Rep ℂ d₀ d₁} (Q : Ideal (Bg d₀ d₁)) [Q.IsPrime]
    (hQ : Q.comap (ψ m) = RingHom.ker (aeval (Rep.flat n) : Ar d₀ d₁ →ₐ[ℂ] ℂ)) :
    Nonempty (KMod.Iso (Rep.toKMod m) (Rep.toKMod n)) := by
  have hsurj : Function.Surjective (aeval (Rep.flat n) : Ar d₀ d₁ →ₐ[ℂ] ℂ) :=
    fun c => ⟨C c, by simp⟩
  have : (RingHom.ker (aeval (Rep.flat n) : Ar d₀ d₁ →ₐ[ℂ] ℂ)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨J₀, J₁, h₀, h₁, hJ⟩ := lift_mats m _ Q hQ
  let e := Ideal.quotientKerAlgEquivOfSurjective hsurj
  let eR : (Ar d₀ d₁ ⧸ RingHom.ker (aeval (Rep.flat n) : Ar d₀ d₁ →ₐ[ℂ] ℂ)) →+* ℂ := e
  have hdet : ∀ {d : ℕ} (J : Matrix (Fin d) (Fin d) _), J.det ≠ 0 → (J.map eR).det ≠ 0 :=
    fun J hJ0 => by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact (map_ne_zero_iff _ e.injective).mpr hJ0
  refine ⟨isoOfMats (J₀ := J₀.map eR) (J₁ := J₁.map eR) (hdet J₀ h₀) (hdet J₁ h₁) fun j => ?_⟩
  have h1 : (yq _ j).map eR = n j := by
    ext r c
    simp only [Matrix.map_apply, yq, Matrix.of_apply]
    show aeval (Rep.flat n) (X (j, r, c)) = n j r c
    rw [aeval_X]; rfl
  have h2 : ((m j).map (algebraMap ℂ _)).map eR = m j := by
    ext r c
    simp only [Matrix.map_apply]
    exact e.commutes _
  have := congrArg (fun M => M.map eR) (hJ j)
  simp only [Matrix.map_mul] at this
  rwa [h1, h2] at this

theorem exists_ses_of_degenerates {m n : Rep ℂ d₀ d₁} (h : Rep.Degenerates m n) :
    ∃ Z : KMod, Nonempty (KMod.SES (Rep.toKMod n) (KMod.sum (Rep.toKMod m) Z) Z) := by
  classical
  obtain ⟨hh, hψh, hlift⟩ := exists_h m
  set evn : Ar d₀ d₁ →ₐ[ℂ] ℂ := aeval (Rep.flat n)
  set P := RingHom.ker (ψ m)
  have hPp : P.IsPrime := RingHom.ker_isPrime _
  have hP : P ≤ RingHom.ker evn := fun f hf => by
    rw [RingHom.mem_ker] at hf ⊢
    exact eval_eq_zero_of_degenerates m h hf
  by_cases hn : evn hh = 0
  · let evD : (Ar d₀ d₁ ⧸ P) →ₐ[ℂ] ℂ := Ideal.Quotient.liftₐ P evn fun a ha => hP ha
    have hD0 : Ideal.Quotient.mk P hh ≠ 0 := fun h0 =>
      hψh (RingHom.mem_ker.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0))
    obtain ⟨qD, hqD, hqle, hhq, hqne, ι, hι, hιfin⟩ := exists_curve evD hD0 hn
    let q := qD.comap (Ideal.Quotient.mk P)
    have : q.IsPrime := Ideal.comap_isPrime _ _
    have hPq : P ≤ q := fun x hx => by
      show Ideal.Quotient.mk P x ∈ qD
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact qD.zero_mem
    obtain ⟨Q, hQp, hQq⟩ := hlift q inferInstance hPq hhq
    obtain ⟨J₀, J₁, h₀, h₁, hJ⟩ := lift_mats m q Q hQq
    let φq : (Ar d₀ d₁ ⧸ q) →ₐ[ℂ] (Ar d₀ d₁ ⧸ P) ⧸ qD :=
      Ideal.quotientMapₐ qD (Ideal.Quotient.mkₐ ℂ P) le_rfl
    have hφq : Function.Injective φq :=
      Ideal.quotientMap_injective' (f := (Ideal.Quotient.mkₐ ℂ P : Ar d₀ d₁ →+* Ar d₀ d₁ ⧸ P))
        (H := le_rfl) le_rfl
    let ev' : ((Ar d₀ d₁ ⧸ P) ⧸ qD) →ₐ[ℂ] ℂ := Ideal.Quotient.liftₐ qD evD fun a ha => hqle ha
    have hev'ne : RingHom.ker ev' ≠ ⊥ := by
      obtain ⟨x, hx, hxq⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne hqle hqne)
      intro h0
      have : Ideal.Quotient.mk qD x ∈ RingHom.ker ev' := hx
      rw [h0, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at this
      exact hxq this
    obtain ⟨R, _, _, _, _, res, hres, hkerm, ρ, hρ, hρC, hρev⟩ := exists_dvr ι hι hιfin ev' hev'ne
    let σ : (Ar d₀ d₁ ⧸ q) →+* R := ρ.comp φq.toRingHom
    have hσ : Function.Injective σ := hρ.comp hφq
    have hσC : ∀ c, σ (algebraMap ℂ _ c) = algebraMap ℂ R c := fun c => by
      show ρ (φq (algebraMap ℂ _ c)) = _
      rw [φq.commutes]; exact hρC c
    have hdet : ∀ {d : ℕ} (J : Matrix (Fin d) (Fin d) _), J.det ≠ 0 → (J.map σ).det ≠ 0 :=
      fun J hJ0 => by
        rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
        exact (map_ne_zero_iff _ hσ).mpr hJ0
    refine exists_ses_of_dvr res hres hkerm m n ((yq q).map σ) ?_ (hdet J₀ h₀) (hdet J₁ h₁)
      fun j => ?_
    · funext j
      ext r c
      simp only [Rep.map, Matrix.map_apply, yq, Matrix.of_apply]
      show res (ρ (φq (Ideal.Quotient.mk q (X (j, r, c))))) = n j r c
      rw [hρev]
      show evn (X (j, r, c)) = n j r c
      rw [aeval_X]; rfl
    · have h2 : ((m j).map (algebraMap ℂ _)).map σ = (m j).map (algebraMap ℂ R) := by
        ext r c
        simp only [Matrix.map_apply]
        exact hσC _
      have := congrArg (fun M => M.map σ) (hJ j)
      simp only [Matrix.map_mul] at this
      rw [h2] at this
      exact this
  · obtain ⟨Q, hQp, hQ⟩ := hlift (RingHom.ker evn) (RingHom.ker_isPrime _) hP hn
    obtain ⟨e⟩ := iso_of_maximal m Q hQ
    exact ⟨KMod.zero, ⟨sesOfIso e⟩⟩

end OrbitClosure

end

end B0078
