module

public import B0199.Moment.Arith.PrefixFields
public import B0199.Moment.Arith.DiscriminantTower

@[expose] public section

noncomputable section

namespace B0199.Moment.Arith

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField IntermediateField
open scoped Classical

variable {D : Datum}

theorem zeta_mem_residualField (T : Set (SpaceP D.p D.n)) :
    (zetaL D : D.L) ∈ residualField D T := by
  rw [residualField_eq]
  exact (mem_fixedField_iff _ _).mpr fun g hg => hg.2

theorem prefixField_structure (d : LowDatum D) {t : ℕ}
    (η : Fin t → Gal(D.L/D.F) → ZMod D.p) (f : Gal(D.L/D.F) → PrefixRingP D d.lattice t)
    (hη : ∀ j, IsLocallyConstant (η j) ∧ ∀ g h, η j (g * h) = η j g + η j h)
    (hf : IsLocallyConstant f ∧ ∀ g h, f (g * h) = f g + prefixActionP D d.lattice η g (f h)) :
    FiniteDimensional D.F (prefixFieldP d η f) ∧ IsGalois D.F (prefixFieldP d η f) ∧
      residualField D d.lattice ≤ prefixFieldP d η f ∧
      ∃ a : ℕ, a ≤ t + 2 ^ t * D.n ∧ Module.finrank D.F (prefixFieldP d η f) =
        D.p ^ a * Module.finrank D.F (residualField D d.lattice) := by
  obtain ⟨K, hfd, hgal, hK₀, hK, s, hs, hdeg⟩ := compositum_structure d (ι := Unit)
    (fun _ => η) (fun _ => f) (fun _ => hη) (fun _ => hf)
  have hset : {g | g ∈ (residualField D d.lattice).fixingSubgroup ∧ (∀ j, η j g = 0) ∧
      f g = 0} = (K.fixingSubgroup : Set Gal(D.L/D.F)) := by
    ext g
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, hK]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, fun _ => ⟨h2, h3⟩⟩,
      fun ⟨h1, h2⟩ => ⟨h1, (h2 ()).1, (h2 ()).2⟩⟩
  have hKeq : prefixFieldP d η f = K := by
    show IntermediateField.fixedField (Subgroup.closure _) = K
    rw [hset, Subgroup.closure_eq]
    exact InfiniteGalois.fixedField_fixingSubgroup K
  rw [hKeq]
  refine ⟨hfd, hgal, hK₀, s, ?_, hdeg⟩
  simpa using hs

theorem prefixFieldBoundsP : PrefixFieldBoundsP := by
  intro D d t K₀ S' Adm
  have hT := stable_lattice d
  have hp0 : 0 < D.p := (Fact.out : D.p.Prime).pos
  have : FiniteDimensional D.F K₀ := finiteDimensional_residualField D _ hT
  have : IsGalois D.F K₀ := isGalois_residualField hT
  have : NumberField K₀ := NumberField.of_module_finite D.F K₀
  have hζ := isPrimitiveRoot_zetaL D
  have hζK₀ : (zetaL D : D.L) ∈ K₀ := zeta_mem_residualField d.lattice
  have hμ : ∃ ζ : K₀, IsPrimitiveRoot ζ D.p :=
    ⟨⟨_, hζK₀⟩, hζ.of_map_of_injective (f := algebraMap K₀ D.L) (algebraMap K₀ D.L).injective⟩
  have hspec := enlargedSetSpec D
  set r := 2 ^ t * (t + 2 ^ t * D.n) with hr
  set N₀ := (powerClassSet D.p K₀ ∅).ncard *
    D.p ^ (Module.finrank D.F K₀ * (S'.card + 3 * t)) with hN₀
  set J := D.p ^ (1 + N₀ * D.p ^ r) with hJ
  set X := Real.log (absoluteDiscriminant K₀) with hX
  set a : ℝ := D.p * Module.finrank ℚ D.F * Real.log D.p with ha
  set c : ℝ := ((D.p - 1 : ℕ) : ℝ) ^ 2 with hc
  set sS := ∑ q ∈ S', Real.log (primeNorm q) with hsS
  set C : ℝ := D.p ^ r * X + r * D.p ^ r * Module.finrank D.F K₀ * (a + c * sS + c) with hC
  refine ⟨J, C, fun E P η f hA => ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := prefixField_structure d η f hA.2.1
      ⟨hA.2.2.2.1, hA.2.2.2.2.1⟩
    exact ⟨h1, h2, h3, h4, fun q hq hqP =>
      prefixField_unramified d E P η f hA.2.2.1 hA.2.2.2 q hq hqP⟩
  intro ι _ _ E P η f R hι hA hR hRk T U
  obtain ⟨hfd, hgal, hK₀T, s, hs, hdeg⟩ := iSup_prefixField_structure d η f
    (fun i j => (hA i).2.1 j) fun i => ⟨(hA i).2.2.2.1, (hA i).2.2.2.2.1⟩
  have : FiniteDimensional D.F T := hfd
  have : IsGalois D.F T := hgal
  have hsr : s ≤ r := hs.trans (Nat.mul_le_mul_right _ hι)
  have hTn : (⨆ i, prefixFieldP d (η i) (f i) : IntermediateField D.F D.L).fixingSubgroup.Normal :=
    (InfiniteGalois.normal_iff_isGalois _).mpr hgal
  have hAin : ∀ q : PrimeIdeal D.F, q ∉ S' ∪ R → ∀ Q : Ideal (𝓞 D.L), Q.IsPrime →
      Q.LiesOver q.asIdeal → Q.inertia Gal(D.L/D.F) ≤ T.fixingSubgroup := fun q hq Q hQ hl =>
    inertia_le_iSup_prefixField d E P η f R (fun i j q hq hqP => (hA i).2.2.1 j q hq hqP)
      (fun i => (hA i).2.2.2) hR hTn q hq Q hQ hl
  obtain ⟨hWfin, hWcard⟩ := unramifiedPChars_card_le K₀ T hμ hK₀T hdeg (S' ∪ R) hAin
  have hAcard : (S' ∪ R).card ≤ S'.card + 3 * t :=
    (Finset.card_union_le _ _).trans (by omega)
  have hWJ : Nat.card (unramifiedPChars D.p T (S' ∪ R)) ≤ J := by
    refine hWcard.trans (Nat.pow_le_pow_right hp0 (Nat.add_le_add_left ?_ 1))
    refine Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp0
      (Nat.mul_le_mul_left _ hAcard))) (Nat.pow_le_pow_right hp0 hsr)
  let m : U → unramifiedPChars D.p T (S' ∪ R) := fun ψ =>
    ⟨ψ.1, ψ.2.1, fun q hq Q hQ hl g hg =>
      ψ.2.2 q (fun h => hq (Finset.mem_union_left _ h))
        (fun h => hq (Finset.mem_union_right _ h)) Q hQ hl g hg⟩
  have minj : Function.Injective m := fun ψ ψ' h =>
    Subtype.ext (congrArg (fun z : unramifiedPChars D.p T (S' ∪ R) => z.1) h)
  have : NumberField T := NumberField.of_module_finite D.F T
  have hpA : ∀ q : PrimeIdeal D.F, (D.p : 𝓞 D.F) ∈ q.asIdeal → q ∈ S' ∪ R := fun q h =>
    Finset.mem_union_left _ (hspec.2.1 q h)
  have hζT : (zetaL D : D.L) ∈ T := hK₀T hζK₀
  refine ⟨⟨Finite.of_injective m minj, (Nat.card_le_card_of_injective m minj).trans hWJ⟩,
    (classGroup_quotient_le T hζ hζT (S' ∪ R) hpA hWfin).trans hWJ, ?_⟩
  intro _
  have hlog := log_absoluteDiscriminant_le_of_le_p T (S' ∪ R) hAin hζ s K₀ hζK₀ hK₀T hdeg
  have hnn : ∀ q : PrimeIdeal D.F, 0 ≤ Real.log (primeNorm q) := fun q =>
    Real.log_nonneg (le_trans (by norm_num) (primeNorm_two_le q))
  set sR := ∑ q ∈ R, Real.log (primeNorm q) with hsR
  have hsu : ∑ q ∈ S' ∪ R, Real.log (primeNorm q) ≤ sS + sR := by
    have h1 := Finset.sum_union_inter (s₁ := S') (s₂ := R)
      (f := fun q => Real.log (primeNorm q))
    have h2 : 0 ≤ ∑ q ∈ S' ∩ R, Real.log (primeNorm q) := Finset.sum_nonneg fun q _ => hnn q
    linarith
  have hsRnn : 0 ≤ sR := Finset.sum_nonneg fun q _ => hnn q
  have hsSnn : 0 ≤ sS := Finset.sum_nonneg fun q _ => hnn q
  have hXnn : 0 ≤ X := by
    apply Real.log_nonneg
    rw [absoluteDiscriminant_eq_natAbs]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr
      (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K₀))
  have hp1 : (1 : ℝ) ≤ D.p := by exact_mod_cast hp0
  have hann : 0 ≤ a := by
    rw [ha]
    have := Real.log_nonneg hp1
    positivity
  have hcnn : 0 ≤ c := by positivity
  have hfK : (0 : ℝ) ≤ Module.finrank D.F K₀ := Nat.cast_nonneg _
  have hpow : (D.p : ℝ) ^ s ≤ (D.p : ℝ) ^ r := pow_le_pow_right₀ hp1 hsr
  have hsr' : (s : ℝ) ≤ r := by exact_mod_cast hsr
  have hsp : (s : ℝ) * D.p ^ s ≤ r * D.p ^ r :=
    mul_le_mul hsr' hpow (by positivity) (by positivity)
  have t1 : (D.p : ℝ) ^ s * X ≤ D.p ^ r * X := mul_le_mul_of_nonneg_right hpow hXnn
  have hinner : a + c * ∑ q ∈ S' ∪ R, Real.log (primeNorm q) ≤ a + c * (sS + sR) :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hsu hcnn)
  have hinnn : 0 ≤ a + c * ∑ q ∈ S' ∪ R, Real.log (primeNorm q) :=
    add_nonneg hann (mul_nonneg hcnn (Finset.sum_nonneg fun q _ => hnn q))
  have t2 : (s : ℝ) * D.p ^ s * Module.finrank D.F K₀ *
      (a + c * ∑ q ∈ S' ∪ R, Real.log (primeNorm q)) ≤
        r * D.p ^ r * Module.finrank D.F K₀ * (a + c * (sS + sR)) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hsp hfK) hinner hinnn (by positivity)
  have hCge : (r : ℝ) * D.p ^ r * Module.finrank D.F K₀ * c ≤ C := by
    rw [hC]
    have : 0 ≤ (D.p : ℝ) ^ r * X := by positivity
    have : 0 ≤ (r : ℝ) * D.p ^ r * Module.finrank D.F K₀ * (a + c * sS) := by positivity
    nlinarith
  have t3 := mul_le_mul_of_nonneg_right hCge hsRnn
  have hlog' : Real.log (absoluteDiscriminant T) ≤ D.p ^ s * X +
      s * D.p ^ s * Module.finrank D.F K₀ *
        (a + c * ∑ q ∈ S' ∪ R, Real.log (primeNorm q)) := by
    rw [hX, ha, hc]
    exact hlog
  rw [mul_add, mul_one]
  have hCdef : C = D.p ^ r * X + r * D.p ^ r * Module.finrank D.F K₀ * (a + c * sS + c) := hC
  have h5 : 0 ≤ (r : ℝ) * D.p ^ r * Module.finrank D.F K₀ * c := by positivity
  linarith [hlog', t1, t2, t3, h5, hCdef]

end B0199.Moment.Arith
