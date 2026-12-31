module

public import B0198.Moment.Means.RowDistinct
public import B0198.Moment.Means.RayModulusNorm
public import B0198.RamifiedCharacters.Arithmetic.UnramifiedCohomologyBound

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment B0198.Moment.Cube NumberField

section Norms

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

variable (E) in
def primesAbove (B : Finset (PrimeIdeal F)) : Finset (PrimeIdeal E) :=
  (B0198.RamifiedCharacters.finite_primes_above (E := E) B).toFinset

theorem mem_primesAbove {B : Finset (PrimeIdeal F)} {P : PrimeIdeal E} :
    P ∈ primesAbove E B ↔ ∃ p ∈ B, P.asIdeal.LiesOver p.asIdeal := by
  unfold primesAbove
  rw [Set.Finite.mem_toFinset]
  rfl

def primeUnder (P : PrimeIdeal E) : PrimeIdeal F :=
  ⟨P.asIdeal.under (𝓞 F), inferInstance, Ideal.IsIntegral.under_ne_bot _ P.ne_bot⟩

theorem liesOver_primeUnder (P : PrimeIdeal E) :
    P.asIdeal.LiesOver (primeUnder (F := F) P).asIdeal := ⟨rfl⟩

theorem eq_primeUnder {P : PrimeIdeal E} {p : PrimeIdeal F} (h : P.asIdeal.LiesOver p.asIdeal) :
    p = primeUnder P :=
  IsDedekindDomain.HeightOneSpectrum.ext h.over

theorem primeUnder_mem_of_not_mem {B : Finset (PrimeIdeal F)} {P : PrimeIdeal E}
    (hP : P ∉ primesAbove E B) : primeUnder P ∉ B :=
  fun h => hP (mem_primesAbove.mpr ⟨_, h, liesOver_primeUnder P⟩)

theorem two_mem_primeUnder {P : PrimeIdeal E} (h : (2 : 𝓞 E) ∈ P.asIdeal) :
    (2 : 𝓞 F) ∈ (primeUnder (F := F) P).asIdeal := by
  change (2 : 𝓞 F) ∈ P.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E))
  rw [Ideal.mem_comap, map_ofNat]
  exact h

open scoped Classical in
theorem rayModulus_norm_le_primesAbove (B : Finset (PrimeIdeal F)) (Z : Finset (PrimeIdeal E))
    (hZ : ∀ P ∈ Z, ∃ p₀ ∈ B, P.asIdeal.LiesOver p₀.asIdeal) :
    (Ideal.absNorm (rayModulus Z) : ℝ) ≤
      ((Ideal.absNorm (Ideal.span {(2 : 𝓞 F)}) : ℝ) ^ 2 * ∏ p ∈ B, primeNorm p) ^
        Module.finrank F E := by
  set n := Module.finrank F E
  obtain ⟨I₀, hI₀def⟩ : ∃ I : Ideal (𝓞 F), I = ∏ p₀ ∈ B, p₀.asIdeal := ⟨_, rfl⟩
  have hI₀ : I₀ ≠ ⊥ := by
    rw [hI₀def]
    exact Finset.prod_ne_zero_iff.mpr fun p₀ _ => p₀.ne_bot
  have h2 : Ideal.span {(2 : 𝓞 F)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact two_ne_zero
  have hmap2 : (Ideal.span {(2 : 𝓞 F)}).map (algebraMap (𝓞 F) (𝓞 E)) =
      Ideal.span {(2 : 𝓞 E)} := by
    rw [Ideal.map_span, Set.image_singleton, map_ofNat]
  have hne : ∀ I : Ideal (𝓞 F), I ≠ ⊥ → I.map (algebraMap (𝓞 F) (𝓞 E)) ≠ ⊥ := by
    intro I hI h0
    have h := absNorm_map_ringOfIntegers (T := E) I
    rw [h0, Ideal.absNorm_bot] at h
    exact hI (Ideal.absNorm_eq_zero_iff.mp (pow_eq_zero_iff'.mp h.symm).1)
  have hA : ∏ P ∈ Z, P.asIdeal ^ (ord P (Units.mk0 2 (by simp))).toNat ∣
      (Ideal.span {(2 : 𝓞 F)}).map (algebraMap (𝓞 F) (𝓞 E)) := by
    rw [hmap2]
    exact prod_dvd_of_le Z _ _ fun P _ => pow_ord_two_dvd P
  have hB : ∏ P ∈ Z, P.asIdeal ^ 1 ∣ I₀.map (algebraMap (𝓞 F) (𝓞 E)) := by
    refine prod_dvd_of_le Z (fun _ => 1) _ fun P hP => ?_
    rw [pow_one, Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap]
    obtain ⟨p₀, hp₀, hl⟩ := hZ P hP
    have hc : P.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = p₀.asIdeal := hl.over.symm
    rw [hc, hI₀def]
    exact Ideal.prod_le_inf.trans (Finset.inf_le hp₀)
  simp only [pow_one] at hB
  have hnA := absNorm_le_of_dvd hA (hne _ h2)
  have hnB := absNorm_le_of_dvd hB (hne _ hI₀)
  rw [absNorm_map_ringOfIntegers] at hnA hnB
  have hI₀n : (Ideal.absNorm I₀ : ℝ) = ∏ p ∈ B, primeNorm p := by
    rw [hI₀def]
    simp only [map_prod, Nat.cast_prod, primeNorm]
  rw [rayModulus_eq, map_mul, map_pow, Nat.cast_mul, Nat.cast_pow]
  calc (Ideal.absNorm (∏ P ∈ Z, P.asIdeal ^ (ord P (Units.mk0 2 (by simp))).toNat) : ℝ) ^ 2 *
        (Ideal.absNorm (∏ P ∈ Z, P.asIdeal) : ℝ)
      ≤ ((Ideal.absNorm (Ideal.span {(2 : 𝓞 F)}) ^ n : ℕ) : ℝ) ^ 2 *
          ((Ideal.absNorm I₀ ^ n : ℕ) : ℝ) := by
        gcongr
    _ = _ := by
        rw [Nat.cast_pow, Nat.cast_pow, hI₀n]
        ring

end Norms

variable {D : Datum}

theorem isAlgClosure_intermediateField (K : IntermediateField D.F D.L) : IsAlgClosure K D.L :=
  ⟨IsAlgClosure.isAlgClosed D.F, Algebra.IsAlgebraic.tower_top (K := D.F) K⟩

theorem numberField_intermediateField (K : IntermediateField D.F D.L) [FiniteDimensional D.F K] :
    NumberField K :=
  NumberField.of_module_finite D.F K

theorem dyadic_mem_primesAbove (hbig : Arith.IsEnlargedAll) (K : IntermediateField D.F D.L)
    [NumberField K] {B : Finset (PrimeIdeal D.F)} (hB : enlargedSet D ⊆ B) (P : PrimeIdeal K)
    (h2 : (2 : 𝓞 K) ∈ P.asIdeal) : P ∈ primesAbove K B :=
  mem_primesAbove.mpr ⟨primeUnder P, hB ((hbig D).1 (D.dyadic _ (two_mem_primeUnder h2))),
    liesOver_primeUnder P⟩

theorem rowCharacter_unramified (hsec : Local.SectionFamilies) (hbig : Arith.IsEnlargedAll)
    (fr : CubeFrame D) {ι : Type*} [Fintype ι]
    {P : ι → Fin fr.k → PrimeIdeal D.F × PrimeIdeal D.F} {E : ι → Set Gal(D.L/D.F)}
    {f : ι → Gal(D.L/D.F) → PrefixRing D fr.d.lattice fr.k}
    (hf : ∀ ν, PrefixProblem fr.d (E ν) (P ν)
      (fun i => twistDifference fr.d (P ν i).1 (P ν i).2) (f ν))
    (hP : ∀ ν i, (P ν i).1 ∉ enlargedSet D ∧ (P ν i).2 ∉ enlargedSet D)
    [NumberField (prefixCompositum fr P f)]
    {s : Residue D fr.d.lattice 1} {e₀ : ι → PrimeIdeal D.F} {e : PrimeIdeal D.F}
    {Y : ι → Gal(D.L/D.F) →
      B0198.RamifiedCharacters.Extension (PrefixRing D fr.d.lattice fr.k)}
    {θ : ι → Gal(D.L/D.F) → ZMod 2}
    (hY : ∀ ν, IsEndpointSection fr s (P ν) (f ν) (e₀ ν) e (θ ν) (Y ν))
    (t : Residue D fr.d.lattice 1) {B : Finset (PrimeIdeal D.F)} (hBS : enlargedSet D ⊆ B)
    (hBP : ∀ ν i, (P ν i).1 ∈ B ∧ (P ν i).2 ∈ B) (hB0 : ∀ ν, e₀ ν ∈ B) (hBe : e ∈ B)
    (p : PrimeIdeal (prefixCompositum fr P f)) (hp : p ∉ primesAbove _ B)
    (Q : Ideal (𝓞 D.L)) (hQ : Q.IsPrime) (hl : Q.LiesOver p.asIdeal)
    {g : Gal(D.L/prefixCompositum fr P f)} (hg : g ∈ Q.inertia Gal(D.L/prefixCompositum fr P f)) :
    rowCharacter fr Y
      (fun ν => extensionAction fr.d (fun i => twistDifference fr.d (P ν i).1 (P ν i).2) (f ν))
      (fun ν => (hY ν).2.1) (prefixCompositum fr P f)
      (extensionAction_compositum hsec hbig fr hf hP) t g = 1 := by
  have hq := primeUnder_mem_of_not_mem (F := D.F) hp
  have hl' : Q.LiesOver (primeUnder (F := D.F) p).asIdeal := by
    have := liesOver_primeUnder (F := D.F) p
    exact Ideal.LiesOver.trans Q p.asIdeal _
  refine rowCharacter_compositum_inertia hsec hbig fr hf hP hY t (fun h => hq (hBS h))
    (fun ν i => ⟨fun h => hq (h ▸ (hBP ν i).1), fun h => hq (h ▸ (hBP ν i).2)⟩)
    (fun ν h => hq (h ▸ hB0 ν)) (fun h => hq (h ▸ hBe)) Q hQ hl' hg

end B0198.Moment.Means
