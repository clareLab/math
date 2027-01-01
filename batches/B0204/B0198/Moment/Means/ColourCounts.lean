module

public import B0198.Moment.Means.ControlFamily
public import B0198.Moment.Means.CompositumDegree
public import B0198.Moment.Means.RayModulusNorm

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment B0198.Moment.Cube B0198.Sums NumberField
open B0198.RamifiedCharacters (Binary Extension)

variable {D : Datum}

theorem card_classGroupMod_congr {T T' : IntermediateField D.F D.L} (h : T = T') :
    Nat.card (ClassGroup (𝓞 T) ⧸ (powMonoidHom 2 : ClassGroup (𝓞 T) →* _).range) =
      Nat.card (ClassGroup (𝓞 T') ⧸ (powMonoidHom 2 : ClassGroup (𝓞 T') →* _).range) := by
  subst h
  rfl

theorem exists_classBound (hbig : Arith.IsEnlargedAll) (hsec : Local.SectionFamilies)
    (hpf : Arith.PrefixFieldBounds) (d : LowDatum D) {k : ℕ} (hk : 7 ≤ k) :
    ∃ J : ℕ, 0 < J ∧ ∀ (E : Set Gal(D.L/D.F)) (P : Fin k → PrimeIdeal D.F × PrimeIdeal D.F)
      (f : Gal(D.L/D.F) → PrefixRing D d.lattice k),
      (∀ i, (P i).1 ∉ enlargedSet D ∧ (P i).2 ∉ enlargedSet D) →
      PrefixProblem d E P (fun i => twistDifference d (P i).1 (P i).2) f →
      ∀ [NumberField (prefixField d (fun i => twistDifference d (P i).1 (P i).2) f)],
      Nat.card (ClassGroup (𝓞 (prefixField d (fun i => twistDifference d (P i).1 (P i).2) f)) ⧸
        (powMonoidHom 2 : ClassGroup (𝓞 (prefixField d
          (fun i => twistDifference d (P i).1 (P i).2) f)) →* _).range) ≤ J := by
  classical
  obtain ⟨J, -, hJ⟩ := hpf D d k hk
  refine ⟨J + 1, Nat.succ_pos J, fun E P f hP hf _ => ?_⟩
  have hadm : ∀ _ : Unit,
      (∀ i, (2 : 𝓞 D.F) ∉ (P i).1.asIdeal ∧ (2 : 𝓞 D.F) ∉ (P i).2.asIdeal ∧
        (P i).1 ∉ enlargedSet D ∧ (P i).2 ∉ enlargedSet D) ∧
      (∀ i, IsLocallyConstant (twistDifference d (P i).1 (P i).2) ∧
        ∀ g h, twistDifference d (P i).1 (P i).2 (g * h) =
          twistDifference d (P i).1 (P i).2 g + twistDifference d (P i).1 (P i).2 h) ∧
      (∀ i (q : PrimeIdeal D.F), q ∉ enlargedSet D → (∀ j, q ≠ (P j).1 ∧ q ≠ (P j).2) →
        ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F),
          twistDifference d (P i).1 (P i).2 g = 0) ∧
      PrefixProblem d E P (fun i => twistDifference d (P i).1 (P i).2) f := fun _ =>
    ⟨fun i => ⟨odd_of_not_mem_enlargedSet hbig (hP i).1, odd_of_not_mem_enlargedSet hbig (hP i).2,
      (hP i).1, (hP i).2⟩,
      fun i => ⟨isLocallyConstant_twistDifference hsec hbig d (hP i).1 (hP i).2,
        twistDifference_mul hsec hbig d (hP i).1 (hP i).2⟩,
      fun i q hq hqP g hg => twistDifference_inertia hsec hbig d (hP i).1 (hP i).2 hq
        (hqP i).1 (hqP i).2 hg, hf⟩
  let R : Finset (PrimeIdeal D.F) := Finset.univ.image (fun i => (P i).1) ∪
    Finset.univ.image (fun i => (P i).2)
  have hR : ∀ (_ : Unit) j, (P j).1 ∈ R ∧ (P j).2 ∈ R := fun _ j =>
    ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩
  have hRc : R.card ≤ 3 * k := by
    calc R.card ≤ (Finset.univ.image (fun i => (P i).1)).card +
          (Finset.univ.image (fun i => (P i).2)).card := Finset.card_union_le _ _
      _ ≤ k + k := Nat.add_le_add
          (Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin]))
          (Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin]))
      _ ≤ 3 * k := by omega
  have h := (hJ Unit (fun _ => E) (fun _ => P) (fun _ i => twistDifference d (P i).1 (P i).2)
    (fun _ => f) R (by simpa using Nat.one_le_two_pow) hadm hR hRc).2.1
  have e : (⨆ _ : Unit, prefixField d (fun i => twistDifference d (P i).1 (P i).2) f) =
      prefixField d (fun i => twistDifference d (P i).1 (P i).2) f := iSup_const
  calc _ = _ := (card_classGroupMod_congr e).symm
    _ ≤ J := h
    _ ≤ J + 1 := Nat.le_succ J

theorem absNorm_under_le (K : IntermediateField D.F D.L) [NumberField K] (p : PrimeIdeal D.F) :
    Ideal.absNorm ((primeAbove D.L p).under (𝓞 K)) ≤
      Ideal.absNorm p.asIdeal ^ Module.finrank D.F K := by
  have hl := primeBelow_liesOver K p
  have hle : p.asIdeal.map (algebraMap (𝓞 D.F) (𝓞 K)) ≤ (primeAbove D.L p).under (𝓞 K) := by
    rw [Ideal.map_le_iff_le_comap]
    exact le_of_eq hl.over
  have hd := Ideal.absNorm_dvd_absNorm_of_le hle
  rw [absNorm_map_ringOfIntegers] at hd
  have hpos : 0 < Ideal.absNorm p.asIdeal ^ Module.finrank D.F K := by
    refine pow_pos (Nat.pos_of_ne_zero fun h => p.ne_bot ?_) _
    exact Ideal.absNorm_eq_zero_iff.mp h
  exact Nat.le_of_dvd hpos hd

def oldColourBound (Ξ : Type) [AddCommGroup Ξ] (B f : ℕ) (p : PrimeIdeal D.F) : ℕ :=
  Nat.card Ξ ^ B * (Ideal.absNorm p.asIdeal ^ (B * (2 * B * f + 2))) ^ Nat.card (Ξ →+ ZMod 2)

theorem oldColourType_card (K : IntermediateField D.F D.L) [FiniteDimensional D.F K]
    [NumberField K] [IsGalois D.F K] (Ξ : Type) [AddCommGroup Ξ] [Finite Ξ] {B : ℕ}
    (hB : Module.finrank D.F K ≤ B) (p : PrimeIdeal D.F) :
    Finite (oldColourType K Ξ p) ∧
      Nat.card (oldColourType K Ξ p) ≤ oldColourBound Ξ B (Module.finrank ℚ D.F) p := by
  classical
  set w := (primeAbove D.L p).under (𝓞 K)
  set M := 2 * Module.finrank ℚ K + 2
  have hw : w ≠ ⊥ := under_primeAbove_ne_bot K p
  have hq : Nat.card (𝓞 K ⧸ w ^ M) = Ideal.absNorm w ^ M := card_quotient_pow w M
  have hq0 : Nat.card (𝓞 K ⧸ w ^ M) ≠ 0 := by
    rw [hq]
    exact pow_ne_zero _ fun h => hw (Ideal.absNorm_eq_zero_iff.mp h)
  have : Finite (𝓞 K ⧸ w ^ M) := Nat.finite_of_card_ne_zero hq0
  have : Finite (Ξ →+ ZMod 2) := Finite.of_injective _ DFunLike.coe_injective
  have : Finite Gal(K/D.F) := inferInstance
  have hfin : Finite (oldColourType K Ξ p) := by
    unfold oldColourType
    infer_instance
  refine ⟨hfin, ?_⟩
  have hGal : Nat.card Gal(K/D.F) = Module.finrank D.F K := by
    exact IsGalois.card_aut_eq_finrank D.F K
  have hM : Module.finrank ℚ K = Module.finrank D.F K * Module.finrank ℚ D.F := by
    rw [← Module.finrank_mul_finrank ℚ D.F K, mul_comm]
  have hΞ : 1 ≤ Nat.card Ξ := Nat.one_le_iff_ne_zero.mpr (Nat.card_ne_zero.mpr ⟨⟨0⟩, inferInstance⟩)
  have hp1 : 1 ≤ Ideal.absNorm p.asIdeal :=
    Nat.one_le_iff_ne_zero.mpr fun h => p.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  unfold oldColourType oldColourBound
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, hGal, hq]
  refine Nat.mul_le_mul (Nat.pow_le_pow_right hΞ hB) (Nat.pow_le_pow_left ?_ _)
  calc Ideal.absNorm w ^ M ≤ (Ideal.absNorm p.asIdeal ^ Module.finrank D.F K) ^ M :=
        Nat.pow_le_pow_left (absNorm_under_le K p) M
    _ = Ideal.absNorm p.asIdeal ^ (Module.finrank D.F K * M) := by rw [← pow_mul]
    _ ≤ Ideal.absNorm p.asIdeal ^ (B * (2 * B * Module.finrank ℚ D.F + 2)) := by
        refine Nat.pow_le_pow_right hp1 ?_
        have : M ≤ 2 * B * Module.finrank ℚ D.F + 2 := by
          simp only [M, hM]
          have := Nat.mul_le_mul_right (Module.finrank ℚ D.F) hB
          nlinarith
        exact Nat.mul_le_mul hB this

theorem card_prod_eight (A B C D' E F G H : Type) :
    Nat.card (A × B × C × D' × E × F × G × H) = Nat.card A * (Nat.card B * (Nat.card C *
      (Nat.card D' * (Nat.card E * (Nat.card F * (Nat.card G * Nat.card H)))))) := by
  simp only [Nat.card_prod]

theorem card_fun_pair (S A : Type) [Finite S] :
    Nat.card (S → A × A) = Nat.card A ^ (2 * Nat.card S) := by
  rw [Nat.card_fun, Nat.card_prod, pow_mul, sq]

theorem card_fun_quad (A : Type) (n : ℕ) :
    Nat.card (Fin n → (A × A) × (A × A)) = Nat.card A ^ (4 * n) := by
  rw [Nat.card_fun]
  simp only [Nat.card_prod, Nat.card_fin]
  rw [mul_comm 4,
    pow_mul]
  ring

theorem card_endpointColour_le (fr : CubeFrame D) (J : ℕ) (N : PrimeIdeal D.F → ℕ) :
    Finite (EndpointColour fr J N) ∧ Nat.card (EndpointColour fr J N) ≤
      J * Nat.card (UnramifiedCharacters D.L (enlargedSet D)) *
        Nat.card (Extension (PrefixRing D fr.d.lattice fr.k)) ^
          (1 + (separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F))).card +
            2 * Fintype.card (InfinitePlace D.F) + 2 * fr.inactive.card + 4 * fr.k) *
        ∏ p ∈ enlargedSet D, N p := by
  classical
  have : Finite (Residue D fr.d.lattice 1) := residue_finite (lowLattice_isStable fr.d)
  have : Finite (PrefixRing D fr.d.lattice fr.k) := Pi.finite
  have : Finite (Extension (PrefixRing D fr.d.lattice fr.k)) := inferInstance
  have : Finite (UnramifiedCharacters D.L (enlargedSet D)) := finite_unramifiedCharacters D.L _
  have hdec : ∀ v : InfinitePlace D.F, Finite (decomposition D.L (.inr v)) ∧
      Nat.card (decomposition D.L (.inr v)) ≤ 2 := fun v => finite_decomposition_infinite v
  have : ∀ v : InfinitePlace D.F, Finite (decomposition D.L (.inr v)) := fun v => (hdec v).1
  have : Finite ((v : InfinitePlace D.F) → decomposition D.L (.inr v) →
      Extension (PrefixRing D fr.d.lattice fr.k)) := Pi.finite
  have : Finite ((p : {p // p ∈ enlargedSet D}) → Fin (N p.1)) := Pi.finite
  have hfin : Finite (EndpointColour fr J N) := by
    unfold EndpointColour
    infer_instance
  refine ⟨hfin, ?_⟩
  have hX : 1 ≤ Nat.card (Extension (PrefixRing D fr.d.lattice fr.k)) :=
    Nat.one_le_iff_ne_zero.mpr (Nat.card_ne_zero.mpr ⟨⟨0⟩, inferInstance⟩)
  have hinf : Nat.card ((v : InfinitePlace D.F) → decomposition D.L (.inr v) →
      Extension (PrefixRing D fr.d.lattice fr.k)) ≤
        Nat.card (Extension (PrefixRing D fr.d.lattice fr.k)) ^
          (2 * Fintype.card (InfinitePlace D.F)) := by
    rw [Nat.card_pi, pow_mul, ← Finset.card_univ (α := InfinitePlace D.F)]
    refine Finset.prod_le_pow_card Finset.univ
      (fun v : InfinitePlace D.F => Nat.card (decomposition D.L (.inr v) →
        Extension (PrefixRing D fr.d.lattice fr.k)))
      (Nat.card (Extension (PrefixRing D fr.d.lattice fr.k)) ^ 2) fun v _ => ?_
    rw [Nat.card_fun]
    exact Nat.pow_le_pow_right hX (hdec v).2
  have hold : Nat.card ((p : {p // p ∈ enlargedSet D}) → Fin (N p.1)) =
      ∏ p ∈ enlargedSet D, N p := by
    rw [Nat.card_pi]
    simp only [Nat.card_fin]
    exact Finset.prod_coe_sort (enlargedSet D) N
  have hsig : Nat.card ({g // g ∈ separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F))} →
      Extension (PrefixRing D fr.d.lattice fr.k)) =
        Nat.card (Extension (PrefixRing D fr.d.lattice fr.k)) ^
          (separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F))).card := by
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := {g // g ∈ _}), Fintype.card_coe]
  have hina : Nat.card ({q // q ∈ fr.inactive} → Extension (PrefixRing D fr.d.lattice fr.k) ×
      Extension (PrefixRing D fr.d.lattice fr.k)) =
        Nat.card (Extension (PrefixRing D fr.d.lattice fr.k)) ^ (2 * fr.inactive.card) := by
    rw [card_fun_pair, Nat.card_eq_fintype_card (α := {q // q ∈ _}), Fintype.card_coe]
  unfold EndpointColour
  rw [card_prod_eight, Nat.card_fin, hsig, hold, hina, card_fun_quad]
  generalize Nat.card (Extension (PrefixRing D fr.d.lattice fr.k)) = X at hinf ⊢
  set Nθ := Nat.card (UnramifiedCharacters D.L (enlargedSet D))
  set Po := ∏ p ∈ enlargedSet D, N p
  set s := (separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F))).card
  set c := Fintype.card (InfinitePlace D.F)
  have e : X ^ (1 + s + 2 * c + 2 * fr.inactive.card + 4 * fr.k) =
      X * X ^ s * X ^ (2 * c) * X ^ (2 * fr.inactive.card) * X ^ (4 * fr.k) := by
    rw [pow_add, pow_add, pow_add, pow_add, pow_one]
  rw [e]
  calc J * (Nθ * (X * (X ^ s * (Po * (Nat.card ((v : InfinitePlace D.F) →
          decomposition D.L (.inr v) → Extension (PrefixRing D fr.d.lattice fr.k)) *
          (X ^ (2 * fr.inactive.card) * X ^ (4 * fr.k)))))))
        ≤ J * (Nθ * (X * (X ^ s * (Po * (X ^ (2 * c) *
          (X ^ (2 * fr.inactive.card) * X ^ (4 * fr.k))))))) := by gcongr
    _ = J * Nθ * (X * X ^ s * X ^ (2 * c) * X ^ (2 * fr.inactive.card) * X ^ (4 * fr.k)) * Po := by
        ring

theorem exists_controlFamily_bounded (hsec : Local.SectionFamilies) (hbig : Arith.IsEnlargedAll)
    (htame : Local.TameGeneratorVanishing) (hpre : PrefixCocycleOfLiftsFixed)
    (hpf : Arith.PrefixFieldBounds) (fr : CubeFrame D) (spec : Specification fr) (hk : 7 ≤ fr.k)
    (hfirst : fr.IsFirstEligible spec.column) (hlifts : spec.lifts ≠ []) {J : ℕ} (hJ0 : 0 < J)
    (hJ : ∀ (E : Set Gal(D.L/D.F)) (P : Fin fr.k → PrimeIdeal D.F × PrimeIdeal D.F)
      (f : Gal(D.L/D.F) → PrefixRing D fr.d.lattice fr.k),
      (∀ i, (P i).1 ∉ enlargedSet D ∧ (P i).2 ∉ enlargedSet D) →
      PrefixProblem fr.d E P (fun i => twistDifference fr.d (P i).1 (P i).2) f →
      ∀ [NumberField (prefixField fr.d (fun i => twistDifference fr.d (P i).1 (P i).2) f)],
      Nat.card (ClassGroup (𝓞 (prefixField fr.d (fun i => twistDifference fr.d (P i).1 (P i).2)
        f)) ⧸ (powMonoidHom 2 : ClassGroup (𝓞 (prefixField fr.d
          (fun i => twistDifference fr.d (P i).1 (P i).2) f)) →* _).range) ≤ J) :
    let N : PrimeIdeal D.F → ℕ := oldColourBound (Extension (PrefixRing D fr.d.lattice fr.k))
      (2 ^ (fr.k + 2 ^ fr.k * D.n) * Module.finrank D.F (residualField D fr.d.lattice))
      (Module.finrank ℚ D.F)
    ∃ (Zf : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisA.carrier → Gal(D.L/D.F) →
        Extension (PrefixRing D fr.d.lattice fr.k))
      (c : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisA.carrier → EndpointColour fr J N)
      (d : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisB.carrier → EndpointColour fr J N),
      IsControlFamily fr spec c d Zf ∧
        ∀ x y, HasReferenceSections fr (fr.halfResidue spec.column.2.2.2.1) J x y (Zf x y) := by
  intro N
  have : Finite (Residue D fr.d.lattice 1) := residue_finite (lowLattice_isStable fr.d)
  have hN0 : ∀ p, 0 < N p := fun p => by
    have hX : 0 < Nat.card (Extension (PrefixRing D fr.d.lattice fr.k)) :=
      Nat.pos_of_ne_zero (Nat.card_ne_zero.mpr ⟨⟨0⟩, inferInstance⟩)
    have hp : 0 < Ideal.absNorm p.asIdeal :=
      Nat.pos_of_ne_zero fun h => p.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
    exact Nat.mul_pos (pow_pos hX _) (pow_pos (pow_pos hp _) _)
  refine exists_controlFamily hsec hbig htame hpre fr spec hk hfirst hlifts hJ0 hN0
    (fun P f hP hf => hJ _ P f hP hf) (fun P f hP hf _ p _ => ?_)
  have hη : ∀ i g h, twistDifference fr.d (P i).1 (P i).2 (g * h) =
      twistDifference fr.d (P i).1 (P i).2 g + twistDifference fr.d (P i).1 (P i).2 h :=
    fun i => twistDifference_mul hsec hbig fr.d (hP i).1 (hP i).2
  have hηl : ∀ i, IsLocallyConstant (twistDifference fr.d (P i).1 (P i).2) :=
    fun i => isLocallyConstant_twistDifference hsec hbig fr.d (hP i).1 (hP i).2
  have : FiniteDimensional D.F
      (prefixField fr.d (fun i => twistDifference fr.d (P i).1 (P i).2) f) :=
    finiteDimensional_prefixField fr.d _ hη hηl f hf.2.1 hf.1
  have : IsGalois D.F (prefixField fr.d (fun i => twistDifference fr.d (P i).1 (P i).2) f) :=
    isGalois_prefixField fr.d _ hη hηl f hf.2.1 hf.1
  exact oldColourType_card _ _ (finrank_prefixField_le hbig hsec hpf fr.d hk _ P f hP hf) p

end B0198.Moment.Means
