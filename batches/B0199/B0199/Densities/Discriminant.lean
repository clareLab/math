module

public import B0199.Densities.Fields
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.RingTheory.Coprime.Lemmas

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField IsDedekindDomain

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F] {L : Type} [Field L]
  [Algebra F L]

theorem primeAbove_isPrime_liesOver [IsAlgClosure F L] (q : PrimeIdeal F) :
    (primeAbove L q).IsPrime ∧ (primeAbove L q).LiesOver q.asIdeal := by
  obtain ⟨Q, hQ⟩ := (inferInstance : Nonempty (q.asIdeal.primesOver (𝓞 L)))
  exact Classical.epsilon_spec (p := fun P : Ideal (𝓞 L) => P.IsPrime ∧ P.LiesOver q.asIdeal)
    ⟨Q, hQ⟩

section Ramified

variable (B : IntermediateField F L)

theorem inertia_restrict_mem [Normal F B] (q : PrimeIdeal F) (g : Gal(L/F))
    (hg : g ∈ (primeAbove L q).inertia Gal(L/F)) :
    AlgEquiv.restrictNormalHom B g ∈ ((primeAbove L q).under (𝓞 B)).inertia Gal(B/F) := by
  rw [Ideal.mem_inertia] at hg ⊢
  intro x
  rw [Ideal.under, Ideal.mem_comap, map_sub]
  have h := hg (algebraMap (𝓞 B) (𝓞 L) x)
  convert h using 2
  apply RingOfIntegers.ext
  change algebraMap B L (AlgEquiv.restrictNormalHom B g (x : B)) = g (algebraMap B L (x : B))
  exact AlgEquiv.restrictNormal_commutes g B x

variable [NumberField B] [IsGalois F B]

theorem ncard_mul_ramificationIdxIn_mul (q : PrimeIdeal F) :
    (q.asIdeal.primesOver (𝓞 B)).ncard *
      (q.asIdeal.ramificationIdxIn (𝓞 B) * q.asIdeal.inertiaDegIn (𝓞 B)) =
        Module.finrank F B := by
  rw [Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn q.asIdeal (𝓞 B) Gal(B/F),
    IsGalois.card_aut_eq_finrank]

theorem ramificationIdxIn_eq_of_inertia [IsAlgClosure F L] (hB : Module.finrank F B = p)
    (q : PrimeIdeal F) (g : Gal(L/F)) (hg : g ∈ (primeAbove L q).inertia Gal(L/F))
    (hgB : g ∉ B.fixingSubgroup) :
    q.asIdeal.ramificationIdxIn (𝓞 B) = p ∧ q.asIdeal.inertiaDegIn (𝓞 B) = 1 := by
  obtain ⟨hP, hPq⟩ := primeAbove_isPrime_liesOver (L := L) q
  have hPB : ((primeAbove L q).under (𝓞 B)).LiesOver q.asIdeal :=
    Ideal.LiesOver.tower_bot (primeAbove L q) _ q.asIdeal
  have hσ := inertia_restrict_mem B q g hg
  have hσ1 : AlgEquiv.restrictNormalHom B g ≠ 1 := by
    intro h
    apply hgB
    rw [← B.restrictNormalHom_ker]
    exact h
  have hcard := Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(B/F)) q.asIdeal
    ((primeAbove L q).under (𝓞 B))
  have h2 : 2 ≤ Nat.card (((primeAbove L q).under (𝓞 B)).inertia Gal(B/F)) := by
    have hne : (⟨_, hσ⟩ : ((primeAbove L q).under (𝓞 B)).inertia Gal(B/F)) ≠ 1 := by
      intro h
      exact hσ1 (congrArg Subtype.val h)
    exact (Finite.one_lt_card_iff_nontrivial.mpr ⟨⟨_, 1, hne⟩⟩)
  have hfund := ncard_mul_ramificationIdxIn_mul B q
  rw [hB] at hfund
  have he2 : 2 ≤ q.asIdeal.ramificationIdxIn (𝓞 B) := hcard ▸ h2
  have hdvd : q.asIdeal.ramificationIdxIn (𝓞 B) ∣ p :=
    Dvd.intro_left ((q.asIdeal.primesOver (𝓞 B)).ncard * q.asIdeal.inertiaDegIn (𝓞 B))
      (by rw [← hfund]; ring)
  have hep : q.asIdeal.ramificationIdxIn (𝓞 B) = p :=
    ((Nat.dvd_prime (Fact.out : p.Prime)).mp hdvd).resolve_left (by omega)
  refine ⟨hep, ?_⟩
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  rw [hep] at hfund
  have h1 : (q.asIdeal.primesOver (𝓞 B)).ncard * q.asIdeal.inertiaDegIn (𝓞 B) * p = 1 * p := by
    calc _ = (q.asIdeal.primesOver (𝓞 B)).ncard * (p * q.asIdeal.inertiaDegIn (𝓞 B)) := by ring
      _ = 1 * p := by rw [hfund, one_mul]
  exact (mul_eq_one.mp (Nat.eq_of_mul_eq_mul_right hp0 h1)).2

theorem pow_dvd_differentIdeal_of_inertia [IsAlgClosure F L] (hB : Module.finrank F B = p)
    (q : PrimeIdeal F) (g : Gal(L/F)) (hg : g ∈ (primeAbove L q).inertia Gal(L/F))
    (hgB : g ∉ B.fixingSubgroup) :
    ((primeAbove L q).under (𝓞 B)) ^ (p - 1) ∣ differentIdeal (𝓞 F) (𝓞 B) ∧
      Ideal.absNorm ((primeAbove L q).under (𝓞 B)) = Ideal.absNorm q.asIdeal := by
  obtain ⟨hP, hPq⟩ := primeAbove_isPrime_liesOver (L := L) q
  have hPB : ((primeAbove L q).under (𝓞 B)).LiesOver q.asIdeal :=
    Ideal.LiesOver.tower_bot (primeAbove L q) _ q.asIdeal
  obtain ⟨he, hf⟩ := ramificationIdxIn_eq_of_inertia B hB q g hg hgB
  have he' := Ideal.ramificationIdxIn_eq_ramificationIdx q.asIdeal
    ((primeAbove L q).under (𝓞 B)) Gal(B/F)
  have hf' := Ideal.inertiaDegIn_eq_inertiaDeg q.asIdeal ((primeAbove L q).under (𝓞 B)) Gal(B/F)
  refine ⟨?_, ?_⟩
  · have hle := Ideal.le_pow_ramificationIdx' (p := q.asIdeal)
      (P := (primeAbove L q).under (𝓞 B))
    rw [Ideal.ramificationIdx'_eq_ramificationIdx q.asIdeal _ q.ne_bot, ← he', he] at hle
    exact pow_sub_one_dvd_differentIdeal (𝓞 F) _ p q.ne_bot (Ideal.dvd_iff_le.mpr hle)
  · rw [← Ideal.absNorm_pow_inertiaDeg q.asIdeal ((primeAbove L q).under (𝓞 B)), ← hf', hf,
      pow_one]

end Ramified
theorem absoluteDiscriminant_eq_natAbs (K : Type) [Field K] [NumberField K] :
    absoluteDiscriminant K = ((discr K).natAbs : ℝ) := by
  simp [absoluteDiscriminant]

theorem two_le_absNorm (q : PrimeIdeal F) : 2 ≤ Ideal.absNorm q.asIdeal := by
  have h1 : Ideal.absNorm q.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]
    exact q.isPrime.ne_top
  have h0 : Ideal.absNorm q.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact q.ne_bot
  omega

theorem supportNorm_bound [IsAlgClosure F L] (χ : PChar p F L) (hχ : χ.1 ≠ 1)
    (S : Finset (PrimeIdeal F)) :
    (supportSet p L S χ).Finite ∧
      absoluteDiscriminant F ^ p * supportNorm p L S χ ^ (p - 1) ≤ discAbs L (fieldOf p L χ) := by
  classical
  have hfd : FiniteDimensional F (fieldOf p L χ) := finiteDimensional_fieldOf χ
  have : IsGalois F (fieldOf p L χ) := isGalois_fieldOf χ
  let : NumberField (fieldOf p L χ) := NumberField.of_module_finite F (fieldOf p L χ)
  have hB : Module.finrank F (fieldOf p L χ) = p := finrank_fieldOf χ hχ
  have hp1 : 1 ≤ p - 1 := by have := (Fact.out : p.Prime).two_le; omega
  have hq : ∀ q ∈ supportSet p L S χ,
      ((primeAbove L q).under (𝓞 (fieldOf p L χ))) ^ (p - 1) ∣
        differentIdeal (𝓞 F) (𝓞 (fieldOf p L χ)) ∧
      Ideal.absNorm ((primeAbove L q).under (𝓞 (fieldOf p L χ))) = Ideal.absNorm q.asIdeal := by
    intro q hqs
    obtain ⟨g, hg, hgχ⟩ := hqs.2
    exact pow_dvd_differentIdeal_of_inertia _ hB q g hg (by rw [fixingSubgroup_fieldOf]; exact hgχ)
  have hD0 : Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 (fieldOf p L χ))) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact differentIdeal_ne_bot
  have hprime : ∀ q : PrimeIdeal F,
      ((primeAbove L q).under (𝓞 (fieldOf p L χ))).IsMaximal ∧
        ((primeAbove L q).under (𝓞 (fieldOf p L χ))).LiesOver q.asIdeal := by
    intro q
    obtain ⟨hP, hPq⟩ := primeAbove_isPrime_liesOver (L := L) q
    have hlies : ((primeAbove L q).under (𝓞 (fieldOf p L χ))).LiesOver q.asIdeal :=
      Ideal.LiesOver.tower_bot (primeAbove L q) _ q.asIdeal
    refine ⟨Ideal.IsPrime.isMaximal inferInstance ?_, hlies⟩
    exact Ideal.ne_bot_of_liesOver_of_ne_bot q.ne_bot _
  have hprod : ∀ T : Finset (PrimeIdeal F), (T : Set (PrimeIdeal F)) ⊆ supportSet p L S χ →
      ∏ q ∈ T, Ideal.absNorm q.asIdeal ^ (p - 1) ∣
        Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 (fieldOf p L χ))) := by
    intro T hT
    have hdvd : ∏ q ∈ T, ((primeAbove L q).under (𝓞 (fieldOf p L χ))) ^ (p - 1) ∣
        differentIdeal (𝓞 F) (𝓞 (fieldOf p L χ)) := by
      refine Finset.prod_dvd_of_coprime ?_ fun q hqT => (hq q (hT hqT)).1
      intro q _ q' _ hne
      refine IsCoprime.pow ?_
      rw [Ideal.isCoprime_iff_sup_eq]
      refine Ideal.IsMaximal.coprime_of_ne (hprime q).1 (hprime q').1 fun h => hne ?_
      have h1 := (hprime q).2.over
      have h2 := (hprime q').2.over
      exact HeightOneSpectrum.ext (h1.trans ((congrArg (Ideal.under (𝓞 F)) h).trans h2.symm))
    have := Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdvd)
    rw [map_prod] at this
    refine (dvd_of_eq (Finset.prod_congr rfl fun q hqT => ?_)).trans this
    rw [map_pow, (hq q (hT hqT)).2]
  have hfin : (supportSet p L S χ).Finite := by
    by_contra hinf
    obtain ⟨T, hT, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf
      (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 (fieldOf p L χ))) + 1)
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hD0) (hprod T hT)
    have h2 : 2 ^ T.card ≤ ∏ q ∈ T, Ideal.absNorm q.asIdeal ^ (p - 1) := by
      refine Finset.pow_card_le_prod _ _ _ fun q _ => ?_
      calc 2 ≤ Ideal.absNorm q.asIdeal := two_le_absNorm q
        _ ≤ Ideal.absNorm q.asIdeal ^ (p - 1) :=
          Nat.le_self_pow (by omega) _
    have h3 := Nat.lt_two_pow_self (n := T.card)
    omega
  refine ⟨hfin, ?_⟩
  have hsupp : supportNorm p L S χ = ∏ q ∈ hfin.toFinset, primeNorm q := by
    unfold supportNorm
    exact finprod_mem_eq_finite_toFinset_prod _ hfin
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hD0) (hprod hfin.toFinset (by simp))
  have hdisc : discAbs L (fieldOf p L χ) = absoluteDiscriminant (fieldOf p L χ) := by
    unfold discAbs
    rw [dite_eq_left_of_eq_true (eq_true hfd)]
  rw [hdisc, absoluteDiscriminant_eq_natAbs, absoluteDiscriminant_eq_natAbs,
    natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) (fieldOf p L χ)
      (𝓞 (fieldOf p L χ)), hB, hsupp, ← Finset.prod_pow]
  push_cast
  rw [mul_comm ((Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 (fieldOf p L χ))) : ℝ))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have : ∏ q ∈ hfin.toFinset, primeNorm q ^ (p - 1) =
      ((∏ q ∈ hfin.toFinset, Ideal.absNorm q.asIdeal ^ (p - 1) : ℕ) : ℝ) := by
    push_cast
    rfl
  rw [this]
  exact_mod_cast hle

end B0199.Cyclic
