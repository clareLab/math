module

public import B0199.Moment.Arith.PrefixStructure
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
public import Mathlib.RingTheory.Ideal.Norm.RelNorm

@[expose] public section

noncomputable section

namespace B0199.Moment.Arith

open B0198.Arithmetic NumberField Polynomial
open scoped Classical

variable {p : ℕ} [Fact p.Prime]
variable {E E' : Type*} [Field E] [NumberField E] [Field E'] [NumberField E'] [Algebra E E']

theorem natDegree_minpoly_of_finrank_prime (hp : Module.finrank E E' = p) {z : E'}
    (hz : ∀ y : E, algebraMap E E' y ≠ z) : (minpoly E z).natDegree = p := by
  have hi : IsIntegral E z := Algebra.IsIntegral.isIntegral z
  have hdvd : (minpoly E z).natDegree ∣ p := by
    rw [← IntermediateField.adjoin.finrank hi, ← hp]
    exact ⟨_, (Module.finrank_mul_finrank E (IntermediateField.adjoin E {z}) E').symm⟩
  rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp hdvd with h | h
  · obtain ⟨y, hy⟩ := minpoly.natDegree_eq_one_iff.mp h
    exact absurd hy (hz y)
  · exact h

theorem adjoin_eq_top_of_finrank_prime (hp : Module.finrank E E' = p) {z : E'}
    (hz : ∀ y : E, algebraMap E E' y ≠ z) : Algebra.adjoin E {z} = ⊤ := by
  have hi : IsIntegral E z := Algebra.IsIntegral.isIntegral z
  have htop : IntermediateField.adjoin E {z} = ⊤ := by
    apply IntermediateField.eq_of_le_of_finrank_eq le_top
    rw [IntermediateField.adjoin.finrank hi, IntermediateField.finrank_top',
      natDegree_minpoly_of_finrank_prime hp hz, hp]
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hi.isAlgebraic, htop,
    IntermediateField.top_toSubalgebra]

theorem minpoly_eq_of_pow (hp : Module.finrank E E' = p) (x : 𝓞 E') (c : 𝓞 E)
    (hc : algebraMap (𝓞 E) (𝓞 E') c = x ^ p)
    (hx : ∀ y : E, algebraMap E E' y ≠ algebraMap (𝓞 E') E' x) :
    minpoly (𝓞 E) x = X ^ p - C c := by
  have hint : IsIntegral (𝓞 E) x := Algebra.IsIntegral.isIntegral x
  have hmon : (X ^ p - C c : (𝓞 E)[X]).Monic :=
    monic_X_pow_sub_C c (Fact.out : p.Prime).ne_zero
  have hroot : aeval x (X ^ p - C c : (𝓞 E)[X]) = 0 := by
    rw [map_sub, aeval_X_pow, aeval_C, hc, sub_self]
  have hdvd := minpoly.isIntegrallyClosed_dvd hint hroot
  have hdeg : (minpoly (𝓞 E) x).natDegree = p := by
    have h := minpoly.isIntegrallyClosed_eq_field_fractions E E' hint
    rw [← (minpoly.monic hint).natDegree_map (algebraMap (𝓞 E) E), ← h]
    exact natDegree_minpoly_of_finrank_prime hp hx
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hmon hdvd ?_).symm
  rw [hdeg, natDegree_X_pow_sub_C]

theorem p_mul_pow_mem_differentIdeal (hp : Module.finrank E E' = p) (x : 𝓞 E') (c : 𝓞 E)
    (hc : algebraMap (𝓞 E) (𝓞 E') c = x ^ p)
    (hx : ∀ y : E, algebraMap E E' y ≠ algebraMap (𝓞 E') E' x) :
    (p : 𝓞 E') * x ^ (p - 1) ∈ differentIdeal (𝓞 E) (𝓞 E') := by
  have hadj : Algebra.adjoin E {algebraMap (𝓞 E') E' x} = ⊤ :=
    adjoin_eq_top_of_finrank_prime hp hx
  have h := aeval_derivative_mem_differentIdeal (𝓞 E) E E' x hadj
  rw [minpoly_eq_of_pow hp x c hc hx, derivative_sub, derivative_C, sub_zero, derivative_X_pow,
    map_mul, aeval_C, aeval_X_pow, map_natCast] at h
  exact h

omit [NumberField E'] in
theorem exists_pow_emultiplicity (w : E') (a : 𝓞 E)
    (hw : algebraMap (𝓞 E) E' a = w ^ p) (hwE : ∀ y : E, algebraMap E E' y ≠ w) (ha : a ≠ 0)
    (P : Ideal (𝓞 E)) [P.IsPrime] (hP : P ≠ ⊥) :
    ∃ (x : 𝓞 E') (c : 𝓞 E), algebraMap (𝓞 E) (𝓞 E') c = x ^ p ∧
      (∀ y : E, algebraMap E E' y ≠ algebraMap (𝓞 E') E' x) ∧
      emultiplicity P (Ideal.span {c}) = ((multiplicity P (Ideal.span {a}) % p : ℕ) : ℕ∞) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hPp : Prime P := Ideal.prime_of_isPrime hP inferInstance
  set v := multiplicity P (Ideal.span {a}) with hv
  set t := v / p with ht
  obtain ⟨π, hπP, hπP2⟩ : ∃ π, π ∈ P ∧ π ∉ P ^ 2 := by
    obtain ⟨π, h1, h2⟩ := IsConcreteLE.exists_of_lt (Ideal.pow_succ_lt_pow hP 1)
    exact ⟨π, by simpa using h1, h2⟩
  have hπ0 : π ≠ 0 := fun h => hπP2 (h ▸ zero_mem _)
  obtain ⟨B, hB⟩ := Ideal.dvd_span_singleton.mpr hπP
  have hBP : ¬ P ∣ B := by
    rintro ⟨D, rfl⟩
    apply hπP2
    rw [← Ideal.dvd_span_singleton, hB, sq]
    exact mul_dvd_mul_left P (dvd_mul_right P D)
  obtain ⟨s, hsB, hsP⟩ : ∃ s, s ∈ B ^ t ∧ s ∉ P := by
    by_contra! h
    exact hBP (Ideal.dvd_iff_le.mpr (Ideal.IsPrime.le_of_pow_le fun z hz => h z hz))
  have hs0 : s ≠ 0 := fun h => hsP (h ▸ zero_mem _)
  have hdiv : π ^ (p * t) ∣ s ^ p * a := by
    rw [← Ideal.span_singleton_dvd_span_singleton_iff_dvd, ← Ideal.span_singleton_pow,
      ← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_pow, hB, mul_pow,
      mul_comm (P ^ (p * t))]
    apply mul_dvd_mul
    · rw [pow_mul']
      exact pow_dvd_pow_of_dvd (Ideal.dvd_span_singleton.mpr hsB) p
    · exact (pow_dvd_pow P (Nat.mul_div_le v p)).trans (pow_multiplicity_dvd P _)
  obtain ⟨c, hc⟩ := hdiv
  have hinj := FaithfulSMul.algebraMap_injective (𝓞 E) E'
  have hπ' : algebraMap (𝓞 E) E' π ≠ 0 := (map_ne_zero_iff _ hinj).mpr hπ0
  have hs' : algebraMap (𝓞 E) E' s ≠ 0 := (map_ne_zero_iff _ hinj).mpr hs0
  set x' := algebraMap (𝓞 E) E' s * w / algebraMap (𝓞 E) E' π ^ t with hx'
  have hc' : algebraMap (𝓞 E) E' s ^ p * algebraMap (𝓞 E) E' a =
      algebraMap (𝓞 E) E' π ^ (p * t) * algebraMap (𝓞 E) E' c := by
    rw [← map_pow, ← map_pow, ← map_mul, ← map_mul, hc]
  have hx2 : x' ^ p = algebraMap (𝓞 E) E' c := by
    rw [hx', div_pow, mul_pow, ← hw, hc', ← pow_mul, mul_comm t p,
      mul_div_cancel_left₀ _ (pow_ne_zero _ hπ')]
  have hint : IsIntegral ℤ x' := by
    refine IsIntegral.of_pow hp0 ?_
    rw [hx2, IsScalarTower.algebraMap_apply (𝓞 E) (𝓞 E') E']
    exact RingOfIntegers.isIntegral_coe _
  set x : 𝓞 E' := IsIntegralClosure.mk' (𝓞 E') x' hint with hxdef
  have hxx : algebraMap (𝓞 E') E' x = x' := IsIntegralClosure.algebraMap_mk' _ _ _
  refine ⟨x, c, ?_, ?_, ?_⟩
  · apply FaithfulSMul.algebraMap_injective (𝓞 E') E'
    rw [← IsScalarTower.algebraMap_apply (𝓞 E) (𝓞 E') E', map_pow, hxx, hx2]
  · intro y hy
    rw [hxx] at hy
    apply hwE (y * algebraMap (𝓞 E) E π ^ t / algebraMap (𝓞 E) E s)
    rw [map_div₀, map_mul, map_pow, hy, ← IsScalarTower.algebraMap_apply (𝓞 E) E E',
      ← IsScalarTower.algebraMap_apply (𝓞 E) E E', hx', div_mul_cancel₀ _ (pow_ne_zero _ hπ'),
      mul_div_cancel_left₀ _ hs']
  · have hav : emultiplicity P (Ideal.span {a}) = (v : ℕ∞) :=
      (FiniteMultiplicity.of_prime_left hPp (by simpa using ha)).emultiplicity_eq_multiplicity
    have hsv : emultiplicity P (Ideal.span {s}) = 0 :=
      emultiplicity_eq_zero.mpr fun h => hsP (Ideal.dvd_span_singleton.mp h)
    have hπv : emultiplicity P (Ideal.span {π}) = 1 := by
      have := (emultiplicity_eq_coe (a := P) (b := Ideal.span {π}) (n := 1)).mpr
        ⟨by rw [pow_one]; exact Ideal.dvd_span_singleton.mpr hπP,
          fun h => hπP2 (Ideal.dvd_span_singleton.mp h)⟩
      simpa using this
    have h : Ideal.span {s} ^ p * Ideal.span {a} =
        Ideal.span {π} ^ (p * t) * Ideal.span {c} := by
      rw [Ideal.span_singleton_pow, Ideal.span_singleton_pow,
        Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton, hc]
    have h' := congrArg (emultiplicity P) h
    rw [emultiplicity_mul hPp, emultiplicity_mul hPp, emultiplicity_pow hPp,
      emultiplicity_pow hPp, hsv, hπv, hav] at h'
    simp only [mul_zero, zero_add, mul_one] at h'
    have hne : emultiplicity P (Ideal.span {c}) ≠ ⊤ := by
      intro htop
      rw [htop] at h'
      simp at h'
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
    rw [← hm] at h' ⊢
    have hvm : v = p * t + m := by exact_mod_cast h'
    have h2 : p * t + v % p = v := by rw [ht, add_comm]; exact Nat.mod_add_div v p
    exact_mod_cast (Nat.add_left_cancel (hvm.symm.trans h2.symm) : m = v % p)

omit [Fact p.Prime] in
theorem absNorm_span_natCast_pow :
    Ideal.absNorm (Ideal.span {(p : 𝓞 E) ^ p}) = p ^ (p * Module.finrank ℚ E) := by
  rw [Ideal.absNorm_span_singleton]
  have h : (p : 𝓞 E) ^ p = algebraMap ℤ (𝓞 E) ((p : ℤ) ^ p) := by simp
  rw [h, Algebra.norm_algebraMap, RingOfIntegers.rank, Int.natAbs_pow, Int.natAbs_pow,
    Int.natAbs_natCast, ← pow_mul]

theorem absNorm_differentIdeal_kummer_le (hp : Module.finrank E E' = p) (w : E') (a : 𝓞 E)
    (ha : a ≠ 0) (hw : algebraMap (𝓞 E) E' a = w ^ p) (hwE : ∀ y : E, algebraMap E E' y ≠ w)
    (A : Ideal (𝓞 E)) (hA : A ≠ ⊥)
    (hram : ∀ P : PrimeIdeal E, ¬ p ∣ multiplicity P.asIdeal (Ideal.span {a}) →
      A ≤ P.asIdeal) :
    Ideal.absNorm (differentIdeal (𝓞 E) (𝓞 E')) ≤
      p ^ (p * Module.finrank ℚ E) * Ideal.absNorm A ^ ((p - 1) ^ 2) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  set D := Ideal.relNorm (𝓞 E) (differentIdeal (𝓞 E) (𝓞 E')) with hDdef
  have hD : D ≠ ⊥ := by
    rw [Ne, Ideal.relNorm_eq_bot_iff]
    exact differentIdeal_ne_bot
  have hrank : Module.finrank (𝓞 E) (𝓞 E') = p := by
    rw [← IsFractionRing.finrank_eq (𝓞 E) E (𝓞 E') E', hp]
  have hdvd : D ∣ Ideal.span {(p : 𝓞 E) ^ p} * A ^ ((p - 1) ^ 2) := by
    rw [UniqueFactorizationMonoid.dvd_iff_emultiplicity_le (by simpa using hD)]
    intro P hP
    have : P.IsPrime := Ideal.isPrime_of_prime hP
    have hP0 : P ≠ ⊥ := hP.ne_zero
    obtain ⟨x, c, hc, hxE, hmult⟩ := exists_pow_emultiplicity w a hw hwE ha P hP0
    have hmem := p_mul_pow_mem_differentIdeal hp x c hc hxE
    have hy : ((p : 𝓞 E') * x ^ (p - 1)) ^ p =
        algebraMap (𝓞 E) (𝓞 E') ((p : 𝓞 E) ^ p * c ^ (p - 1)) := by
      rw [map_mul, map_pow, map_pow, map_natCast, hc, mul_pow, ← pow_mul, ← pow_mul]
      ring
    have h1 : D ^ p ∣ Ideal.span {(p : 𝓞 E) ^ p * c ^ (p - 1)} ^ p := by
      have h2 : differentIdeal (𝓞 E) (𝓞 E') ^ p ∣
          (Ideal.span {(p : 𝓞 E) ^ p * c ^ (p - 1)}).map (algebraMap (𝓞 E) (𝓞 E')) := by
        rw [Ideal.map_span, Set.image_singleton, ← hy, ← Ideal.span_singleton_pow]
        exact pow_dvd_pow_of_dvd (Ideal.dvd_span_singleton.mpr hmem) p
      have h3 := map_dvd (Ideal.relNorm (𝓞 E)) h2
      rwa [map_pow, Ideal.relNorm_algebraMap, hrank] at h3
    have h4 : D ∣ Ideal.span {(p : 𝓞 E) ^ p} * Ideal.span {c} ^ (p - 1) := by
      rw [Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton]
      exact (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd hp0.ne').mp h1
    have key : ((p - 1 : ℕ) : ℕ∞) * emultiplicity P (Ideal.span {c}) ≤
        emultiplicity P (A ^ ((p - 1) ^ 2)) := by
      rw [hmult, emultiplicity_pow hP]
      by_cases h0 : multiplicity P (Ideal.span {a}) % p = 0
      · rw [h0]
        simp
      · have hle := hram ⟨P, this, hP0⟩ fun hd => h0 (Nat.mod_eq_zero_of_dvd hd)
        have hA1 : 1 ≤ emultiplicity P A :=
          le_emultiplicity_of_pow_dvd (by rw [pow_one]; exact Ideal.dvd_iff_le.mpr hle)
        calc ((p - 1 : ℕ) : ℕ∞) * ((multiplicity P (Ideal.span {a}) % p : ℕ) : ℕ∞)
            = (((p - 1) * (multiplicity P (Ideal.span {a}) % p) : ℕ) : ℕ∞) := by push_cast; rfl
          _ ≤ (((p - 1) ^ 2 : ℕ) : ℕ∞) := by
              have hm : multiplicity P (Ideal.span {a}) % p ≤ p - 1 :=
                Nat.le_sub_one_of_lt (Nat.mod_lt _ hp0)
              have h5 : (p - 1) * (multiplicity P (Ideal.span {a}) % p) ≤ (p - 1) ^ 2 := by
                rw [sq]
                exact Nat.mul_le_mul_left _ hm
              exact_mod_cast h5
          _ ≤ (((p - 1) ^ 2 : ℕ) : ℕ∞) * emultiplicity P A :=
              le_mul_of_one_le_right (zero_le) hA1
    calc emultiplicity P D
        ≤ emultiplicity P (Ideal.span {(p : 𝓞 E) ^ p} * Ideal.span {c} ^ (p - 1)) :=
          emultiplicity_le_emultiplicity_of_dvd_right h4
      _ = emultiplicity P (Ideal.span {(p : 𝓞 E) ^ p}) +
            ((p - 1 : ℕ) : ℕ∞) * emultiplicity P (Ideal.span {c}) := by
          rw [emultiplicity_mul hP, emultiplicity_pow hP]
      _ ≤ emultiplicity P (Ideal.span {(p : 𝓞 E) ^ p}) + emultiplicity P (A ^ ((p - 1) ^ 2)) :=
          add_le_add le_rfl key
      _ = emultiplicity P (Ideal.span {(p : 𝓞 E) ^ p} * A ^ ((p - 1) ^ 2)) :=
          (emultiplicity_mul hP).symm
  have hn := Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdvd)
  rw [hDdef, Ideal.absNorm_relNorm (𝓞 E), map_mul, map_pow, absNorm_span_natCast_pow] at hn
  refine Nat.le_of_dvd (Nat.mul_pos (by positivity) (pow_pos (Nat.pos_of_ne_zero ?_) _)) hn
  exact fun h => hA (Ideal.absNorm_eq_zero_iff.mp h)

theorem natAbs_discr_kummer_le (hp : Module.finrank E E' = p) (w : E') (a : 𝓞 E)
    (ha : a ≠ 0) (hw : algebraMap (𝓞 E) E' a = w ^ p) (hwE : ∀ y : E, algebraMap E E' y ≠ w)
    (A : Ideal (𝓞 E)) (hA : A ≠ ⊥)
    (hram : ∀ P : PrimeIdeal E, ¬ p ∣ multiplicity P.asIdeal (Ideal.span {a}) →
      A ≤ P.asIdeal) :
    (discr E').natAbs ≤
      p ^ (p * Module.finrank ℚ E) * Ideal.absNorm A ^ ((p - 1) ^ 2) * (discr E).natAbs ^ p := by
  rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow E (𝓞 E) E' (𝓞 E'), hp]
  exact Nat.mul_le_mul_right _ (absNorm_differentIdeal_kummer_le hp w a ha hw hwE A hA hram)

end B0199.Moment.Arith
