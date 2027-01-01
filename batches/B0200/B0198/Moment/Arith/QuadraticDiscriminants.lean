module

public import B0198.Arithmetic.Defs
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

@[expose] public section

namespace B0198.Moment.Arith

open B0198.Arithmetic NumberField Polynomial
open scoped Classical

variable {E E' : Type*} [Field E] [NumberField E] [Field E'] [NumberField E'] [Algebra E E']

theorem natDegree_minpoly_of_finrank_two (h2 : Module.finrank E E' = 2) {z : E'}
    (hz : ∀ y : E, algebraMap E E' y ≠ z) : (minpoly E z).natDegree = 2 := by
  have hle : (minpoly E z).natDegree ≤ 2 := by
    have h := minpoly.natDegree_le (A := E) z
    rwa [h2] at h
  have hpos : 0 < (minpoly E z).natDegree :=
    minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral z)
  have hne : (minpoly E z).natDegree ≠ 1 := by
    intro h
    obtain ⟨y, hy⟩ := minpoly.natDegree_eq_one_iff.mp h
    exact hz y hy
  omega

theorem adjoin_eq_top_of_finrank_two (h2 : Module.finrank E E' = 2) {z : E'}
    (hz : ∀ y : E, algebraMap E E' y ≠ z) : Algebra.adjoin E {z} = ⊤ := by
  have hi : IsIntegral E z := Algebra.IsIntegral.isIntegral z
  have htop : IntermediateField.adjoin E {z} = ⊤ := by
    apply IntermediateField.eq_of_le_of_finrank_eq le_top
    rw [IntermediateField.adjoin.finrank hi, IntermediateField.finrank_top',
      natDegree_minpoly_of_finrank_two h2 hz, h2]
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hi.isAlgebraic, htop,
    IntermediateField.top_toSubalgebra]

theorem exists_sq_eq_algebraMap (h2 : Module.finrank E E' = 2) :
    ∃ (w : E') (a : 𝓞 E), a ≠ 0 ∧ algebraMap (𝓞 E) E' a = w ^ 2 ∧
      ∀ y : E, algebraMap E E' y ≠ w := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element E E'
  have hαE : ∀ y : E, algebraMap E E' y ≠ α := by
    intro y hy
    have hbot : IntermediateField.adjoin E {α} = ⊥ :=
      IntermediateField.adjoin_simple_eq_bot_iff.mpr (hy ▸ IntermediateField.algebraMap_mem _ y)
    rw [hbot] at hα
    have := IntermediateField.bot_eq_top_iff_finrank_eq_one.mp hα
    omega
  have hdeg := natDegree_minpoly_of_finrank_two h2 hαE
  have hmon : (minpoly E α).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral α)
  have hroot : aeval α (minpoly E α) = 0 := minpoly.aeval E α
  rw [aeval_eq_sum_range, hdeg] at hroot
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at hroot
  have hc2 : (minpoly E α).coeff 2 = 1 := by
    rw [← hdeg]
    exact hmon.leadingCoeff
  rw [hc2, one_smul, Algebra.smul_def, Algebra.smul_def, mul_one] at hroot
  set β := (minpoly E α).coeff 1
  set γ := (minpoly E α).coeff 0
  have hu2 : (2 * α + algebraMap E E' β) ^ 2 = algebraMap E E' (β ^ 2 - 4 * γ) := by
    rw [map_sub, map_mul, map_pow, map_ofNat]
    linear_combination 4 * hroot
  have huE : ∀ y : E, algebraMap E E' y ≠ 2 * α + algebraMap E E' β := by
    intro y hy
    apply hαE ((y - β) / 2)
    rw [map_div₀, map_sub, hy, map_ofNat, div_eq_iff two_ne_zero]
    ring
  obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (𝓞 E) (β ^ 2 - 4 * γ)
  have hy0 : algebraMap (𝓞 E) E y ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 E) E)]
    exact nonZeroDivisors.ne_zero hy
  have he0 : β ^ 2 - 4 * γ ≠ 0 := by
    intro h
    rw [h, map_zero, sq_eq_zero_iff] at hu2
    exact huE 0 (by rw [map_zero, hu2])
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_div] at hxy
    exact he0 hxy.symm
  refine ⟨algebraMap (𝓞 E) E' y * (2 * α + algebraMap E E' β), x * y,
    mul_ne_zero hx0 (nonZeroDivisors.ne_zero hy), ?_, ?_⟩
  · have hxy' : algebraMap (𝓞 E) E x = (β ^ 2 - 4 * γ) * algebraMap (𝓞 E) E y := by
      rw [← hxy, div_mul_cancel₀ _ hy0]
    rw [mul_pow, hu2, IsScalarTower.algebraMap_apply (𝓞 E) E E' (x * y),
      IsScalarTower.algebraMap_apply (𝓞 E) E E' y, ← map_pow, ← map_mul,
      map_mul (algebraMap (𝓞 E) E), hxy']
    congr 1
    ring
  · intro z hz
    apply huE (z / algebraMap (𝓞 E) E y)
    rw [map_div₀, hz, ← IsScalarTower.algebraMap_apply (𝓞 E) E E']
    have : algebraMap (𝓞 E) E' y ≠ 0 := by
      rw [IsScalarTower.algebraMap_apply (𝓞 E) E E']
      exact (_root_.map_ne_zero _).mpr hy0
    exact mul_div_cancel_left₀ _ this

theorem minpoly_eq_of_sq (h2 : Module.finrank E E' = 2) (x : 𝓞 E') (c : 𝓞 E)
    (hc : algebraMap (𝓞 E) (𝓞 E') c = x ^ 2)
    (hx : ∀ y : E, algebraMap E E' y ≠ algebraMap (𝓞 E') E' x) :
    minpoly (𝓞 E) x = X ^ 2 - C c := by
  have hint : IsIntegral (𝓞 E) x := Algebra.IsIntegral.isIntegral x
  have hmon : (X ^ 2 - C c : (𝓞 E)[X]).Monic := monic_X_pow_sub_C c two_ne_zero
  have hroot : aeval x (X ^ 2 - C c : (𝓞 E)[X]) = 0 := by
    rw [map_sub, aeval_X_pow, aeval_C, hc, sub_self]
  have hdvd := minpoly.isIntegrallyClosed_dvd hint hroot
  have hdeg : (minpoly (𝓞 E) x).natDegree = 2 := by
    have h := minpoly.isIntegrallyClosed_eq_field_fractions E E' hint
    rw [← (minpoly.monic hint).natDegree_map (algebraMap (𝓞 E) E), ← h]
    exact natDegree_minpoly_of_finrank_two h2 hx
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hmon hdvd ?_).symm
  rw [hdeg, natDegree_X_pow_sub_C]

theorem two_mul_mem_differentIdeal (h2 : Module.finrank E E' = 2) (x : 𝓞 E') (c : 𝓞 E)
    (hc : algebraMap (𝓞 E) (𝓞 E') c = x ^ 2)
    (hx : ∀ y : E, algebraMap E E' y ≠ algebraMap (𝓞 E') E' x) :
    2 * x ∈ differentIdeal (𝓞 E) (𝓞 E') := by
  have hadj : Algebra.adjoin E {algebraMap (𝓞 E') E' x} = ⊤ :=
    adjoin_eq_top_of_finrank_two h2 hx
  have h := aeval_derivative_mem_differentIdeal (𝓞 E) E E' x hadj
  rw [minpoly_eq_of_sq h2 x c hc hx] at h
  rw [show (2 : 𝓞 E') * x = algebraMap (𝓞 E) (𝓞 E') 2 * x by rw [map_ofNat]]
  simpa [one_add_one_eq_two] using h

theorem span_intNorm_two_mul (h2 : Module.finrank E E' = 2) (x : 𝓞 E') (c : 𝓞 E)
    (hc : algebraMap (𝓞 E) (𝓞 E') c = x ^ 2) :
    Ideal.span {Algebra.intNorm (𝓞 E) (𝓞 E') (2 * x)} = Ideal.span {4 * c} := by
  have key : (2 * x) ^ 2 = algebraMap (𝓞 E) (𝓞 E') (4 * c) := by
    rw [map_mul, map_ofNat, hc, mul_pow]
    norm_num
  have hsq : Algebra.intNorm (𝓞 E) (𝓞 E') (2 * x) ^ 2 = (4 * c) ^ 2 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 E) E
    rw [map_pow, Algebra.algebraMap_intNorm (L := E'), ← map_pow, ← map_pow, key,
      ← IsScalarTower.algebraMap_apply (𝓞 E) (𝓞 E') E', IsScalarTower.algebraMap_apply (𝓞 E) E E',
      Algebra.norm_algebraMap, h2, map_pow]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · rw [h]
  · rw [h, Ideal.span_singleton_neg]

theorem absNorm_span_four : Ideal.absNorm (Ideal.span {(4 : 𝓞 E)}) = 4 ^ Module.finrank ℚ E := by
  rw [Ideal.absNorm_span_singleton]
  have h : (4 : 𝓞 E) = algebraMap ℤ (𝓞 E) 4 := by simp
  rw [h, Algebra.norm_algebraMap, RingOfIntegers.rank, Int.natAbs_pow]
  rfl

omit [NumberField E'] in
theorem exists_sq_emultiplicity (w : E') (a : 𝓞 E)
    (hw : algebraMap (𝓞 E) E' a = w ^ 2) (hwE : ∀ y : E, algebraMap E E' y ≠ w) (ha : a ≠ 0)
    (P : Ideal (𝓞 E)) [P.IsPrime] (hP : P ≠ ⊥) :
    ∃ (x : 𝓞 E') (c : 𝓞 E), algebraMap (𝓞 E) (𝓞 E') c = x ^ 2 ∧
      (∀ y : E, algebraMap E E' y ≠ algebraMap (𝓞 E') E' x) ∧
      emultiplicity P (Ideal.span {c}) = ((multiplicity P (Ideal.span {a}) % 2 : ℕ) : ℕ∞) := by
  have hPp : Prime P := Ideal.prime_of_isPrime hP inferInstance
  set v := multiplicity P (Ideal.span {a}) with hv
  set t := v / 2 with ht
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
  have hdiv : π ^ (2 * t) ∣ s ^ 2 * a := by
    rw [← Ideal.span_singleton_dvd_span_singleton_iff_dvd, ← Ideal.span_singleton_pow,
      ← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_pow, hB, mul_pow,
      mul_comm (P ^ (2 * t))]
    apply mul_dvd_mul
    · rw [pow_mul']
      exact pow_dvd_pow_of_dvd (Ideal.dvd_span_singleton.mpr hsB) 2
    · exact (pow_dvd_pow P (by omega : 2 * t ≤ v)).trans (pow_multiplicity_dvd P _)
  obtain ⟨c, hc⟩ := hdiv
  have hinj := FaithfulSMul.algebraMap_injective (𝓞 E) E'
  have hπ' : algebraMap (𝓞 E) E' π ≠ 0 := (map_ne_zero_iff _ hinj).mpr hπ0
  have hs' : algebraMap (𝓞 E) E' s ≠ 0 := (map_ne_zero_iff _ hinj).mpr hs0
  set x' := algebraMap (𝓞 E) E' s * w / algebraMap (𝓞 E) E' π ^ t with hx'
  have hc' : algebraMap (𝓞 E) E' s ^ 2 * algebraMap (𝓞 E) E' a =
      algebraMap (𝓞 E) E' π ^ (2 * t) * algebraMap (𝓞 E) E' c := by
    rw [← map_pow, ← map_pow, ← map_mul, ← map_mul, hc]
  have hx2 : x' ^ 2 = algebraMap (𝓞 E) E' c := by
    rw [hx', div_pow, mul_pow, ← hw, hc', ← pow_mul, mul_comm t 2,
      mul_div_cancel_left₀ _ (pow_ne_zero _ hπ')]
  have hint : IsIntegral ℤ x' := by
    refine IsIntegral.of_pow two_pos ?_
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
    have h : Ideal.span {s} ^ 2 * Ideal.span {a} =
        Ideal.span {π} ^ (2 * t) * Ideal.span {c} := by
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
    have hvm : v = 2 * t + m := by exact_mod_cast h'
    exact_mod_cast (by omega : m = v % 2)

theorem absNorm_differentIdeal_quadratic_le (h2 : Module.finrank E E' = 2) (A : Ideal (𝓞 E))
    (hA : A ≠ ⊥)
    (hodd : ∀ (w : E') (a : 𝓞 E), a ≠ 0 → algebraMap (𝓞 E) E' a = w ^ 2 →
      (∀ y : E, algebraMap E E' y ≠ w) →
      ∀ P : PrimeIdeal E, ¬ 2 ∣ multiplicity P.asIdeal (Ideal.span {a}) → A ≤ P.asIdeal) :
    Ideal.absNorm (differentIdeal (𝓞 E) (𝓞 E')) ≤ 4 ^ Module.finrank ℚ E * Ideal.absNorm A := by
  obtain ⟨w, a, ha, hw, hwE⟩ := exists_sq_eq_algebraMap h2
  set D := Ideal.relNorm (𝓞 E) (differentIdeal (𝓞 E) (𝓞 E')) with hDdef
  have hD : D ≠ ⊥ := by
    rw [Ne, Ideal.relNorm_eq_bot_iff]
    exact differentIdeal_ne_bot
  have hdvd : D ∣ Ideal.span {(4 : 𝓞 E)} * A := by
    rw [UniqueFactorizationMonoid.dvd_iff_emultiplicity_le (by simpa using hD)]
    intro P hP
    have : P.IsPrime := Ideal.isPrime_of_prime hP
    have hP0 : P ≠ ⊥ := hP.ne_zero
    obtain ⟨x, c, hc, hxE, hmult⟩ := exists_sq_emultiplicity w a hw hwE ha P hP0
    have h1 : D ∣ Ideal.span {4 * c} := by
      rw [← span_intNorm_two_mul h2 x c hc, ← Ideal.relNorm_singleton]
      exact map_dvd _ (Ideal.dvd_span_singleton.mpr (two_mul_mem_differentIdeal h2 x c hc hxE))
    calc emultiplicity P D ≤ emultiplicity P (Ideal.span {4 * c}) :=
          emultiplicity_le_emultiplicity_of_dvd_right h1
      _ = emultiplicity P (Ideal.span {(4 : 𝓞 E)}) + emultiplicity P (Ideal.span {c}) := by
          rw [← Ideal.span_singleton_mul_span_singleton, emultiplicity_mul hP]
      _ ≤ emultiplicity P (Ideal.span {(4 : 𝓞 E)}) + emultiplicity P A := by
          refine add_le_add le_rfl ?_
          rw [hmult]
          rcases Nat.mod_two_eq_zero_or_one (multiplicity P (Ideal.span {a})) with h | h
          · rw [h]
            simp
          · rw [h]
            have hle := hodd w a ha hw hwE ⟨P, this, hP0⟩
              (by show ¬ 2 ∣ multiplicity P (Ideal.span {a}); omega)
            exact le_emultiplicity_of_pow_dvd (by rw [pow_one]; exact Ideal.dvd_iff_le.mpr hle)
      _ = emultiplicity P (Ideal.span {(4 : 𝓞 E)} * A) := (emultiplicity_mul hP).symm
  have hn := Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdvd)
  rw [hDdef, Ideal.absNorm_relNorm (𝓞 E), map_mul, absNorm_span_four] at hn
  refine Nat.le_of_dvd (Nat.mul_pos (by positivity) (Nat.pos_of_ne_zero ?_)) hn
  exact fun h => hA (Ideal.absNorm_eq_zero_iff.mp h)

theorem natAbs_discr_quadratic_le (h2 : Module.finrank E E' = 2) (A : Ideal (𝓞 E))
    (hA : A ≠ ⊥)
    (hodd : ∀ (w : E') (a : 𝓞 E), a ≠ 0 → algebraMap (𝓞 E) E' a = w ^ 2 →
      (∀ y : E, algebraMap E E' y ≠ w) →
      ∀ P : PrimeIdeal E, ¬ 2 ∣ multiplicity P.asIdeal (Ideal.span {a}) → A ≤ P.asIdeal) :
    (discr E').natAbs ≤ 4 ^ Module.finrank ℚ E * Ideal.absNorm A * (discr E).natAbs ^ 2 := by
  rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow E (𝓞 E) E' (𝓞 E'), h2]
  exact Nat.mul_le_mul_right _ (absNorm_differentIdeal_quadratic_le h2 A hA hodd)

end B0198.Moment.Arith
