module

public import B0198.Arithmetic.UnramifiedNorm

public section

namespace B0198.Arithmetic

open NumberField IsDedekindDomain HeightOneSpectrum WithZero
open scoped WithZero

theorem isSquare_of_norm_sub_lt {k : Type*} [NormedField k] [IsUltrametricDist k]
    [ProperSpace k] {a x y : k} (ht : ‖(2 : k)‖ = 1)
    (h : ‖x ^ 2 - a * y ^ 2‖ < ‖x ^ 2‖) : IsSquare a := by
  have hx := norm_pos_iff.mp ((norm_nonneg _).trans_lt h)
  have hy : y ≠ 0 := by
    intro he
    simp [he] at h
  have hs : IsSquare (a * y ^ 2 / x ^ 2) := by
    apply isSquare_of_norm_sub_one
    rw [div_sub_one hx, norm_div, norm_sub_rev, norm_pow (2 : k), ht, one_pow]
    exact (div_lt_one (norm_pos_iff.mpr hx)).mpr h
  obtain ⟨z, hz⟩ := hs
  rw [div_eq_iff hx] at hz
  refine ⟨z * x / y, ?_⟩
  field_simp
  linear_combination hz

variable {K : Type*} [Field K] [NumberField K] (p : PrimeIdeal K)

theorem norm_valuation_square (ht : Valued.v (2 : p.adicCompletion K) = 1)
    {a b d : p.adicCompletion K} (ha : ¬ IsSquare a) (hd : Valued.v a = Valued.v (d ^ 2))
    (h : quadraticNorm a b) : ∃ z : p.adicCompletion K, Valued.v b = Valued.v (z ^ 2) := by
  let := properSpace_adicCompletion p
  let v : Valuation (p.adicCompletion K) ℤᵐ⁰ := Valued.v
  obtain ⟨x, y, rfl⟩ := h
  rcases lt_or_ge (v (x ^ 2)) (v (a * y ^ 2)) with hl | hl
  · refine ⟨d * y, (v.map_sub_eq_of_lt_right hl).trans ?_⟩
    rw [mul_pow, map_mul v, map_mul v, hd]
  refine ⟨x, le_antisymm ((v.map_sub _ _).trans (max_le le_rfl hl)) ?_⟩
  by_contra! h
  have hn : ‖(2 : p.adicCompletion K)‖ = 1 :=
    le_antisymm (Valued.toNormedField.norm_le_one_iff.mpr ht.le)
      (Valued.toNormedField.one_le_norm_iff.mpr ht.ge)
  exact ha (isSquare_of_norm_sub_lt hn (Valued.toNormedField.norm_lt_iff.mpr h))

theorem even_ord_iff (a : Kˣ) :
    Even (ord p a) ↔ ∃ z : p.adicCompletion K,
      Valued.v (localUnit p a).val = Valued.v (z ^ 2) := by
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨z, hz⟩ := exists_localOrd p n
    refine ⟨z.val, ?_⟩
    change adicCompletion.valuation K p (localUnit p a).val =
      adicCompletion.valuation K p (z.val ^ 2)
    rw [localUnit_valuation, sq, map_mul, localOrd_exp, hz, ← exp_add, hn, neg_add]
  · rintro ⟨z, hz⟩
    have hz' : z ≠ 0 := by
      intro he
      rw [he, zero_pow (by decide : 2 ≠ 0), map_zero] at hz
      exact (map_ne_zero (adicCompletion.valuation K p)).mpr (localUnit p a).ne_zero hz
    let u := Units.mk0 z hz'
    change adicCompletion.valuation K p (localUnit p a).val =
      adicCompletion.valuation K p (u.val ^ 2) at hz
    rw [localUnit_valuation, sq, map_mul, localOrd_exp, ← exp_add, ← neg_add,
      exp_inj, neg_inj] at hz
    exact ⟨localOrd p u, hz⟩

theorem quadraticNorm_of_even (ht : Valued.v (2 : p.adicCompletion K) = 1)
    {a b : (p.adicCompletion K)ˣ}
    {d e : p.adicCompletion K} (hd : Valued.v a.val = Valued.v (d ^ 2))
    (he : Valued.v b.val = Valued.v (e ^ 2)) : quadraticNorm a.val b.val := by
  have h (x : (p.adicCompletion K)ˣ) (z : p.adicCompletion K)
      (hz : Valued.v x.val = Valued.v (z ^ 2)) :
      z ≠ 0 ∧ Valued.v (x.val / z ^ 2) = 1 := by
    have hn := (map_ne_zero (adicCompletion.valuation K p)).mpr x.ne_zero
    change Valued.v x.val ≠ 0 at hn
    rw [hz] at hn
    exact ⟨fun h => hn (by rw [h, zero_pow (by decide : 2 ≠ 0), map_zero]),
      by rw [map_div₀, hz, div_self hn]⟩
  obtain ⟨hd', hu⟩ := h a d hd
  obtain ⟨he', hv⟩ := h b e he
  obtain ⟨x, y, hxy⟩ := quadraticNorm_of_valuation_one p ht hu hv
  refine ⟨x * e, y * e / d, ?_⟩
  rw [div_eq_iff (pow_ne_zero _ he')] at hxy
  rw [hxy]
  field_simp

theorem unramifiedNormCriterion : Statements.UnramifiedNormCriterion := by
  intro K _ _ p hp a b ha
  have ht : Valued.v (2 : p.adicCompletion K) = 1 := by
    have h := localUnit_valuation p (Units.mk0 2 (by simp))
    rw [ord_two_at_odd p hp, neg_zero, exp_zero] at h
    change Valued.v (algebraMap K (p.adicCompletion K) 2) = 1 at h
    rwa [map_ofNat] at h
  obtain ⟨d, hd⟩ := (even_ord_iff p a).mp ha
  change quadraticNorm (localUnit p a).val (localUnit p b).val ↔
    ¬ ¬ IsSquare (localUnit p a).val ∨ _
  rw [not_not, even_ord_iff]
  constructor
  · exact fun h => or_iff_not_imp_left.mpr fun hn => norm_valuation_square p ht hn hd h
  · rintro (⟨z, hz⟩ | ⟨e, he⟩)
    · have := charZero_of_injective_algebraMap (algebraMap K (p.adicCompletion K)).injective
      rw [hz, ← sq]
      exact quadraticNorm_split _ _ (fun h => (localUnit p a).ne_zero (by simp [hz, h]))
    · exact quadraticNorm_of_even p ht hd he

end B0198.Arithmetic
