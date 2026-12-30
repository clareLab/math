module

public import B0192.CrossedProduct.CoherenceReduction
public import B0192.CrossedProduct.CyclicReduction
public import B0192.CrossedProduct.PowerRelator

public section

namespace B0192

universe u

variable {ι : Type u}

theorem induction_on_relator (P : FreeGroup ι → Prop)
    (hc : ∀ x y, Subgroup.normalClosure {x} = Subgroup.normalClosure {y} → P y → P x)
    (hp : ∀ t : ι, ∀ n : ℕ, P (FreeGroup.of t ^ n))
    (ha : ∀ (t : ι) (x : letterSubgroup {t}) (y : complementarySubgroup t),
      x ≠ 1 → y ≠ 1 → ∀ n : ℕ, 0 < n → P ((x.val * y.val) ^ n))
    (hm : ∀ (t : ι) (L : List (letterPairs t)), 2 ≤ L.length →
      (∀ x ∈ L, x.1 ≠ 1 ∧ x.2 ≠ 1) →
      (∀ M, IsConj (letterProduct t L) (letterProduct t M) → L.length ≤ M.length) →
      (∀ (y : FreeGroup ι) (m : ℕ), 2 ≤ m → letterProduct t L ≠ y ^ m) →
      ∀ n : ℕ, 0 < n → P (letterProduct t L ^ n))
    {r : FreeGroup ι} (hr : r ≠ 1) : P r := by
  classical
  obtain ⟨w, n, hw, hn, rfl, he⟩ := exists_nonpower_root hr
  obtain ⟨t, ⟨z, hz⟩ | ⟨L, hl, hpos, hx, hmin⟩⟩ := exists_alternating_conjugate hw
  · have hh := normalClosure_eq_of_isConj (hz.pow n)
    rw [← zpow_natCast (FreeGroup.of t ^ z), ← zpow_mul, normalClosure_zpow_natAbs] at hh
    exact hc _ _ hh (hp t _)
  apply hc _ _ (normalClosure_eq_of_isConj (hl.pow n))
  by_cases ht : 2 ≤ L.length
  · exact hm t L ht hx hmin (nonpower_of_isConj hl he) n hn
  obtain ⟨x, U, rfl⟩ := List.exists_cons_of_ne_nil (List.length_pos_iff.mp hpos)
  have hu : U = [] := List.length_eq_zero_iff.mp (by rw [List.length_cons] at ht; omega)
  subst U
  have hh := hx x (by simp)
  rw [letterProduct, alternatingProduct_cons, alternatingProduct_nil, mul_one]
  exact ha t x.1 x.2 hh.1 hh.2 n hn

theorem oneRelatorCoherence_iff_alternating :
    OneRelatorCoherence.{u} ↔
    ∀ (ι k : Type u) [Finite ι] [Field k] (t : ι) (L : List (letterPairs t)),
      2 ≤ L.length → (∀ x ∈ L, x.1 ≠ 1 ∧ x.2 ≠ 1) →
      (∀ M, IsConj (letterProduct t L) (letterProduct t M) → L.length ≤ M.length) →
      (∀ (y : FreeGroup ι) (m : ℕ), 2 ≤ m → letterProduct t L ≠ y ^ m) →
      ∀ n : ℕ, 0 < n →
        IsCoherent (MonoidAlgebra k
          (FreeGroup ι ⧸ Subgroup.normalClosure {letterProduct t L ^ n})) := by
  refine ⟨fun h ι k _ _ _ _ _ _ _ _ _ _ => h ι k _, ?_⟩
  intro h
  apply oneRelatorCoherence_iff_finite.mpr
  intro ι k _ _ r
  by_cases hr : r = 1
  · subst r
    exact (oneRelatorCoherence_of_one ι k).1
  let P := fun x : FreeGroup ι =>
    IsCoherent (MonoidAlgebra k (FreeGroup ι ⧸ Subgroup.normalClosure {x}))
  suffices P r from this.1
  refine induction_on_relator P ?_ ?_ ?_ (h ι k) hr
  · intro x y he hy
    let e := QuotientGroup.quotientMulEquivOfEq he.symm
    exact isCoherent_groupAlgebra_of_left k
      (isLeftCoherent_of_ringEquiv (MonoidAlgebra.mapDomainRingEquiv k e) hy.1)
  · intro t n
    exact oneRelatorCoherence_of_primitive_power k t n (MulEquiv.refl _) _ rfl
  intro t x y hx hy n hn
  have hc := isCoherent_amalgam_power k {t} x y⁻¹ hx (inv_ne_one.mpr hy) n hn
  rw [Subgroup.coe_inv, inv_inv] at hc
  exact hc

theorem oneRelatorEmbedding_iff_alternating :
    OneRelatorEmbedding.{u} ↔
    ∀ (ι : Type u) [Finite ι] (t : ι) (L : List (letterPairs t)),
      2 ≤ L.length → (∀ x ∈ L, x.1 ≠ 1 ∧ x.2 ≠ 1) →
      (∀ M, IsConj (letterProduct t L) (letterProduct t M) → L.length ≤ M.length) →
      (∀ (y : FreeGroup ι) (m : ℕ), 2 ≤ m → letterProduct t L ≠ y ^ m) →
      IsTorsionFreeGroup (FreeGroup ι ⧸ Subgroup.normalClosure {letterProduct t L}) →
        IsHereditarilyHughesFreeEmbeddable
          (FreeGroup ι ⧸ Subgroup.normalClosure {letterProduct t L}) := by
  refine ⟨fun h ι _ _ _ _ _ _ _ => h ι _, ?_⟩
  intro h
  apply oneRelatorEmbedding_iff_finite_nonpower.mpr
  intro ι _ w hw he ht
  obtain ⟨t, ⟨z, hz⟩ | ⟨L, hl, hpos, hx, hmin⟩⟩ := exists_alternating_conjugate hw
  · have hn : z ≠ 0 := by
      rintro rfl
      rw [zpow_zero] at hz
      exact hw (isConj_one_left.mp hz)
    have hh := normalClosure_eq_of_isConj hz
    have ht' := isTorsionFreeGroup_of_mulEquiv (QuotientGroup.quotientMulEquivOfEq hh) ht
    apply hereditary_embedding_of_generator_elimination t 1 w (one_mem _)
    rw [inv_one, mul_one, hh]
    exact (normalClosure_eq_of_zpow z hn ht').symm
  let e := QuotientGroup.quotientMulEquivOfEq (normalClosure_eq_of_isConj hl)
  apply isHereditarilyHughesFreeEmbeddable_of_mulEquiv e.symm
  by_cases hm : 2 ≤ L.length
  · exact h ι t L hm hx hmin (nonpower_of_isConj hl he) (isTorsionFreeGroup_of_mulEquiv e ht)
  obtain ⟨x, U, rfl⟩ := List.exists_cons_of_ne_nil (List.length_pos_iff.mp hpos)
  have hu : U = [] := List.length_eq_zero_iff.mp (by rw [List.length_cons] at hm; omega)
  subst U
  have hh := hx x (by simp)
  rw [letterProduct, alternatingProduct_cons, alternatingProduct_nil, mul_one]
  let a := x.1
  let b := x.2
  have hA := (isHereditarilyHughesFreeEmbeddable_freeGroup ι (letterSubgroup {t})).1
  have hB := (isHereditarilyHughesFreeEmbeddable_freeGroup ι (complementarySubgroup t)).1
  have q := (isAmalgam_letterSubgroup {t}).quotient a b⁻¹
  obtain ⟨hi, hj⟩ := q.injective hA hB hh.1 (inv_ne_one.mpr hh.2)
  have hc := q.hereditarily_embeddable hi hj
    (isHereditarilyHughesFreeEmbeddable_of_injective (letterSubgroup {t}).subtype
      Subtype.coe_injective (isHereditarilyHughesFreeEmbeddable_freeGroup ι))
    (isHereditarilyHughesFreeEmbeddable_complementarySubgroup t)
  rw [map_inv, inv_inv] at hc
  exact hc

end B0192
