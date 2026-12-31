module

public import B0198.RamifiedCharacters.Core.PairFactorisation
public import B0198.RamifiedCharacters.Core.CellBounds

@[expose] public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField

theorem one_lt_cellBase {X : ℕ} (_hb : 0 < bOf X) : 1 < 1 + Real.exp (-bOf X) := by
  linarith [Real.exp_pos (-bOf X)]

theorem cellBase_le_two {X : ℕ} (hb : 0 ≤ bOf X) : 1 + Real.exp (-bOf X) ≤ 2 := by
  have : Real.exp (-bOf X) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  linarith

theorem exp_one_le_cellStart {X : ℕ} (hb : 1 ≤ bOf X) : Real.exp 1 ≤ Real.exp (bOf X ^ 8) :=
  Real.exp_le_exp.2 (one_le_pow₀ hb)

theorem two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by
  have := Real.add_one_le_exp (1 : ℝ)
  linarith

variable {F : Type} [Field F] [NumberField F]

theorem cellIndex_nonneg {X : ℕ} (hb : 0 < bOf X) {p : PrimeIdeal F}
    (hp : Real.exp (bOf X ^ 8) < primeNorm p) : 0 ≤ cellIndex X p :=
  Int.floor_nonneg.2 (div_nonneg (Real.log_nonneg ((one_le_div (Real.exp_pos _)).2 hp.le))
    (Real.log_pos (one_lt_cellBase hb)).le)

theorem cellStart_le_primeNorm {X : ℕ} (hb : 0 < bOf X) (p : PrimeIdeal F) :
    Real.exp (bOf X ^ 8) * (1 + Real.exp (-bOf X)) ^ cellIndex X p ≤ primeNorm p :=
  mul_zpow_floor_le (zero_lt_one.trans_le (one_le_primeNorm p)) (Real.exp_pos _)
    (one_lt_cellBase hb)

theorem primeNorm_le_cellEnd {X : ℕ} (hb : 0 < bOf X) (p : PrimeIdeal F) :
    primeNorm p ≤ Real.exp (bOf X ^ 8) * (1 + Real.exp (-bOf X)) ^ (cellIndex X p + 1) :=
  le_mul_zpow_floor (zero_lt_one.trans_le (one_le_primeNorm p)) (Real.exp_pos _)
    (one_lt_cellBase hb)

theorem cellStart_ge {X : ℕ} (hb : 0 < bOf X) {c : ℤ} (hc : 0 ≤ c) :
    Real.exp (bOf X ^ 8) ≤ Real.exp (bOf X ^ 8) * (1 + Real.exp (-bOf X)) ^ c :=
  le_mul_of_one_le_right (Real.exp_pos _).le (one_le_zpow₀ (one_lt_cellBase hb).le hc)

variable {D : Datum}

theorem two_not_mem_of_not_mem_enlargedSet (hS : IsEnlargedSet D (enlargedSet D))
    {p : PrimeIdeal D.F} (hp : p ∉ enlargedSet D) : (2 : 𝓞 D.F) ∉ p.asIdeal := fun h =>
  hp (hS.1 (D.dyadic p h))

open scoped Classical in
theorem pairDeletionTerm_ne_zero {d : LowDatum D} {X : ℕ} {Dstar : ℝ} {U : Finset (PrimeIdeal D.F)}
    {zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2}
    {t : (↥U → Residue D d.lattice 1 × ZMod 2) × (Residue D d.lattice 1 × ZMod 2) ×
      (Residue D d.lattice 1 × ZMod 2)}
    {t' : (↥U → (Residue D d.lattice 1 →+ ZMod 2)) × (Residue D d.lattice 1 →+ ZMod 2) ×
      (Residue D d.lattice 1 →+ ZMod 2)} {p q : PrimeIdeal D.F}
    (h : pairDeletionTerm d X Dstar U zS t t' p q ≠ 0) :
    ∃ h : p ∉ U ∧ q ∉ U ∧ p ≠ q, insert p (insert q U) ∈ regularSupports D X ∧
      IsFirstPair (cellLogLog X) (OffendingOn d X (insert p (insert q U))
        (largePrimes D X (supportTwist D (insert p (insert q U)))) Dstar
        ((insertPairEquiv U h.1 h.2.1 h.2.2).symm t)
        ((insertPairEquiv U h.1 h.2.1 h.2.2).symm t')) p q := by
  unfold pairDeletionTerm at h
  by_cases h1 : p ∉ U ∧ q ∉ U ∧ p ≠ q
  · simp only [dite_eq_left h1] at h
    by_cases h2 : insert p (insert q U) ∈ regularSupports D X
    · refine ⟨h1, h2, ?_⟩
      simp only [ite_eq_left h2] at h
      by_contra hc
      apply h
      rw [ite_eq_right fun hc' => hc hc'.2.2, zero_div, mul_zero]
    · simp only [ite_eq_right h2] at h
      exact absurd rfl h
  · simp only [dite_eq_right h1] at h
    exact absurd rfl h

open scoped Classical in
theorem offendingOn_insertPair {d : LowDatum D} {X : ℕ} {Dstar : ℝ}
    {U : Finset (PrimeIdeal D.F)} {p q : PrimeIdeal D.F} (hp : p ∉ U) (hq : q ∉ U) (hpq : p ≠ q)
    {Q : Set (PrimeIdeal D.F)}
    {t : (↥U → Residue D d.lattice 1 × ZMod 2) × (Residue D d.lattice 1 × ZMod 2) ×
      (Residue D d.lattice 1 × ZMod 2)}
    {t' : (↥U → (Residue D d.lattice 1 →+ ZMod 2)) × (Residue D d.lattice 1 →+ ZMod 2) ×
      (Residue D d.lattice 1 →+ ZMod 2)}
    (h : OffendingOn d X (insert p (insert q U)) Q Dstar ((insertPairEquiv U hp hq hpq).symm t)
      ((insertPairEquiv U hp hq hpq).symm t') p q) :
    p ∈ Q ∧ q ∈ Q ∧ IsFar X Dstar p q ∧ ∃ σ : Gal(D.L/D.F),
      dualLift d t.2.2.1 t'.2.2 (extendedAction d σ t.2.1) +
        dualLift d t.2.1.1 t'.2.1 (extendedAction d σ⁻¹ t.2.2) ≠ 0 := by
  obtain ⟨hp', hq', hpQ, hqQ, hf, σ, hσ⟩ := h
  have e1 : (insertPairEquiv U hp hq hpq).symm t ⟨p, hp'⟩ = t.2.1 :=
    insertPairEquiv_symm_apply_left U hp hq hpq t
  have e2 : (insertPairEquiv U hp hq hpq).symm t ⟨q, hq'⟩ = t.2.2 :=
    insertPairEquiv_symm_apply_right U hp hq hpq t
  have e3 : (insertPairEquiv U hp hq hpq).symm t' ⟨p, hp'⟩ = t'.2.1 :=
    insertPairEquiv_symm_apply_left U hp hq hpq t'
  have e4 : (insertPairEquiv U hp hq hpq).symm t' ⟨q, hq'⟩ = t'.2.2 :=
    insertPairEquiv_symm_apply_right U hp hq hpq t'
  rw [e1, e2, e3, e4] at hσ
  exact ⟨hpQ, hqQ, hf, σ, hσ⟩

open scoped Classical in
theorem cellEnd_mul_prod_le {X : ℕ} (hb : 0 < bOf X) {U : Finset (PrimeIdeal D.F)}
    {p q : PrimeIdeal D.F} (hp : p ∉ U) (hq : q ∉ U) (hpq : p ≠ q)
    (hpZ : Real.exp (bOf X ^ 8) < primeNorm p) (hqZ : Real.exp (bOf X ^ 8) < primeNorm q)
    (hreg : insert p (insert q U) ∈ regularSupports D X) :
    Real.exp (bOf X ^ 8) * (1 + Real.exp (-bOf X)) ^ (cellIndex X p + 1) *
      (Real.exp (bOf X ^ 8) * (1 + Real.exp (-bOf X)) ^ (cellIndex X q + 1)) *
        ∏ x ∈ U, primeNorm x ≤ X := by
  obtain ⟨-, ξ, hw⟩ := hreg
  obtain ⟨-, -, -, -, h5, -⟩ := hw
  set Z := Real.exp (bOf X ^ 8) with hZdef
  set ρ := 1 + Real.exp (-bOf X) with hρdef
  have hZ : 0 < Z := Real.exp_pos _
  have hρ : 0 < ρ := by
    rw [hρdef]
    linarith [Real.exp_pos (-bOf X)]
  have e1 : {x ∈ (↑(insert p (insert q U)) : Set (PrimeIdeal D.F)) | Z < primeNorm x} =
      ↑(insert p (insert q (U.filter fun x => Z < primeNorm x))) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_filter, Set.mem_insert_iff,
      Finset.mem_coe]
    constructor
    · rintro ⟨h | h | h, hx⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨h, hx⟩)
    · rintro (h | h | ⟨h, hx⟩)
      · subst h
        exact ⟨Or.inl rfl, hpZ⟩
      · subst h
        exact ⟨Or.inr (Or.inl rfl), hqZ⟩
      · exact ⟨Or.inr (Or.inr h), hx⟩
  have e2 : {x ∈ (↑(insert p (insert q U)) : Set (PrimeIdeal D.F)) | primeNorm x ≤ Z} =
      ↑(U.filter fun x => ¬ Z < primeNorm x) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_filter, Set.mem_insert_iff,
      Finset.mem_coe, not_lt]
    constructor
    · rintro ⟨h | h | h, hx⟩
      · subst h
        exact absurd hx (not_le.2 hpZ)
      · subst h
        exact absurd hx (not_le.2 hqZ)
      · exact ⟨h, hx⟩
    · rintro ⟨h, hx⟩
      exact ⟨Or.inr (Or.inr h), hx⟩
  have hp' : p ∉ insert q (U.filter fun x => Z < primeNorm x) := by
    rw [Finset.mem_insert, Finset.mem_filter]
    rintro (h | ⟨h, -⟩)
    · exact hpq h
    · exact hp h
  have hq' : q ∉ U.filter fun x => Z < primeNorm x := by
    rw [Finset.mem_filter]
    rintro ⟨h, -⟩
    exact hq h
  have h5' : (∏ x ∈ insert p (insert q (U.filter fun x => Z < primeNorm x)),
      Z * ρ ^ (cellIndex X x + 1)) *
      (∏ x ∈ U.filter (fun x => ¬ Z < primeNorm x), primeNorm x) *
        (localWeight (enlargedSet D) ξ)⁻¹ ≤ X := by
    rw [← finprod_mem_coe_finset, ← finprod_mem_coe_finset, ← e1, ← e2]
    exact h5
  rw [Finset.prod_insert hp', Finset.prod_insert hq'] at h5'
  have hlarge : ∏ x ∈ U.filter (fun x => Z < primeNorm x), primeNorm x ≤
      ∏ x ∈ U.filter (fun x => Z < primeNorm x), Z * ρ ^ (cellIndex X x + 1) :=
    Finset.prod_le_prod₀ (fun x _ => (zero_lt_one.trans_le (one_le_primeNorm x)).le)
      fun x _ => primeNorm_le_cellEnd hb x
  have hsmall0 : 0 ≤ ∏ x ∈ U.filter (fun x => ¬ Z < primeNorm x), primeNorm x :=
    Finset.prod_nonneg fun x _ => (zero_lt_one.trans_le (one_le_primeNorm x)).le
  have hf0 : ∀ x : PrimeIdeal D.F, 0 ≤ Z * ρ ^ (cellIndex X x + 1) := fun x =>
    mul_nonneg hZ.le (zpow_nonneg hρ.le _)
  have hW := one_le_inv_localWeight (enlargedSet D) ξ
  rw [← Finset.prod_filter_mul_prod_filter_not U (fun x => Z < primeNorm x)]
  calc Z * ρ ^ (cellIndex X p + 1) * (Z * ρ ^ (cellIndex X q + 1)) *
        ((∏ x ∈ U.filter (fun x => Z < primeNorm x), primeNorm x) *
          ∏ x ∈ U.filter (fun x => ¬ Z < primeNorm x), primeNorm x)
      ≤ Z * ρ ^ (cellIndex X p + 1) * (Z * ρ ^ (cellIndex X q + 1)) *
        ((∏ x ∈ U.filter (fun x => Z < primeNorm x), Z * ρ ^ (cellIndex X x + 1)) *
          ∏ x ∈ U.filter (fun x => ¬ Z < primeNorm x), primeNorm x) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlarge hsmall0)
          (mul_nonneg (hf0 p) (hf0 q))
    _ = Z * ρ ^ (cellIndex X p + 1) * (Z * ρ ^ (cellIndex X q + 1) *
          ∏ x ∈ U.filter (fun x => Z < primeNorm x), Z * ρ ^ (cellIndex X x + 1)) *
          ∏ x ∈ U.filter (fun x => ¬ Z < primeNorm x), primeNorm x := by ring
    _ ≤ Z * ρ ^ (cellIndex X p + 1) * (Z * ρ ^ (cellIndex X q + 1) *
          ∏ x ∈ U.filter (fun x => Z < primeNorm x), Z * ρ ^ (cellIndex X x + 1)) *
          (∏ x ∈ U.filter (fun x => ¬ Z < primeNorm x), primeNorm x) *
            (localWeight (enlargedSet D) ξ)⁻¹ :=
        le_mul_of_one_le_right (mul_nonneg (mul_nonneg (hf0 p) (mul_nonneg (hf0 q)
          (Finset.prod_nonneg fun x _ => hf0 x))) hsmall0) hW
    _ ≤ X := h5'

end B0198.Moment
