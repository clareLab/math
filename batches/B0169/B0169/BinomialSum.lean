module

public import B0055.BinomialTerm

@[expose] public section

namespace B0169

open Finset Function B0055 B0055.Statements

open scoped Classical

structure BinomialSum (V : Type) where
  k : ℕ
  R : Fin k → V → ℤ
  s : Fin k → ℕ
  q : ℕ
  m : Fin q → Fin k → ℕ
  e : Fin q → ℕ
  z : Fin q → ℤ

namespace BinomialSum

variable {p : ℕ} [hp : Fact p.Prime] {V V' : Type} [AddCommGroup V] [AddCommGroup V']

def termDegree (p : ℕ) (Φ : BinomialSum V) (j : Fin Φ.q) : ℕ :=
  ∑ i, Φ.m j i * Φ.s i + (Φ.e j - 1) * (p - 1)

structure IsValid (p D : ℕ) (Φ : BinomialSum V) : Prop where
  degree : ∀ i, HasPadicDegree p (Φ.s i) (Φ.R i)
  two_le_s : ∀ i, 2 ≤ Φ.s i
  two_le_sum : ∀ j, 2 ≤ ∑ i, Φ.m j i
  one_le_e : ∀ j, 1 ≤ Φ.e j
  termDegree_le : ∀ j, Φ.termDegree p j ≤ D

noncomputable def monomial (p : ℕ) (Φ : BinomialSum V) (j : Fin Φ.q) (x : V) : UnitAddCircle :=
  circleDiv p (Φ.e j) (∏ i, Ring.choose (Φ.R i x) (Φ.m j i))

noncomputable def toFun (p : ℕ) (Φ : BinomialSum V) (x : V) : UnitAddCircle :=
  ∑ j, Φ.z j • Φ.monomial p j x

def support (Φ : BinomialSum V) (j : Fin Φ.q) : Finset (Fin Φ.k) :=
  univ.filter fun i => Φ.m j i ≠ 0

noncomputable def term (Φ : BinomialSum V) (j : Fin Φ.q) : BinomialTerm V :=
  ⟨(Φ.support j).card, fun a => Φ.R ((Φ.support j).equivFin.symm a),
    fun a => Φ.s ((Φ.support j).equivFin.symm a), fun a => Φ.m j ((Φ.support j).equivFin.symm a),
    Φ.e j⟩

omit [AddCommGroup V] in
theorem sum_support {M : Type*} [AddCommMonoid M] (Φ : BinomialSum V) (j : Fin Φ.q)
    (f : Fin Φ.k → M) (hf : ∀ i, Φ.m j i = 0 → f i = 0) :
    ∑ a, f ((Φ.support j).equivFin.symm a) = ∑ i, f i :=
  calc ∑ a, f ((Φ.support j).equivFin.symm a) = ∑ i : Φ.support j, f i :=
        Equiv.sum_comp (Φ.support j).equivFin.symm (fun i => f i)
    _ = ∑ i ∈ Φ.support j, f i := sum_coe_sort _ _
    _ = ∑ i, f i :=
        sum_subset (subset_univ _) fun i _ hi => hf i (by simpa [support] using hi)

omit [AddCommGroup V] in
theorem prod_support {M : Type*} [CommMonoid M] (Φ : BinomialSum V) (j : Fin Φ.q)
    (f : Fin Φ.k → M) (hf : ∀ i, Φ.m j i = 0 → f i = 1) :
    ∏ a, f ((Φ.support j).equivFin.symm a) = ∏ i, f i :=
  calc ∏ a, f ((Φ.support j).equivFin.symm a) = ∏ i : Φ.support j, f i :=
        Equiv.prod_comp (Φ.support j).equivFin.symm (fun i => f i)
    _ = ∏ i ∈ Φ.support j, f i := prod_coe_sort _ _
    _ = ∏ i, f i :=
        prod_subset (subset_univ _) fun i _ hi => hf i (by simpa [support] using hi)

omit [AddCommGroup V] hp in
theorem term_toFun (Φ : BinomialSum V) (j : Fin Φ.q) (x : V) :
    (Φ.term j).toFun p x = Φ.monomial p j x := by
  show circleDiv p (Φ.e j) (∏ a, Ring.choose (Φ.R ((Φ.support j).equivFin.symm a) x)
    (Φ.m j ((Φ.support j).equivFin.symm a))) = _
  rw [prod_support Φ j (fun i => Ring.choose (Φ.R i x) (Φ.m j i)) fun i hi => by
    rw [hi, Ring.choose_zero_right]]
  rfl

omit [AddCommGroup V] hp in
theorem term_degreeBound (Φ : BinomialSum V) (j : Fin Φ.q) :
    (Φ.term j).degreeBound p = Φ.termDegree p j := by
  show ∑ a, Φ.m j ((Φ.support j).equivFin.symm a) * Φ.s ((Φ.support j).equivFin.symm a) +
    (Φ.e j - 1) * (p - 1) = _
  rw [sum_support Φ j (fun i => Φ.m j i * Φ.s i) fun i hi => by rw [hi, zero_mul]]
  rfl

omit hp in
theorem IsValid.term {D : ℕ} {Φ : BinomialSum V} (hΦ : Φ.IsValid p D) (j : Fin Φ.q) :
    (Φ.term j).IsValid p where
  degree a := hΦ.degree _
  two_le_s a := hΦ.two_le_s _
  one_le_m a := Nat.one_le_iff_ne_zero.2 (mem_filter.1 ((Φ.support j).equivFin.symm a).2).2
  two_le_sum := by
    show 2 ≤ ∑ a, Φ.m j ((Φ.support j).equivFin.symm a)
    rw [sum_support Φ j (fun i => Φ.m j i) fun i hi => hi]
    exact hΦ.two_le_sum j
  one_le_e := hΦ.one_le_e j

theorem IsValid.isNonclassicalPoly_monomial {D : ℕ} {Φ : BinomialSum V} (hΦ : Φ.IsValid p D)
    (j : Fin Φ.q) : IsNonclassicalPoly (Φ.termDegree p j) (Φ.monomial p j) := by
  have h := (hΦ.term j).isNonclassicalPoly
  rwa [term_degreeBound,
    show (Φ.term j).toFun p = Φ.monomial p j from funext (term_toFun Φ j)] at h

theorem IsValid.isNonclassicalPoly {D : ℕ} {Φ : BinomialSum V} (hΦ : Φ.IsValid p D) :
    IsNonclassicalPoly D (Φ.toFun p) :=
  IsNonclassicalPoly.sum univ fun j _ =>
    ((hΦ.isNonclassicalPoly_monomial j).mono (hΦ.termDegree_le j)).zsmul (Φ.z j)

def comp (Φ : BinomialSum V) (L : V' →+ V) : BinomialSum V' :=
  ⟨Φ.k, fun i x => Φ.R i (L x), Φ.s, Φ.q, Φ.m, Φ.e, Φ.z⟩

omit hp in
theorem toFun_comp (Φ : BinomialSum V) (L : V' →+ V) (x : V') :
    (Φ.comp L).toFun p x = Φ.toFun p (L x) := rfl

omit hp in
theorem IsValid.comp {D : ℕ} {Φ : BinomialSum V} (hΦ : Φ.IsValid p D) (L : V' →+ V) :
    (Φ.comp L).IsValid p D where
  degree i := by
    have := (hΦ.degree i).comp_add L 0
    simp only [add_zero] at this
    exact this
  two_le_s := hΦ.two_le_s
  two_le_sum := hΦ.two_le_sum
  one_le_e := hΦ.one_le_e
  termDegree_le := hΦ.termDegree_le

def divPrime (Φ : BinomialSum V) : BinomialSum V :=
  ⟨Φ.k, Φ.R, Φ.s, Φ.q, Φ.m, fun j => Φ.e j + 1, Φ.z⟩

omit [AddCommGroup V] in
theorem nsmul_toFun_divPrime (Φ : BinomialSum V) (x : V) :
    p • Φ.divPrime.toFun p x = Φ.toFun p x := by
  show p • ∑ j, Φ.z j • circleDiv p (Φ.e j + 1) (∏ i, Ring.choose (Φ.R i x) (Φ.m j i)) =
    ∑ j, Φ.z j • circleDiv p (Φ.e j) (∏ i, Ring.choose (Φ.R i x) (Φ.m j i))
  rw [smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [smul_comm, nsmul_circleDiv hp.out.pos]

omit hp in
theorem IsValid.divPrime {D : ℕ} {Φ : BinomialSum V} (hΦ : Φ.IsValid p D) :
    Φ.divPrime.IsValid p (D + (p - 1)) where
  degree := hΦ.degree
  two_le_s := hΦ.two_le_s
  two_le_sum := hΦ.two_le_sum
  one_le_e j := Nat.le_add_left 1 (Φ.e j)
  termDegree_le j := by
    have h1 := hΦ.termDegree_le j
    have h2 := hΦ.one_le_e j
    show ∑ i, Φ.m j i * Φ.s i + (Φ.e j + 1 - 1) * (p - 1) ≤ D + (p - 1)
    simp only [termDegree] at h1
    rw [show Φ.e j + 1 - 1 = Φ.e j - 1 + 1 by omega, add_mul, one_mul]
    omega

def appendM (Φ Ψ : BinomialSum V) : Fin (Φ.q + Ψ.q) → Fin (Φ.k + Ψ.k) → ℕ :=
  Fin.append (fun j => Fin.append (Φ.m j) fun _ => 0) (fun j => Fin.append (fun _ => 0) (Ψ.m j))

omit [AddCommGroup V] in
@[simp]
theorem appendM_left_left (Φ Ψ : BinomialSum V) (j : Fin Φ.q) (i : Fin Φ.k) :
    appendM Φ Ψ (Fin.castAdd Ψ.q j) (Fin.castAdd Ψ.k i) = Φ.m j i := by
  simp [appendM]

omit [AddCommGroup V] in
@[simp]
theorem appendM_left_right (Φ Ψ : BinomialSum V) (j : Fin Φ.q) (i : Fin Ψ.k) :
    appendM Φ Ψ (Fin.castAdd Ψ.q j) (Fin.natAdd Φ.k i) = 0 := by
  simp [appendM]

omit [AddCommGroup V] in
@[simp]
theorem appendM_right_left (Φ Ψ : BinomialSum V) (j : Fin Ψ.q) (i : Fin Φ.k) :
    appendM Φ Ψ (Fin.natAdd Φ.q j) (Fin.castAdd Ψ.k i) = 0 := by
  simp [appendM]

omit [AddCommGroup V] in
@[simp]
theorem appendM_right_right (Φ Ψ : BinomialSum V) (j : Fin Ψ.q) (i : Fin Ψ.k) :
    appendM Φ Ψ (Fin.natAdd Φ.q j) (Fin.natAdd Φ.k i) = Ψ.m j i := by
  simp [appendM]

def append (Φ Ψ : BinomialSum V) : BinomialSum V :=
  ⟨Φ.k + Ψ.k, Fin.append Φ.R Ψ.R, Fin.append Φ.s Ψ.s, Φ.q + Ψ.q, appendM Φ Ψ,
    Fin.append Φ.e Ψ.e, Fin.append Φ.z Ψ.z⟩

omit hp [AddCommGroup V] in
theorem toFun_append (Φ Ψ : BinomialSum V) (x : V) :
    (Φ.append Ψ).toFun p x = Φ.toFun p x + Ψ.toFun p x := by
  show ∑ j : Fin (Φ.q + Ψ.q), Fin.append Φ.z Ψ.z j • circleDiv p (Fin.append Φ.e Ψ.e j)
    (∏ i : Fin (Φ.k + Ψ.k), Ring.choose (Fin.append Φ.R Ψ.R i x) (appendM Φ Ψ j i)) = _
  simp only [Fin.sum_univ_add, Fin.prod_univ_add, Fin.append_left, Fin.append_right,
    appendM_left_left, appendM_left_right, appendM_right_left, appendM_right_right,
    Ring.choose_zero_right, prod_const_one, mul_one, one_mul]
  rfl

omit hp in
theorem IsValid.append {D : ℕ} {Φ Ψ : BinomialSum V} (hΦ : Φ.IsValid p D)
    (hΨ : Ψ.IsValid p D) : (Φ.append Ψ).IsValid p D where
  degree i := by
    induction i using Fin.addCases with
    | left i =>
      show HasPadicDegree p (Fin.append Φ.s Ψ.s (Fin.castAdd Ψ.k i))
        (Fin.append Φ.R Ψ.R (Fin.castAdd Ψ.k i))
      rw [Fin.append_left, Fin.append_left]
      exact hΦ.degree i
    | right i =>
      show HasPadicDegree p (Fin.append Φ.s Ψ.s (Fin.natAdd Φ.k i))
        (Fin.append Φ.R Ψ.R (Fin.natAdd Φ.k i))
      rw [Fin.append_right, Fin.append_right]
      exact hΨ.degree i
  two_le_s i := by
    induction i using Fin.addCases with
    | left i =>
      show 2 ≤ Fin.append Φ.s Ψ.s (Fin.castAdd Ψ.k i)
      rw [Fin.append_left]
      exact hΦ.two_le_s i
    | right i =>
      show 2 ≤ Fin.append Φ.s Ψ.s (Fin.natAdd Φ.k i)
      rw [Fin.append_right]
      exact hΨ.two_le_s i
  two_le_sum j := by
    induction j using Fin.addCases with
    | left j =>
      show 2 ≤ ∑ i : Fin (Φ.k + Ψ.k), appendM Φ Ψ (Fin.castAdd Ψ.q j) i
      simp only [Fin.sum_univ_add, appendM_left_left, appendM_left_right, sum_const_zero,
        add_zero]
      exact hΦ.two_le_sum j
    | right j =>
      show 2 ≤ ∑ i : Fin (Φ.k + Ψ.k), appendM Φ Ψ (Fin.natAdd Φ.q j) i
      simp only [Fin.sum_univ_add, appendM_right_left, appendM_right_right, sum_const_zero,
        zero_add]
      exact hΨ.two_le_sum j
  one_le_e j := by
    induction j using Fin.addCases with
    | left j =>
      show 1 ≤ Fin.append Φ.e Ψ.e (Fin.castAdd Ψ.q j)
      rw [Fin.append_left]
      exact hΦ.one_le_e j
    | right j =>
      show 1 ≤ Fin.append Φ.e Ψ.e (Fin.natAdd Φ.q j)
      rw [Fin.append_right]
      exact hΨ.one_le_e j
  termDegree_le j := by
    induction j using Fin.addCases with
    | left j =>
      have := hΦ.termDegree_le j
      simp only [termDegree] at this
      show ∑ i : Fin (Φ.k + Ψ.k), appendM Φ Ψ (Fin.castAdd Ψ.q j) i * Fin.append Φ.s Ψ.s i +
        (Fin.append Φ.e Ψ.e (Fin.castAdd Ψ.q j) - 1) * (p - 1) ≤ D
      simp only [Fin.sum_univ_add, appendM_left_left, appendM_left_right, Fin.append_left,
        Fin.append_right, zero_mul, sum_const_zero, add_zero]
      exact this
    | right j =>
      have := hΨ.termDegree_le j
      simp only [termDegree] at this
      show ∑ i : Fin (Φ.k + Ψ.k), appendM Φ Ψ (Fin.natAdd Φ.q j) i * Fin.append Φ.s Ψ.s i +
        (Fin.append Φ.e Ψ.e (Fin.natAdd Φ.q j) - 1) * (p - 1) ≤ D
      simp only [Fin.sum_univ_add, appendM_right_left, appendM_right_right, Fin.append_left,
        Fin.append_right, zero_mul, sum_const_zero, zero_add]
      exact this

omit hp in
theorem IsValid.mono {D D' : ℕ} {Φ : BinomialSum V} (hΦ : Φ.IsValid p D) (hD : D ≤ D') :
    Φ.IsValid p D' :=
  ⟨hΦ.degree, hΦ.two_le_s, hΦ.two_le_sum, hΦ.one_le_e, fun j => (hΦ.termDegree_le j).trans hD⟩

omit hp in
theorem sub_one_mul_lt {D : ℕ} {Φ : BinomialSum V} (hΦ : Φ.IsValid p D) (j : Fin Φ.q)
    (i : Fin Φ.k) (hm : Φ.m j i ≠ 0) : Φ.s i + Φ.m j i - 1 < ∑ i', Φ.m j i' * Φ.s i' := by
  have hsplit := add_sum_erase univ (fun i' => Φ.m j i' * Φ.s i') (mem_univ i)
  have hrest : ∑ i' ∈ univ.erase i, Φ.m j i' ≤ ∑ i' ∈ univ.erase i, Φ.m j i' * Φ.s i' :=
    sum_le_sum fun i' _ => by have := hΦ.two_le_s i'; nlinarith
  have hm' := add_sum_erase univ (Φ.m j) (mem_univ i)
  have h2 := hΦ.two_le_sum j
  have hsi := hΦ.two_le_s i
  by_cases hm1 : Φ.m j i = 1
  · rw [hm1] at hm' hsplit ⊢
    omega
  · have h4 : Φ.s i + Φ.m j i < Φ.m j i * Φ.s i + 1 := by
      have : 2 ≤ Φ.m j i := by omega
      nlinarith
    omega

theorem isNonclassicalPoly_circleDiv_zero (R : V → ℤ) (D : ℕ) :
    IsNonclassicalPoly D (fun x => circleDiv p 0 (R x)) := fun h x => by
  have : ∀ y, circleDiv p 0 (R y) = 0 := fun y =>
    (circleDiv_eq_zero_iff hp.out.pos 0 _).2 (by simp)
  simp [cubeDiff, this]

theorem IsValid.exists_inputs {D : ℕ} {Φ : BinomialSum V} (hΦ : Φ.IsValid p D) :
    ∃ F : Fin Φ.k → V → UnitAddCircle, (∀ i, IsNonclassicalPoly (D - 1) (F i)) ∧
      ∀ x x', (∀ i, F i x = F i x') → Φ.toFun p x = Φ.toFun p x' := by
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have hfu : ∀ j i, ∃ f u : ℕ, ¬p ∣ u ∧ (Φ.m j i).factorial = p ^ f * u :=
    fun j i => Nat.exists_eq_pow_mul_and_not_dvd (Nat.factorial_ne_zero _) p hp.out.one_lt.ne'
  choose f u hu hmf using hfu
  let b : Fin Φ.k → ℕ := fun i => univ.sup fun j => if Φ.m j i = 0 then 0 else Φ.e j + f j i
  have hb : ∀ j i, Φ.m j i ≠ 0 → Φ.e j + f j i ≤ b i := fun j i hm => by
    have := le_sup (f := fun j => if Φ.m j i = 0 then 0 else Φ.e j + f j i) (mem_univ j)
    simpa [hm] using this
  refine ⟨fun i x => circleDiv p (b i) (Φ.R i x), fun i => ?_, fun x x' hxx' => ?_⟩
  · show IsNonclassicalPoly (D - 1) (fun x => circleDiv p (b i) (Φ.R i x))
    by_cases hb0 : b i = 0
    · rw [hb0]
      exact isNonclassicalPoly_circleDiv_zero _ _
    obtain ⟨j, -, hj⟩ := exists_mem_eq_sup (univ : Finset (Fin Φ.q))
      (by
        by_contra hne
        rw [not_nonempty_iff_eq_empty] at hne
        exact hb0 (by simp only [b, hne, sup_empty]; rfl))
      fun j => if Φ.m j i = 0 then 0 else Φ.e j + f j i
    have hm : Φ.m j i ≠ 0 := by
      intro h0
      apply hb0
      simp only [b, hj, h0, ↓reduceIte]
    have hbj : b i = Φ.e j + f j i := by
      simp only [b, hj, hm, ↓reduceIte]
    have hf : (p - 1) * f j i < Φ.m j i := by
      have hfin : FiniteMultiplicity p (Φ.m j i).factorial :=
        Nat.finiteMultiplicity_iff.2 ⟨hp.out.one_lt.ne', Nat.factorial_pos _⟩
      have hle : f j i ≤ multiplicity p (Φ.m j i).factorial :=
        hfin.le_multiplicity_of_pow_dvd ⟨u j i, hmf j i⟩
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hle)
        (sub_one_mul_multiplicity_factorial_lt_of_ne_zero p hm)
    have hsum := sub_one_mul_lt hΦ j i hm
    have he := hΦ.one_le_e j
    have hdeg := (hΦ.degree i).isNonclassicalPoly hp.out.pos (b i - 1)
    rw [Nat.sub_add_cancel (by omega)] at hdeg
    refine hdeg.mono ?_
    have hbud := hΦ.termDegree_le j
    have h3 : (b i - 1) * (p - 1) = (Φ.e j - 1) * (p - 1) + f j i * (p - 1) := by
      rw [hbj, show Φ.e j + f j i - 1 = Φ.e j - 1 + f j i by omega, add_mul]
    rw [h3, mul_comm (f j i)]
    simp only [termDegree] at hbud
    omega
  · simp only [toFun]
    refine sum_congr rfl fun j _ => ?_
    congr 1
    simp only [monomial]
    rw [circleDiv_eq_iff hp.out.pos]
    rw [show (p : ℤ) ^ Φ.e j = ((p ^ Φ.e j : ℕ) : ℤ) by push_cast; rfl,
      ← ZMod.intCast_eq_intCast_iff_dvd_sub, Int.cast_prod, Int.cast_prod]
    refine prod_congr rfl fun i _ => ?_
    by_cases hm : Φ.m j i = 0
    · rw [hm, Ring.choose_zero_right, Ring.choose_zero_right]
    have hdvd : (p : ℤ) ^ (Φ.e j + f j i) ∣ Φ.R i x - Φ.R i x' :=
      (pow_dvd_pow _ (hb j i hm)).trans ((circleDiv_eq_iff hp.out.pos _ _ _).1 (hxx' i))
    have := BinomialTerm.choose_sub_dvd (hmf j i) (hu j i) hpp hdvd
    rw [show (p : ℤ) ^ Φ.e j = ((p ^ Φ.e j : ℕ) : ℤ) by push_cast; rfl,
      ← ZMod.intCast_eq_intCast_iff_dvd_sub] at this
    exact this

end BinomialSum

end B0169
