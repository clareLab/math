module

public import B0075.Rank.BinomialTopForm
public import B0075.Rank.Labelled
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Algebra.Polynomial.Div

@[expose] public section

namespace B0075

open Finset Function Labelling

open scoped Classical

structure BinomialTerm (V : Type) where
  M : ℕ
  R : Fin M → V → ℤ
  s : Fin M → ℕ
  m : Fin M → ℕ
  e : ℕ

namespace BinomialTerm

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]

structure Admissible (p : ℕ) (Q : BinomialTerm V) : Prop where
  degree : ∀ i, HasPadicDegree p (Q.s i) (Q.R i)
  two_le_s : ∀ i, 2 ≤ Q.s i
  one_le_m : ∀ i, 1 ≤ Q.m i
  two_le_sum : 2 ≤ ∑ i, Q.m i
  one_le_e : 1 ≤ Q.e

def degreeBound (p : ℕ) (Q : BinomialTerm V) : ℕ := ∑ i, Q.m i * Q.s i + (Q.e - 1) * (p - 1)

noncomputable def toFun (p : ℕ) (Q : BinomialTerm V) (x : V) : UnitAddCircle :=
  divPrimePowCircle p Q.e (∏ i, Ring.choose (Q.R i x) (Q.m i))

def divPrime (Q : BinomialTerm V) : BinomialTerm V := ⟨Q.M, Q.R, Q.s, Q.m, Q.e + 1⟩

omit [Module (ZMod p) V] hp in
theorem Admissible.divPrime {Q : BinomialTerm V} (hQ : Q.Admissible p) : Q.divPrime.Admissible p :=
  ⟨hQ.degree, hQ.two_le_s, hQ.one_le_m, hQ.two_le_sum, by simp [BinomialTerm.divPrime]⟩

omit [Module (ZMod p) V] hp in
theorem degreeBound_divPrime (Q : BinomialTerm V) (hQ : Q.Admissible p) :
    Q.divPrime.degreeBound p = Q.degreeBound p + (p - 1) := by
  have := hQ.one_le_e
  show ∑ i, Q.m i * Q.s i + (Q.e + 1 - 1) * (p - 1) =
    ∑ i, Q.m i * Q.s i + (Q.e - 1) * (p - 1) + (p - 1)
  rw [show Q.e + 1 - 1 = Q.e - 1 + 1 by omega, add_mul, one_mul, add_assoc]

omit [AddCommGroup V] [Module (ZMod p) V] in
theorem nsmul_toFun_divPrime (Q : BinomialTerm V) (x : V) :
    p • Q.divPrime.toFun p x = Q.toFun p x :=
  nsmul_divPrimePowCircle hp.out.pos _ _

omit [Module (ZMod p) V] in
theorem Admissible.isNonclassicalPoly {Q : BinomialTerm V} (hQ : Q.Admissible p) :
    IsNonclassicalPoly (Q.degreeBound p) (Q.toFun p) := by
  have hN := hasPadicDegree_prod_choose (p := p) (m := Q.m) hQ.degree
    (fun i => by have := hQ.two_le_s i; omega) (fun i => Or.inl (hQ.two_le_s i))
  have := hN.isNonclassicalPoly hp.out.pos (Q.e - 1)
  rwa [Nat.sub_add_cancel hQ.one_le_e] at this

theorem Admissible.cubeDiff_eq {Q : BinomialTerm V} (hQ : Q.Admissible p) {D : ℕ}
    (hD : Q.degreeBound p = D) (h : Fin D → V) (x : V) :
    cubeDiff (Q.toFun p) h x = ZMod.toAddCircle (binomialTopForm p Q.R Q.s Q.m h) :=
  cubeDiff_binomial hQ.degree (fun i => by have := hQ.two_le_s i; omega)
    (fun i => Or.inl (hQ.two_le_s i)) hQ.one_le_e hD.symm h x

omit [Module (ZMod p) V] hp in
theorem card_supp_eq_sum_count {Λ : Type} [Fintype Λ] {d : ℕ} (L : Labelling Λ d) :
    L.supp.card = ∑ x, L.count x := by
  have := sum_elim_eq_sum_count L (fun _ => (1 : ℕ))
  simp only [smul_eq_mul, mul_one] at this
  rw [← this, card_eq_sum_ones, supp, sum_filter]
  refine sum_congr rfl fun B _ => ?_
  cases L B <;> rfl

omit [Module (ZMod p) V] hp in
theorem card_le_degreeBound {Q : BinomialTerm V} (hQ : Q.Admissible p) : Q.M ≤ Q.degreeBound p := by
  calc Q.M = ∑ _i : Fin Q.M, 1 := by simp
    _ ≤ ∑ i, Q.m i * Q.s i := sum_le_sum fun i _ => by
        have := hQ.one_le_m i
        have := hQ.two_le_s i
        nlinarith
    _ ≤ Q.degreeBound p := Nat.le_add_right _ _

theorem Admissible.decompOn {Q : BinomialTerm V} (hQ : Q.Admissible p) {D : ℕ}
    (hD : Q.degreeBound p = D) :
    DecompOn (Set.univ : Set V) univ (fun h : Fin D → V => binomialTopForm p Q.R Q.s Q.m h)
      ((D + 1) ^ (2 ^ D)) := by
  let ι := {L // L ∈ partitionLabellings D Q.m}
  let t : ι → Term (ZMod p) V D := fun L =>
    ⟨L.1.supp, fun B h => (L.1 B).elim 1 fun i => binomialFactor p (Q.R i) (Q.s i) B h, 1⟩
  have hcard : Fintype.card ι ≤ (D + 1) ^ (2 ^ D) := by
    calc Fintype.card ι ≤ Fintype.card (Labelling (Fin Q.M) D) := Fintype.card_subtype_le _
      _ = (Q.M + 1) ^ (2 ^ D) := by
          simp [Labelling, Fintype.card_option, Fintype.card_finset]
      _ ≤ (D + 1) ^ (2 ^ D) := Nat.pow_le_pow_left (by have := card_le_degreeBound hQ; omega) _
  refine ⟨ι, inferInstance, t, hcard, fun L => ⟨⟨(mem_filter.1 L.2).2.1, fun B hB => ?_⟩, ?_⟩,
    fun h _ => ?_⟩
  · obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 (mem_supp.1 hB)
    simp only [t, hi, Option.elim, binomialFactor]
    have hk : 1 ≤ Q.s i + (B.card - Q.s i) / (p - 1) * (p - 1) := by
      have := hQ.two_le_s i
      omega
    exact blockEval_isMultilinearOn (isMultilinearOn_topForm
      ((hQ.degree i).isNonclassicalPoly hp.out.pos _) hk) B
  · show 2 ≤ L.1.supp.card
    rw [card_supp_eq_sum_count, (mem_filter.1 L.2).2.2]
    exact hQ.two_le_sum
  · beta_reduce
    rw [binomialTopForm, ← sum_coe_sort]
    refine sum_congr rfl fun L _ => ?_
    simp only [Term.eval, t, one_mul, binomialEval]
    refine (prod_subset (subset_univ _) fun B _ hB => ?_).symm
    rw [eq_none_of_notMem_supp hB]
    rfl

theorem binomialFactor_of_card_eq {R : V → ℤ} {s : ℕ} {D : ℕ} {B : Finset (Fin D)}
    (hB : B.card = s) (h : Fin D → V) :
    binomialFactor p R s B h =
      blockEval (topForm p (fun y => divPrimePowCircle p 1 (R y)) s) B h := by
  have hv : (B.card - s) / (p - 1) = 0 := by rw [hB, Nat.sub_self, Nat.zero_div]
  rw [binomialFactor, hv, zero_mul, add_zero, zero_add]

theorem binomialTopForm_eq_symmetrisedProduct {Q : BinomialTerm V} (he : Q.e = 1) {D : ℕ}
    (hD : Q.degreeBound p = D) (h : Fin D → V) :
    binomialTopForm p Q.R Q.s Q.m h = symmetrisedProduct
      (fun i => (⟨Q.s i, topForm p (fun y => divPrimePowCircle p 1 (Q.R i y)) (Q.s i)⟩ :
        Form (ZMod p) V)) Q.m h := by
  have hD' : D = ∑ i, Q.m i * Q.s i + (1 - 1) * (p - 1) := by
    rw [← hD, degreeBound, he]
  rw [binomialTopForm, symmetrisedProduct]
  refine sum_congr rfl fun L hL => ?_
  by_cases hsz : ∀ B i, L B = some i → B.card = Q.s i
  · rw [binomialEval, labelEval]
    refine prod_congr rfl fun B _ => ?_
    cases hB : L B with
    | none => rfl
    | some i =>
      simp only [Option.elim]
      exact binomialFactor_of_card_eq (hsz B i hB) h
  · simp only [not_forall, exists_prop] at hsz
    obtain ⟨B₀, i₀, hB₀, hne⟩ := hsz
    rw [labelEval_eq_zero_of_card_ne _ hB₀ hne]
    by_contra hz
    have hadm := admissible_of_binomialEval_ne_zero hz
    have hsum := sum_level_eq hD' hL hadm
    rw [Nat.sub_self, sum_eq_zero_iff] at hsum
    have h0 := hsum B₀ (mem_univ _)
    rw [hB₀] at h0
    simp only [Option.elim] at h0
    obtain ⟨hs0, hdvd⟩ := hadm B₀ i₀ hB₀
    have := Nat.div_mul_cancel hdvd
    rw [h0, zero_mul] at this
    omega

omit [Module (ZMod p) V] in
theorem choose_sub_dvd {e f u : ℕ} {m : ℕ} (hmf : m.factorial = p ^ f * u) (hu : ¬p ∣ u)
    (hpp : Prime (p : ℤ)) {a b : ℤ} (hab : (p : ℤ) ^ (e + f) ∣ a - b) :
    (p : ℤ) ^ e ∣ Ring.choose a m - Ring.choose b m := by
  have h1 : (m.factorial : ℤ) * (Ring.choose a m - Ring.choose b m) =
      (descPochhammer ℤ m).eval a - (descPochhammer ℤ m).eval b := by
    rw [Polynomial.eval_eq_smeval, Polynomial.eval_eq_smeval,
      Ring.descPochhammer_eq_factorial_smul_choose, Ring.descPochhammer_eq_factorial_smul_choose,
      nsmul_eq_mul, nsmul_eq_mul, mul_sub]
  have h2 : (p : ℤ) ^ (e + f) ∣ (m.factorial : ℤ) * (Ring.choose a m - Ring.choose b m) := by
    rw [h1]
    exact hab.trans (Polynomial.sub_dvd_eval_sub a b _)
  rw [hmf, Nat.cast_mul, Nat.cast_pow, pow_add, mul_comm ((p : ℤ) ^ e), mul_assoc] at h2
  have h3 := (mul_dvd_mul_iff_left (pow_ne_zero f (by exact_mod_cast hp.out.ne_zero :
    (p : ℤ) ≠ 0))).1 h2
  exact hpp.pow_dvd_of_dvd_mul_left e (by exact_mod_cast hu) h3

omit [Module (ZMod p) V] in
theorem exists_lower_degree_factors {Q : BinomialTerm V} (hQ : Q.Admissible p) :
    ∃ F : Fin Q.M → V → UnitAddCircle, (∀ i, IsNonclassicalPoly (Q.degreeBound p - 1) (F i)) ∧
      ∀ x x', (∀ i, F i x = F i x') → Q.toFun p x = Q.toFun p x' := by
  have hp2 := hp.out.two_le
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have hfu : ∀ i, ∃ f u : ℕ, ¬p ∣ u ∧ (Q.m i).factorial = p ^ f * u :=
    fun i => Nat.exists_eq_pow_mul_and_not_dvd (Nat.factorial_ne_zero _) p hp.out.one_lt.ne'
  choose f u hu hmf using hfu
  refine ⟨fun i x => divPrimePowCircle p (Q.e + f i) (Q.R i x), fun i => ?_, fun x x' hxx' => ?_⟩
  · have hf : (p - 1) * f i < Q.m i := by
      have hfin : FiniteMultiplicity p (Q.m i).factorial :=
        Nat.finiteMultiplicity_iff.2 ⟨hp.out.one_lt.ne', Nat.factorial_pos _⟩
      have hle : f i ≤ multiplicity p (Q.m i).factorial :=
        hfin.le_multiplicity_of_pow_dvd ⟨u i, hmf i⟩
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hle)
        (sub_one_mul_multiplicity_factorial_lt_of_ne_zero p (by have := hQ.one_le_m i; omega))
    have hsum : Q.s i + Q.m i - 1 < ∑ j, Q.m j * Q.s j := by
      have hsplit := add_sum_erase univ (fun j => Q.m j * Q.s j) (mem_univ i)
      have hrest : ∑ j ∈ univ.erase i, Q.m j ≤ ∑ j ∈ univ.erase i, Q.m j * Q.s j :=
        sum_le_sum fun j _ => by have := hQ.two_le_s j; nlinarith
      have hm := add_sum_erase univ Q.m (mem_univ i)
      have h2 := hQ.two_le_sum
      have hsi := hQ.two_le_s i
      have hmi := hQ.one_le_m i
      by_cases hm1 : Q.m i = 1
      · rw [hm1] at hm hsplit ⊢
        omega
      · have h4 : Q.s i + Q.m i < Q.m i * Q.s i + 1 := by
          have : 2 ≤ Q.m i := by omega
          nlinarith
        omega
    have hdeg := (hQ.degree i).isNonclassicalPoly hp.out.pos (Q.e + f i - 1)
    rw [Nat.sub_add_cancel (by have := hQ.one_le_e; omega)] at hdeg
    refine hdeg.mono ?_
    have he := hQ.one_le_e
    have h3 : (Q.e + f i - 1) * (p - 1) = (Q.e - 1) * (p - 1) + f i * (p - 1) := by
      rw [show Q.e + f i - 1 = Q.e - 1 + f i by omega, add_mul]
    rw [h3, degreeBound, mul_comm (f i)]
    omega
  · have hdiv : ∀ i, (p : ℤ) ^ Q.e ∣ Ring.choose (Q.R i x) (Q.m i) -
        Ring.choose (Q.R i x') (Q.m i) := fun i =>
      choose_sub_dvd (hmf i) (hu i) hpp ((divPrimePowCircle_eq_iff hp.out.pos _ _ _).1 (hxx' i))
    simp only [toFun]
    rw [divPrimePowCircle_eq_iff hp.out.pos]
    rw [show (p : ℤ) ^ Q.e = ((p ^ Q.e : ℕ) : ℤ) by push_cast; rfl,
      ← ZMod.intCast_eq_intCast_iff_dvd_sub, Int.cast_prod, Int.cast_prod]
    refine prod_congr rfl fun i _ => ?_
    have := hdiv i
    rw [show (p : ℤ) ^ Q.e = ((p ^ Q.e : ℕ) : ℤ) by push_cast; rfl,
      ← ZMod.intCast_eq_intCast_iff_dvd_sub] at this
    exact this

end BinomialTerm

end B0075
