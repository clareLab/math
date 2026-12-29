module

public import B0181.Statements.Main
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.OreLocalization.Ring
public import Mathlib.RingTheory.Polynomial.Basic

@[expose] public section

noncomputable section

open B0178

namespace B0181

open Polynomial Module

section Evaluation

variable (k : Type) [Field k] (p : ℕ) {A : Type} [CommRing A] [Algebra k A]

def additivePolynomialEval (Q : k[X]) (t : A) : A :=
  Q.sum fun n a => algebraMap k A a * t ^ p ^ n

def additivePolynomial (A : Type) [CommRing A] [Algebra k A] (Q : k[X]) : A[X] :=
  Q.sum fun n a => C (algebraMap k A a) * X ^ p ^ n

variable {k p}

theorem aeval_additivePolynomial {B : Type} [CommRing B] [Algebra A B] [Algebra k B]
    [IsScalarTower k A B] (Q : k[X]) (t : B) :
    aeval t (additivePolynomial k p A Q) = additivePolynomialEval k p Q t := by
  simp [additivePolynomial, additivePolynomialEval, Polynomial.sum, map_sum,
    ← IsScalarTower.algebraMap_apply]

theorem eval_additivePolynomial (Q : k[X]) (t : A) :
    (additivePolynomial k p A Q).eval t = additivePolynomialEval k p Q t := by
  rw [← coe_aeval_eq_eval, aeval_additivePolynomial]

theorem coeff_additivePolynomial_pow (hp : 1 < p) (Q : k[X]) (n : ℕ) :
    (additivePolynomial k p A Q).coeff (p ^ n) = algebraMap k A (Q.coeff n) := by
  rw [additivePolynomial, coeff_sum, Polynomial.sum]
  simp only [coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single n]
  · simp
  · intro j _ hj
    rw [ite_eq_right (fun h => hj (Nat.pow_right_injective hp h).symm), mul_zero]
  · intro hn
    simp [notMem_support_iff.mp hn]

theorem exists_coeff_ne_zero {Q : k[X]} (hQ : Q ≠ 0) : ∃ n, Q.coeff n ≠ 0 := by
  by_contra! h
  apply hQ
  ext n
  simpa using h n

theorem additivePolynomial_ne_zero [Nontrivial A] (hp : 1 < p) {Q : k[X]} (hQ : Q ≠ 0) :
    additivePolynomial k p A Q ≠ 0 := by
  obtain ⟨n, hn⟩ := exists_coeff_ne_zero hQ
  intro h
  have := coeff_additivePolynomial_pow (A := A) hp Q n
  rw [h, coeff_zero, eq_comm, map_eq_zero_iff _ (algebraMap k A).injective] at this
  exact hn this

theorem additivePolynomial_sub_C_ne_zero [Nontrivial A] (hp : 1 < p) {Q : k[X]}
    (hQ : Q ≠ 0) (c : A) : additivePolynomial k p A Q - C c ≠ 0 := by
  obtain ⟨n, hn⟩ := exists_coeff_ne_zero hQ
  intro h
  have := congrArg (fun P : A[X] => P.coeff (p ^ n)) h
  simp only [coeff_sub, coeff_additivePolynomial_pow hp, coeff_C, coeff_zero] at this
  rw [ite_eq_right (pow_ne_zero n (by omega)), sub_zero,
    map_eq_zero_iff _ (algebraMap k A).injective] at this
  exact hn this

theorem additivePolynomialEval_add_left (Q Q' : k[X]) (t : A) :
    additivePolynomialEval k p (Q + Q') t =
      additivePolynomialEval k p Q t + additivePolynomialEval k p Q' t := by
  simp only [additivePolynomialEval]
  rw [sum_add_index] <;> simp [add_mul]

theorem additivePolynomialEval_smul (c : k) (Q : k[X]) (t : A) :
    additivePolynomialEval k p (c • Q) t = algebraMap k A c * additivePolynomialEval k p Q t := by
  simp only [additivePolynomialEval]
  rw [sum_smul_index _ _ _ (fun _ => by simp)]
  simp [Polynomial.sum, Finset.mul_sum, mul_assoc]

theorem additivePolynomialEval_neg (Q : k[X]) (t : A) :
    additivePolynomialEval k p (-Q) t = -additivePolynomialEval k p Q t := by
  rw [← neg_one_smul k Q, additivePolynomialEval_smul]
  simp

theorem additivePolynomialEval_zero (t : A) : additivePolynomialEval k p (0 : k[X]) t = 0 := by
  simp [additivePolynomialEval]

theorem additivePolynomialEval_monomial (n : ℕ) (c : k) (t : A) :
    additivePolynomialEval k p (monomial n c) t = algebraMap k A c * t ^ p ^ n := by
  simp [additivePolynomialEval, sum_monomial_index]

theorem additivePolynomialEval_X_pow_mul (j : ℕ) (Q : k[X]) (t : A) :
    additivePolynomialEval k p (X ^ j * Q) t = additivePolynomialEval k p Q (t ^ p ^ j) := by
  induction Q using Polynomial.induction_on' with
  | add Q Q' hQ hQ' =>
    rw [mul_add, additivePolynomialEval_add_left, additivePolynomialEval_add_left, hQ, hQ']
  | monomial n c =>
    rw [X_pow_mul_monomial, additivePolynomialEval_monomial, additivePolynomialEval_monomial,
      ← pow_mul, ← pow_add, Nat.add_comm n j]

variable [Fact p.Prime] [CharP k p] [CharP A p]

omit [CharP k p] in
theorem additivePolynomialEval_add (Q : k[X]) (s t : A) :
    additivePolynomialEval k p Q (s + t) =
      additivePolynomialEval k p Q s + additivePolynomialEval k p Q t := by
  simp only [additivePolynomialEval, Polynomial.sum, add_pow_char_pow, mul_add,
    Finset.sum_add_distrib]

theorem additivePolynomialEval_map_frobenius (j : ℕ) (Q : k[X]) (t : A) :
    additivePolynomialEval k p (Q.map (iterateFrobenius k p j)) (t ^ p ^ j) =
      additivePolynomialEval k p Q t ^ p ^ j := by
  induction Q using Polynomial.induction_on' with
  | add Q Q' hQ hQ' =>
    rw [Polynomial.map_add, additivePolynomialEval_add_left, additivePolynomialEval_add_left, hQ,
      hQ', add_pow_char_pow]
  | monomial n c =>
    rw [Polynomial.map_monomial, additivePolynomialEval_monomial, additivePolynomialEval_monomial,
      iterateFrobenius_def, map_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm (p ^ j) (p ^ n)]

variable (p) in
def twistedProduct (F : k[X]) : k[X] →ₗ[k] k[X] :=
  Polynomial.lsum fun j => LinearMap.smulRight LinearMap.id (X ^ j * F.map (iterateFrobenius k p j))

theorem twistedProduct_monomial (F : k[X]) (j : ℕ) (c : k) :
    twistedProduct p F (monomial j c) = c • (X ^ j * F.map (iterateFrobenius k p j)) := by
  simp [twistedProduct, sum_monomial_index]

theorem additivePolynomialEval_twistedProduct (F U : k[X]) (t : A) :
    additivePolynomialEval k p (twistedProduct p F U) t =
      additivePolynomialEval k p U (additivePolynomialEval k p F t) := by
  induction U using Polynomial.induction_on' with
  | add U U' hU hU' =>
    rw [map_add, additivePolynomialEval_add_left, additivePolynomialEval_add_left, hU, hU']
  | monomial j c =>
    rw [twistedProduct_monomial, additivePolynomialEval_smul, additivePolynomialEval_X_pow_mul,
      additivePolynomialEval_map_frobenius, additivePolynomialEval_monomial]

omit [CharP A p] in
theorem natDegree_twistedProduct_le (F U : k[X]) :
    (twistedProduct p F U).natDegree ≤ U.natDegree + F.natDegree := by
  rw [twistedProduct, lsum_apply, Polynomial.sum]
  apply natDegree_sum_le_of_forall_le
  intro j hj
  simp only [LinearMap.smulRight_apply, LinearMap.id_apply]
  refine (natDegree_smul_le _ _).trans (natDegree_mul_le.trans ?_)
  rw [natDegree_X_pow]
  have h1 := le_natDegree_of_mem_supp j hj
  have h2 := natDegree_map_le (f := iterateFrobenius k p j) (p := F)
  omega

end Evaluation

section Ring

variable (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
  (Ω : Type) [Field Ω] [Algebra k Ω] [CharP Ω p]

def additivePolynomialMap (Q : k[X]) : AddMonoid.End Ω :=
  AddMonoidHom.mk' (additivePolynomialEval k p Q) (additivePolynomialEval_add Q)

variable {k p Ω}

omit [CharP k p] in
theorem additivePolynomialMap_apply (Q : k[X]) (t : Ω) :
    additivePolynomialMap k p Ω Q t = additivePolynomialEval k p Q t := rfl

theorem additivePolynomialMap_twistedProduct (F U : k[X]) :
    additivePolynomialMap k p Ω (twistedProduct p F U) =
      additivePolynomialMap k p Ω U * additivePolynomialMap k p Ω F :=
  DFunLike.ext _ _ fun t => additivePolynomialEval_twistedProduct F U t

omit [CharP k p] in
theorem additivePolynomialMap_one :
    additivePolynomialMap k p Ω (C 1) = 1 :=
  DFunLike.ext _ _ fun t => by
    rw [additivePolynomialMap_apply, ← monomial_zero_left, additivePolynomialEval_monomial]
    simp [AddMonoid.End.one_apply]

omit [CharP k p] in
theorem additivePolynomialMap_add (F U : k[X]) :
    additivePolynomialMap k p Ω (F + U) = additivePolynomialMap k p Ω F +
      additivePolynomialMap k p Ω U :=
  DFunLike.ext _ _ fun t => additivePolynomialEval_add_left F U t

omit [CharP k p] in
theorem additivePolynomialMap_zero : additivePolynomialMap k p Ω 0 = 0 :=
  DFunLike.ext _ _ fun t => additivePolynomialEval_zero (k := k) (p := p) t

omit [CharP k p] in
theorem additivePolynomialMap_neg (U : k[X]) :
    additivePolynomialMap k p Ω (-U) = -additivePolynomialMap k p Ω U :=
  DFunLike.ext _ _ fun t => additivePolynomialEval_neg U t

variable (k p Ω)

def additivePolynomialRing : Subring (AddMonoid.End Ω) where
  carrier := Set.range (additivePolynomialMap k p Ω)
  mul_mem' := by
    rintro _ _ ⟨U, rfl⟩ ⟨F, rfl⟩
    exact ⟨twistedProduct p F U, additivePolynomialMap_twistedProduct F U⟩
  one_mem' := ⟨C 1, additivePolynomialMap_one⟩
  add_mem' := by
    rintro _ _ ⟨U, rfl⟩ ⟨F, rfl⟩
    exact ⟨U + F, additivePolynomialMap_add U F⟩
  zero_mem' := ⟨0, additivePolynomialMap_zero⟩
  neg_mem' := by
    rintro _ ⟨U, rfl⟩
    exact ⟨-U, additivePolynomialMap_neg U⟩

variable {k p Ω}

theorem mem_additivePolynomialRing {f : AddMonoid.End Ω} :
    f ∈ additivePolynomialRing k p Ω ↔ ∃ Q : k[X], additivePolynomialMap k p Ω Q = f :=
  Iff.rfl

theorem additivePolynomialMap_mem (Q : k[X]) :
    additivePolynomialMap k p Ω Q ∈ additivePolynomialRing k p Ω :=
  mem_additivePolynomialRing.2 ⟨Q, rfl⟩

omit [CharP k p] in
theorem additivePolynomialMap_eq_zero_iff [Infinite Ω] {Q : k[X]} :
    additivePolynomialMap k p Ω Q = 0 ↔ Q = 0 := by
  constructor
  · intro h
    by_contra hQ
    have hP := additivePolynomial_ne_zero (A := Ω) (Fact.out : p.Prime).one_lt hQ
    apply hP
    apply eq_zero_of_infinite_isRoot
    have hu : {x | IsRoot (additivePolynomial k p Ω Q) x} = Set.univ :=
      Set.eq_univ_of_forall fun t => by
        rw [Set.mem_ofPred_eq, IsRoot, eval_additivePolynomial]
        exact DFunLike.congr_fun h t
    rw [hu]
    exact Set.infinite_univ
  · rintro rfl
    exact additivePolynomialMap_zero

omit [CharP k p] in
theorem finite_preimage_additivePolynomialMap {Q : k[X]} (hQ : Q ≠ 0) (y : Ω) :
    (additivePolynomialMap k p Ω Q ⁻¹' {y}).Finite := by
  rcases Set.eq_empty_or_nonempty (additivePolynomialMap k p Ω Q ⁻¹' {y}) with h | ⟨s, hs⟩
  · rw [h]
    exact Set.finite_empty
  · have hP := additivePolynomial_ne_zero (A := Ω) (Fact.out : p.Prime).one_lt hQ
    refine ((finite_setOfPred_isRoot hP).image (· + s)).subset fun t ht => ⟨t - s, ?_, by simp⟩
    rw [Set.mem_ofPred_eq, IsRoot, eval_additivePolynomial]
    have h := map_sub (additivePolynomialMap k p Ω Q) t s
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hs ht
    rw [ht, hs, sub_self] at h
    exact h

instance : Nontrivial (additivePolynomialRing k p Ω) :=
  ⟨⟨0, 1, fun h => zero_ne_one (α := Ω) (DFunLike.congr_fun (congrArg Subtype.val h) (1 : Ω))⟩⟩

instance [Infinite Ω] : NoZeroDivisors (additivePolynomialRing k p Ω) where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    rintro ⟨f, hf⟩ ⟨g, hg⟩ h
    obtain ⟨U, rfl⟩ := mem_additivePolynomialRing.1 hf
    obtain ⟨F, rfl⟩ := mem_additivePolynomialRing.1 hg
    by_cases hF : F = 0
    · right
      apply Subtype.ext
      exact additivePolynomialMap_eq_zero_iff.2 hF
    left
    apply Subtype.ext
    change additivePolynomialMap k p Ω U = 0
    rw [additivePolynomialMap_eq_zero_iff]
    by_contra hU
    have h1 : additivePolynomialMap k p Ω U * additivePolynomialMap k p Ω F = 0 :=
      congrArg Subtype.val h
    have hp := (Fact.out : p.Prime).one_lt
    have hfin := finite_setOfPred_isRoot (additivePolynomial_ne_zero (A := Ω) hp hU)
    have h2 : Set.range (additivePolynomialMap k p Ω F) ⊆
        {x | IsRoot (additivePolynomial k p Ω U) x} := by
      rintro _ ⟨t, rfl⟩
      rw [Set.mem_ofPred_eq, IsRoot, eval_additivePolynomial]
      exact DFunLike.congr_fun h1 t
    have h3 := (hfin.subset h2).preimage' fun y _ => finite_preimage_additivePolynomialMap hF y
    rw [Set.preimage_range] at h3
    exact Set.infinite_univ h3

theorem exists_additivePolynomial (f : additivePolynomialRing k p Ω) :
    ∃ Q : k[X], additivePolynomialMap k p Ω Q = f :=
  mem_additivePolynomialRing.1 f.2

theorem natDegree_le_of_mem_degreeLT {Q : k[X]} {m : ℕ} (h : Q ∈ degreeLT k (m + 1)) :
    Q.natDegree ≤ m := by
  rw [degreeLT_succ_eq_degreeLE, mem_degreeLE] at h
  exact natDegree_le_iff_degree_le.mpr h

theorem exists_mul_eq_mul [Infinite Ω] (r : additivePolynomialRing k p Ω)
    {s : additivePolynomialRing k p Ω} (hs : s ≠ 0) :
    ∃ u w : additivePolynomialRing k p Ω, u ≠ 0 ∧ u * r = w * s := by
  obtain ⟨_, hr⟩ := r
  obtain ⟨_, hs'⟩ := s
  obtain ⟨F, rfl⟩ := mem_additivePolynomialRing.1 hr
  obtain ⟨G, rfl⟩ := mem_additivePolynomialRing.1 hs'
  have hG : G ≠ 0 := by
    rintro rfl
    exact hs (Subtype.ext (additivePolynomialMap_eq_zero_iff.2 rfl))
  set n := F.natDegree
  set m := G.natDegree
  have (j : ℕ) : FiniteDimensional k (degreeLT k j) :=
    LinearEquiv.finiteDimensional (degreeLTEquiv k j).symm
  let Λ : (degreeLT k (m + 1) × degreeLT k (n + 1)) →ₗ[k] (Fin (n + m + 1) → k) :=
    LinearMap.pi fun i => (lcoeff k i).comp
      ((twistedProduct p F).comp ((degreeLT k (m + 1)).subtype.comp (LinearMap.fst k _ _)) -
        (twistedProduct p G).comp ((degreeLT k (n + 1)).subtype.comp (LinearMap.snd k _ _)))
  have hlt : finrank k (Fin (n + m + 1) → k) <
      finrank k (degreeLT k (m + 1) × degreeLT k (n + 1)) := by
    rw [Module.finrank_prod, (degreeLTEquiv k (m + 1)).finrank_eq,
      (degreeLTEquiv k (n + 1)).finrank_eq]
    simp only [Module.finrank_fin_fun]
    omega
  obtain ⟨⟨u, w⟩, hker, hne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt hlt)
  have hu := natDegree_le_of_mem_degreeLT u.2
  have hw := natDegree_le_of_mem_degreeLT w.2
  have hD : twistedProduct p F (u : k[X]) = twistedProduct p G (w : k[X]) := by
    rw [← sub_eq_zero]
    ext i
    rw [coeff_zero]
    by_cases hi : i < n + m + 1
    · have hk : Λ (u, w) = 0 := LinearMap.mem_ker.mp hker
      have := congrFun hk ⟨i, hi⟩
      simpa [Λ] using this
    · apply coeff_eq_zero_of_natDegree_lt
      have h1 := natDegree_twistedProduct_le (p := p) F (u : k[X])
      have h2 := natDegree_twistedProduct_le (p := p) G (w : k[X])
      have h3 := natDegree_sub_le (twistedProduct p F (u : k[X])) (twistedProduct p G (w : k[X]))
      omega
  have hu0 : (u : k[X]) ≠ 0 := by
    intro hu0
    rw [hu0, map_zero, eq_comm] at hD
    have hmul : additivePolynomialMap k p Ω (w : k[X]) * additivePolynomialMap k p Ω G = 0 := by
      rw [← additivePolynomialMap_twistedProduct, hD]
      exact additivePolynomialMap_eq_zero_iff.2 rfl
    have hw0 : (w : k[X]) = 0 := by
      have := mul_eq_zero.mp (show (⟨_, additivePolynomialMap_mem (w : k[X])⟩ *
        ⟨_, additivePolynomialMap_mem G⟩ : additivePolynomialRing k p Ω) = 0 from
          Subtype.ext hmul)
      rcases this with h | h
      · exact additivePolynomialMap_eq_zero_iff.1 (congrArg Subtype.val h)
      · exact absurd (additivePolynomialMap_eq_zero_iff.1 (congrArg Subtype.val h)) hG
    exact hne (Prod.ext (Subtype.ext hu0) (Subtype.ext hw0))
  refine ⟨⟨_, additivePolynomialMap_mem (u : k[X])⟩, ⟨_, additivePolynomialMap_mem (w : k[X])⟩,
    fun h => hu0 (additivePolynomialMap_eq_zero_iff.1 (congrArg Subtype.val h)), ?_⟩
  apply Subtype.ext
  change additivePolynomialMap k p Ω (u : k[X]) * additivePolynomialMap k p Ω F =
    additivePolynomialMap k p Ω (w : k[X]) * additivePolynomialMap k p Ω G
  rw [← additivePolynomialMap_twistedProduct, ← additivePolynomialMap_twistedProduct, hD]

instance [Infinite Ω] : OreLocalization.OreSet (nonZeroDivisors (additivePolynomialRing k p Ω)) :=
  Classical.choice (OreLocalization.nonempty_oreSet_iff_of_noZeroDivisors.2 fun r s => by
    obtain ⟨u, w, hu, h⟩ := exists_mul_eq_mul r (nonZeroDivisors.coe_ne_zero s)
    exact ⟨w, ⟨u, mem_nonZeroDivisors_of_ne_zero hu⟩, h⟩)

end Ring

end B0181
