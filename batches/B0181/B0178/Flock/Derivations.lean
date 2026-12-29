module

public import B0178.Representation.RowSpace
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Separable

@[expose] public section

noncomputable section

namespace B0178

open Module Polynomial

section LinearAlgebra

variable {K α : Type} [Field K] [Fintype α]

theorem exists_bijective_restrictTo (V : Submodule K (α → K)) :
    ∃ B : Set α, Function.Bijective (restrictTo V B) := by
  classical
  obtain ⟨m, u, rfl⟩ := exists_rowSpace_eq V
  obtain ⟨J, hJ⟩ := Set.Finite.exists_maximal (s := {J : Set α | LinearIndepOn K u J})
    (Set.toFinite _) ⟨∅, linearIndepOn_empty K u⟩
  obtain ⟨hJi, hmax⟩ := hJ
  refine ⟨J, (bijective_restrictTo_rowSpace_iff u J).2 ⟨hJi, le_antisymm
    (Submodule.span_mono (Set.image_subset_range u J)) (Submodule.span_le.2 ?_)⟩⟩
  rintro _ ⟨e, rfl⟩
  by_cases he : e ∈ J
  · exact Submodule.subset_span ⟨e, he, rfl⟩
  · by_contra hn
    have hins : insert e J ⊆ J :=
      hmax ((linearIndepOn_insert he).2 ⟨hJi, hn⟩) (Set.subset_insert e J)
    exact he (hins (Set.mem_insert e J))

theorem finrank_eq_ncard_of_bijective {V : Submodule K (α → K)} {B : Set α}
    (h : Function.Bijective (restrictTo V B)) : finrank K V = B.ncard := by
  classical
  rw [(LinearEquiv.ofBijective _ h).finrank_eq, Module.finrank_fintype_fun_eq_card,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

end LinearAlgebra

variable {Ω : Type} [Field Ω] (k : Type) [Field k] [Algebra k Ω]

def IsDerivationOn (F : Set Ω) (D : Ω → Ω) : Prop :=
  (∀ c : k, D (algebraMap k Ω c) = 0) ∧ (∀ a ∈ F, ∀ b ∈ F, D (a + b) = D a + D b) ∧
    ∀ a ∈ F, ∀ b ∈ F, D (a * b) = a * D b + b * D a

def derivationValues {E : Type} (F : Set Ω) (u : E → Ω) : Submodule Ω (E → Ω) where
  carrier := {w | ∃ D, IsDerivationOn k F D ∧ w = fun e => D (u e)}
  add_mem' := by
    rintro _ _ ⟨D, hD, rfl⟩ ⟨D', hD', rfl⟩
    refine ⟨D + D', ⟨fun c => ?_, fun a ha b hb => ?_, fun a ha b hb => ?_⟩, rfl⟩
    · simp [hD.1 c, hD'.1 c]
    · simp only [Pi.add_apply, hD.2.1 a ha b hb, hD'.2.1 a ha b hb]
      ring
    · simp only [Pi.add_apply, hD.2.2 a ha b hb, hD'.2.2 a ha b hb]
      ring
  zero_mem' := ⟨0, ⟨fun _ => rfl, fun _ _ _ _ => by simp, fun _ _ _ _ => by simp⟩, rfl⟩
  smul_mem' := by
    rintro c _ ⟨D, hD, rfl⟩
    refine ⟨fun z => c * D z, ⟨fun d => ?_, fun a ha b hb => ?_, fun a ha b hb => ?_⟩, rfl⟩
    · simp [hD.1 d]
    · simp only [hD.2.1 a ha b hb]
      ring
    · simp only [hD.2.2 a ha b hb]
      ring

variable {k}

theorem mem_derivationValues {E : Type} {F : Set Ω} {u : E → Ω} {w : E → Ω} :
    w ∈ derivationValues k F u ↔ ∃ D, IsDerivationOn k F D ∧ w = fun e => D (u e) :=
  Iff.rfl

namespace IsDerivationOn

variable {D : Ω → Ω}

theorem mono {F G : Set Ω} (h : IsDerivationOn k F D) (hGF : G ⊆ F) :
    IsDerivationOn k G D :=
  ⟨h.1, fun a ha b hb => h.2.1 a (hGF ha) b (hGF hb),
    fun a ha b hb => h.2.2 a (hGF ha) b (hGF hb)⟩

theorem sum {F : Set Ω} {ι : Type} (s : Finset ι) {D : ι → Ω → Ω} (c : ι → Ω)
    (h : ∀ i ∈ s, IsDerivationOn k F (D i)) :
    IsDerivationOn k F (fun z => ∑ i ∈ s, c i * D i z) := by
  refine ⟨fun d => Finset.sum_eq_zero fun i hi => by rw [(h i hi).1 d, mul_zero],
    fun a ha b hb => ?_, fun a ha b hb => ?_⟩
  · show ∑ i ∈ s, c i * D i (a + b) = ∑ i ∈ s, c i * D i a + ∑ i ∈ s, c i * D i b
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(h i hi).2.1 a ha b hb]
    ring
  · show ∑ i ∈ s, c i * D i (a * b) =
      a * ∑ i ∈ s, c i * D i b + b * ∑ i ∈ s, c i * D i a
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(h i hi).2.2 a ha b hb]
    ring

variable {F : IntermediateField k Ω}

theorem map_algebraMap (h : IsDerivationOn k F D) (c : k) : D (algebraMap k Ω c) = 0 :=
  h.1 c

theorem map_add (h : IsDerivationOn k F D) {a b : Ω} (ha : a ∈ F) (hb : b ∈ F) :
    D (a + b) = D a + D b :=
  h.2.1 a ha b hb

theorem map_mul (h : IsDerivationOn k F D) {a b : Ω} (ha : a ∈ F) (hb : b ∈ F) :
    D (a * b) = a * D b + b * D a :=
  h.2.2 a ha b hb

theorem map_zero (h : IsDerivationOn k F D) : D 0 = 0 := by
  simpa using h.map_algebraMap 0

theorem map_one (h : IsDerivationOn k F D) : D 1 = 0 := by
  simpa using h.map_algebraMap 1

theorem map_pow_succ (h : IsDerivationOn k F D) {a : Ω} (ha : a ∈ F) (n : ℕ) :
    D (a ^ (n + 1)) = (n + 1) * a ^ n * D a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ a (n + 1), h.map_mul (pow_mem ha _) ha, ih]
    push_cast
    ring

theorem map_pow (h : IsDerivationOn k F D) {a : Ω} (ha : a ∈ F) (n : ℕ) :
    D (a ^ n) = n * a ^ (n - 1) * D a := by
  cases n with
  | zero => simp [h.map_one]
  | succ n =>
    rw [h.map_pow_succ ha n, Nat.add_sub_cancel]
    push_cast
    ring

theorem map_inv (h : IsDerivationOn k F D) {a : Ω} (ha : a ∈ F) :
    D a⁻¹ = -(a⁻¹) ^ 2 * D a := by
  by_cases ha0 : a = 0
  · subst ha0
    simp [h.map_zero]
  have h1 : a * D a⁻¹ + a⁻¹ * D a = 0 := by
    rw [← h.map_mul ha (inv_mem ha), mul_inv_cancel₀ ha0, h.map_one]
  calc D a⁻¹ = a⁻¹ * (a * D a⁻¹) := by rw [← mul_assoc, inv_mul_cancel₀ ha0, one_mul]
    _ = a⁻¹ * (-(a⁻¹ * D a)) := by rw [eq_neg_of_add_eq_zero_left h1]
    _ = -(a⁻¹) ^ 2 * D a := by ring

theorem eq_zero_of_mem_adjoin (h : IsDerivationOn k F D) {S : Set Ω}
    (hS : IntermediateField.adjoin k S ≤ F) (h0 : ∀ s ∈ S, D s = 0) {z : Ω}
    (hz : z ∈ IntermediateField.adjoin k S) : D z = 0 := by
  induction hz using IntermediateField.adjoin_induction with
  | mem x hx => exact h0 x hx
  | algebraMap x => exact h.map_algebraMap x
  | add x y hx hy ihx ihy => rw [h.map_add (hS hx) (hS hy), ihx, ihy, add_zero]
  | inv x hx ih => rw [h.map_inv (hS hx), ih, mul_zero]
  | mul x y hx hy ihx ihy => rw [h.map_mul (hS hx) (hS hy), ihx, ihy, mul_zero, mul_zero,
      add_zero]

theorem map_aeval_mvPolynomial (h : IsDerivationOn k F D) {ι : Type} [Fintype ι]
    {y : ι → Ω} (hy : ∀ i, y i ∈ F) (f : MvPolynomial ι k) :
    MvPolynomial.aeval y f ∈ F ∧ D (MvPolynomial.aeval y f) =
      ∑ i, MvPolynomial.aeval y (MvPolynomial.pderiv i f) * D (y i) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C c =>
    refine ⟨by simp, ?_⟩
    simp [h.map_algebraMap]
  | add f g hf hg =>
    refine ⟨by rw [_root_.map_add]; exact add_mem hf.1 hg.1, ?_⟩
    rw [_root_.map_add, h.map_add hf.1 hg.1, hf.2, hg.2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Derivation.map_add, _root_.map_add, add_mul]
  | mul_X f i hf =>
    obtain ⟨hf1, hf2⟩ := hf
    have hyi := hy i
    have hval : MvPolynomial.aeval y (f * MvPolynomial.X i) = MvPolynomial.aeval y f * y i := by
      rw [_root_.map_mul, MvPolynomial.aeval_X]
    refine ⟨by rw [hval]; exact mul_mem hf1 hyi, ?_⟩
    have hsum : ∑ j, MvPolynomial.aeval y f *
        MvPolynomial.aeval y (MvPolynomial.pderiv j (MvPolynomial.X i : MvPolynomial ι k)) *
          D (y j) = MvPolynomial.aeval y f * D (y i) := by
      rw [Finset.sum_eq_single i (fun j _ hji => by
        rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hji)]; simp) (by simp)]
      simp
    rw [hval, h.map_mul hf1 hyi, hf2, ← hsum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MvPolynomial.pderiv_mul, _root_.map_add, _root_.map_mul, _root_.map_mul,
      MvPolynomial.aeval_X]
    ring

theorem map_aeval_polynomial (h : IsDerivationOn k F D) {E : IntermediateField k Ω}
    (hE : E ≤ F) (h0 : ∀ c ∈ E, D c = 0) {z : Ω} (hz : z ∈ F) (f : E[X]) :
    aeval z f ∈ F ∧ D (aeval z f) = aeval z (derivative f) * D z := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    refine ⟨by rw [_root_.map_add]; exact add_mem hf.1 hg.1, ?_⟩
    rw [_root_.map_add, h.map_add hf.1 hg.1, hf.2, hg.2, derivative_add, _root_.map_add,
      add_mul]
  | monomial n c =>
    have hc : (c : Ω) ∈ F := hE c.2
    have hval : aeval z (monomial n c) = (c : Ω) * z ^ n := by
      rw [aeval_monomial]
      rfl
    refine ⟨by rw [hval]; exact mul_mem hc (pow_mem hz n), ?_⟩
    rw [hval, h.map_mul hc (pow_mem hz n), h.map_pow hz n, h0 c c.2, derivative_monomial,
      aeval_monomial]
    simp only [_root_.map_mul, map_natCast, IntermediateField.algebraMap_apply, mul_zero,
      add_zero]
    ring

theorem eq_zero_of_isSeparable (h : IsDerivationOn k F D) {E : IntermediateField k Ω}
    (hE : E ≤ F) (h0 : ∀ c ∈ E, D c = 0) {z : Ω} (hz : z ∈ F) (hsep : IsSeparable E z) :
    D z = 0 := by
  have key := (h.map_aeval_polynomial hE h0 hz (minpoly E z)).2
  rw [minpoly.aeval, h.map_zero] at key
  exact (mul_eq_zero.1 key.symm).resolve_left
    (Polynomial.Separable.aeval_derivative_ne_zero hsep (minpoly.aeval E z))

end IsDerivationOn

end B0178
