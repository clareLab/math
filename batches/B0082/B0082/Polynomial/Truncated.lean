module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Data.Fintype.Card

@[expose] public section

namespace B0082

open scoped Polynomial

abbrev Truncated (R : Type*) [CommRing R] (m : ℕ) : Type _ :=
  R[X] ⧸ Ideal.span {(Polynomial.X : R[X]) ^ m}

namespace Truncated

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] {m : ℕ}

noncomputable def mk (R : Type*) [CommRing R] (m : ℕ) : R[X] →+* Truncated R m :=
  Ideal.Quotient.mk _

theorem mk_surjective : Function.Surjective (mk R m) :=
  Ideal.Quotient.mk_surjective

theorem mk_eq_mk_iff {p q : R[X]} : mk R m p = mk R m q ↔ ∀ k < m, p.coeff k = q.coeff k := by
  rw [mk, Ideal.Quotient.eq, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
  simp [sub_eq_zero]

noncomputable def coeff (k : ℕ) (r : Truncated R m) : R :=
  if k < m then (mk_surjective r).choose.coeff k else 0

theorem coeff_mk (k : ℕ) (p : R[X]) : coeff k (mk R m p) = if k < m then p.coeff k else 0 := by
  unfold coeff
  split_ifs with hk
  · exact mk_eq_mk_iff.1 (mk_surjective (mk R m p)).choose_spec k hk
  · rfl

theorem coeff_mk_of_lt {k : ℕ} (hk : k < m) (p : R[X]) : coeff k (mk R m p) = p.coeff k := by
  rw [coeff_mk, ite_eq_left hk]

theorem coeff_of_le {k : ℕ} (hk : m ≤ k) (r : Truncated R m) : coeff k r = 0 := by
  unfold coeff
  rw [ite_eq_right (by omega)]

theorem ext {r s : Truncated R m} (h : ∀ k < m, coeff k r = coeff k s) : r = s := by
  obtain ⟨p, rfl⟩ := mk_surjective r
  obtain ⟨q, rfl⟩ := mk_surjective s
  refine mk_eq_mk_iff.2 fun k hk => ?_
  rw [← coeff_mk_of_lt hk, ← coeff_mk_of_lt hk]
  exact h k hk

theorem coeff_add (k : ℕ) (r s : Truncated R m) : coeff k (r + s) = coeff k r + coeff k s := by
  obtain ⟨p, rfl⟩ := mk_surjective r
  obtain ⟨q, rfl⟩ := mk_surjective s
  rw [← map_add, coeff_mk, coeff_mk, coeff_mk]
  split_ifs <;> simp

theorem coeff_zero (k : ℕ) : coeff k (0 : Truncated R m) = 0 := by
  rw [← map_zero (mk R m), coeff_mk]
  split_ifs <;> simp

noncomputable def coeffHom (k : ℕ) : Truncated R m →+ R where
  toFun := coeff k
  map_zero' := coeff_zero k
  map_add' := coeff_add k

theorem coeff_sum {ι : Type*} (s : Finset ι) (k : ℕ) (f : ι → Truncated R m) :
    coeff k (∑ i ∈ s, f i) = ∑ i ∈ s, coeff k (f i) :=
  map_sum (coeffHom (R := R) (m := m) k) f s

theorem coeff_sub (k : ℕ) (r s : Truncated R m) : coeff k (r - s) = coeff k r - coeff k s :=
  map_sub (coeffHom (R := R) (m := m) k) r s

theorem coeff_mul {k : ℕ} (hk : k < m) (r s : Truncated R m) :
    coeff k (r * s) = ∑ x ∈ Finset.antidiagonal k, coeff x.1 r * coeff x.2 s := by
  obtain ⟨p, rfl⟩ := mk_surjective r
  obtain ⟨q, rfl⟩ := mk_surjective s
  rw [← map_mul, coeff_mk_of_lt hk, Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have := Finset.mem_antidiagonal.1 hx
  rw [coeff_mk_of_lt (by omega), coeff_mk_of_lt (by omega)]

theorem coeff_zero_mul (hm : 0 < m) (r s : Truncated R m) :
    coeff 0 (r * s) = coeff 0 r * coeff 0 s := by
  rw [coeff_mul hm]
  simp

theorem coeff_one_mul (hm : 1 < m) (r s : Truncated R m) :
    coeff 1 (r * s) = coeff 0 r * coeff 1 s + coeff 1 r * coeff 0 s := by
  simp only [coeff_mul hm, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton, zero_add]

theorem coeff_one (k : ℕ) : coeff k (1 : Truncated R m) = if k < m ∧ k = 0 then 1 else 0 := by
  rw [← map_one (mk R m), coeff_mk]
  by_cases hk : k < m
  · by_cases h0 : k = 0
    · subst h0
      simp [hk]
    · simp [hk, h0, Polynomial.coeff_one]
  · simp [hk]

noncomputable def const (a : R) : Truncated R m :=
  mk R m (Polynomial.C a)

noncomputable def var (R : Type*) [CommRing R] (m : ℕ) : Truncated R m :=
  mk R m Polynomial.X

theorem coeff_const_mul (k : ℕ) (a : R) (r : Truncated R m) :
    coeff k (const a * r) = a * coeff k r := by
  obtain ⟨p, rfl⟩ := mk_surjective r
  rw [const, ← map_mul, coeff_mk, coeff_mk, Polynomial.coeff_C_mul]
  split_ifs <;> simp

theorem coeff_const (k : ℕ) (a : R) :
    coeff k (const a : Truncated R m) = if k < m ∧ k = 0 then a else 0 := by
  have h := coeff_const_mul (m := m) k a 1
  rw [mul_one, coeff_one] at h
  rw [h]
  split_ifs <;> simp

theorem const_add (a b : R) : (const (a + b) : Truncated R m) = const a + const b := by
  simp [const]

theorem const_zero : (const 0 : Truncated R m) = 0 := by
  simp [const]

theorem const_one : (const 1 : Truncated R m) = 1 := by
  simp [const]

theorem coeff_var_mul (k : ℕ) (r : Truncated R m) :
    coeff (k + 1) (var R m * r) = if k + 1 < m then coeff k r else 0 := by
  obtain ⟨p, rfl⟩ := mk_surjective r
  rw [var, ← map_mul, coeff_mk, coeff_mk, Polynomial.coeff_X_mul]
  split_ifs <;> first | rfl | omega

theorem coeff_zero_var_mul (r : Truncated R m) : coeff 0 (var R m * r) = 0 := by
  obtain ⟨p, rfl⟩ := mk_surjective r
  rw [var, ← map_mul, coeff_mk]
  simp

noncomputable def map (f : R →+* S) : Truncated R m →+* Truncated S m :=
  Ideal.quotientMap _ (Polynomial.mapRingHom f) (by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
    simp)

theorem map_mk (f : R →+* S) (p : R[X]) : map f (mk R m p) = mk S m (p.map f) :=
  Ideal.quotientMap_mk

theorem coeff_map (f : R →+* S) (k : ℕ) (r : Truncated R m) :
    coeff k (map f r) = f (coeff k r) := by
  obtain ⟨p, rfl⟩ := mk_surjective r
  rw [map_mk, coeff_mk, coeff_mk, Polynomial.coeff_map]
  split_ifs <;> simp

theorem map_map (f : R →+* S) (g : S →+* T) (r : Truncated R m) :
    map g (map f r) = map (g.comp f) r :=
  ext fun k _ => by simp only [coeff_map, RingHom.comp_apply]

theorem map_id (r : Truncated R m) : map (RingHom.id R) r = r :=
  ext fun k _ => by simp only [coeff_map, RingHom.id_apply]

theorem map_const (f : R →+* S) (a : R) : map f (const a : Truncated R m) = const (f a) := by
  rw [const, map_mk, Polynomial.map_C, const]

theorem map_var (f : R →+* S) : map f (var R m) = var S m := by
  rw [var, map_mk, Polynomial.map_X, var]

instance [Finite R] : Finite (Truncated R m) :=
  Finite.of_injective (fun r (k : Fin m) => coeff k r) fun _ _ h =>
    ext fun k hk => congrFun h ⟨k, hk⟩

def coeffIdeal (I : Ideal R) : Ideal (Truncated R m) where
  carrier := {r | ∀ k, coeff k r ∈ I}
  add_mem' {r s} hr hs k := by
    rw [coeff_add]
    exact I.add_mem (hr k) (hs k)
  zero_mem' k := by
    rw [coeff_zero]
    exact I.zero_mem
  smul_mem' c r hr k := by
    rw [smul_eq_mul]
    by_cases hk : k < m
    · rw [coeff_mul hk]
      exact I.sum_mem fun x _ => I.mul_mem_left _ (hr x.2)
    · rw [coeff_of_le (by omega)]
      exact I.zero_mem

theorem mem_coeffIdeal {I : Ideal R} {r : Truncated R m} :
    r ∈ coeffIdeal I ↔ ∀ k, coeff k r ∈ I :=
  Iff.rfl

theorem const_mul_mem_coeffIdeal (a : R) (r : Truncated R m) :
    const a * r ∈ coeffIdeal (Ideal.span {a}) := mem_coeffIdeal.2 fun k => by
  rw [coeff_const_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self a)

theorem coeffIdeal_mono {I J : Ideal R} (h : I ≤ J) : coeffIdeal (m := m) I ≤ coeffIdeal J :=
  fun _ hr => mem_coeffIdeal.2 fun k => h (mem_coeffIdeal.1 hr k)

end Truncated

end B0082
