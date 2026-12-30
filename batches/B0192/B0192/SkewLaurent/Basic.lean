module

public import Mathlib.RingTheory.HahnSeries.Multiplication
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.Algebra.Group.Hom.End
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Data.Int.Interval

@[expose] public section

namespace B0192

universe u

noncomputable section

namespace SkewLaurentSeries

variable {S : Type*} [Semiring S] (σ : RingAut S)

def term (e : S) (n : ℤ) : AddMonoid.End S :=
  (AddMonoidHom.mulLeft e).comp ((σ ^ n : RingAut S) : S ≃+* S).toRingHom.toAddMonoidHom

theorem term_apply (e : S) (n : ℤ) (x : S) : term σ e n x = e * (σ ^ n) x :=
  rfl

theorem term_apply_one (e : S) (n : ℤ) : term σ e n 1 = e := by
  rw [term_apply, map_one, mul_one]

theorem term_mul_term (e e' : S) (a b : ℤ) :
    term σ e a * term σ e' b = term σ (e * (σ ^ a) e') (a + b) := by
  ext x
  change e * (σ ^ a) (e' * (σ ^ b) x) = e * (σ ^ a) e' * (σ ^ (a + b)) x
  rw [map_mul, zpow_add, mul_assoc]
  rfl

theorem term_add (e e' : S) (n : ℤ) : term σ (e + e') n = term σ e n + term σ e' n := by
  ext x
  change (e + e') * (σ ^ n) x = e * (σ ^ n) x + e' * (σ ^ n) x
  rw [add_mul]

theorem term_zero (n : ℤ) : term σ 0 n = 0 := by
  ext x
  change 0 * (σ ^ n) x = 0
  rw [zero_mul]

theorem term_one : term σ 1 0 = 1 := by
  ext x
  change 1 * (σ ^ (0 : ℤ)) x = x
  rw [one_mul, zpow_zero]
  rfl

theorem term_sum {ι : Type*} (s : Finset ι) (e : ι → S) (n : ℤ) :
    term σ (∑ i ∈ s, e i) n = ∑ i ∈ s, term σ (e i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, term_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, term_add, ih]

theorem term_injective (n : ℤ) : Function.Injective fun e : S => term σ e n := fun e e' h => by
  have h' := congrArg (fun f : AddMonoid.End S => f 1) h
  simpa only [term_apply_one] using h'

def carrier : Set (HahnSeries ℤ (AddMonoid.End S)) :=
  {x | ∀ n, ∃ e, x.coeff n = term σ e n}

theorem zero_mem_carrier : (0 : HahnSeries ℤ (AddMonoid.End S)) ∈ carrier σ := fun n =>
  ⟨0, by rw [HahnSeries.coeff_zero, term_zero]⟩

theorem one_mem_carrier : (1 : HahnSeries ℤ (AddMonoid.End S)) ∈ carrier σ := fun n => by
  rw [HahnSeries.coeff_one]
  split_ifs with h
  · exact ⟨1, by rw [h, term_one]⟩
  · exact ⟨0, by rw [term_zero]⟩

theorem add_mem_carrier {x y : HahnSeries ℤ (AddMonoid.End S)} (hx : x ∈ carrier σ)
    (hy : y ∈ carrier σ) : x + y ∈ carrier σ := fun n => by
  obtain ⟨e, he⟩ := hx n
  obtain ⟨e', he'⟩ := hy n
  exact ⟨e + e', by rw [HahnSeries.coeff_add, he, he', term_add]⟩

theorem mul_mem_carrier {x y : HahnSeries ℤ (AddMonoid.End S)} (hx : x ∈ carrier σ)
    (hy : y ∈ carrier σ) : x * y ∈ carrier σ := fun n => by
  choose e he using hx
  choose e' he' using hy
  refine ⟨∑ ij ∈ Finset.antidiagonal x.isPWO_support y.isPWO_support n,
    e ij.1 * (σ ^ ij.1) (e' ij.2), ?_⟩
  rw [HahnSeries.coeff_mul, term_sum]
  refine Finset.sum_congr rfl fun ij hij => ?_
  rw [he, he', term_mul_term, (Finset.mem_antidiagonal.1 hij).2.2]

def subsemiring : Subsemiring (HahnSeries ℤ (AddMonoid.End S)) where
  carrier := carrier σ
  zero_mem' := zero_mem_carrier σ
  one_mem' := one_mem_carrier σ
  add_mem' := add_mem_carrier σ
  mul_mem' := mul_mem_carrier σ

end SkewLaurentSeries

def SkewLaurentSeries (S : Type u) [Semiring S] (σ : RingAut S) : Type u :=
  SkewLaurentSeries.subsemiring σ

namespace SkewLaurentSeries

variable {S : Type*} [Semiring S] {σ : RingAut S}

instance : Semiring (SkewLaurentSeries S σ) :=
  inferInstanceAs (Semiring (subsemiring σ))

def toHahnSeries (f : SkewLaurentSeries S σ) : HahnSeries ℤ (AddMonoid.End S) :=
  (f : subsemiring σ).1

theorem toHahnSeries_mem (f : SkewLaurentSeries S σ) : f.toHahnSeries ∈ carrier σ :=
  (f : subsemiring σ).2

theorem toHahnSeries_injective :
    Function.Injective (toHahnSeries : SkewLaurentSeries S σ → HahnSeries ℤ (AddMonoid.End S)) :=
  fun _ _ h => Subtype.ext h

theorem toHahnSeries_add (f g : SkewLaurentSeries S σ) :
    (f + g).toHahnSeries = f.toHahnSeries + g.toHahnSeries :=
  rfl

theorem toHahnSeries_mul (f g : SkewLaurentSeries S σ) :
    (f * g).toHahnSeries = f.toHahnSeries * g.toHahnSeries :=
  rfl

theorem toHahnSeries_zero : (0 : SkewLaurentSeries S σ).toHahnSeries = 0 :=
  rfl

theorem toHahnSeries_one : (1 : SkewLaurentSeries S σ).toHahnSeries = 1 :=
  rfl

def coeff (f : SkewLaurentSeries S σ) (n : ℤ) : S :=
  f.toHahnSeries.coeff n 1

theorem coeff_toHahnSeries (f : SkewLaurentSeries S σ) (n : ℤ) :
    f.toHahnSeries.coeff n = term σ (f.coeff n) n := by
  obtain ⟨e, he⟩ := f.toHahnSeries_mem n
  rw [coeff, he, term_apply_one]

theorem ext {f g : SkewLaurentSeries S σ} (h : ∀ n, f.coeff n = g.coeff n) : f = g := by
  apply toHahnSeries_injective
  apply HahnSeries.coeff_injective
  funext n
  rw [coeff_toHahnSeries, coeff_toHahnSeries, h]

theorem coeff_add (f g : SkewLaurentSeries S σ) (n : ℤ) :
    (f + g).coeff n = f.coeff n + g.coeff n := by
  change (f.toHahnSeries + g.toHahnSeries).coeff n 1 = _
  rw [HahnSeries.coeff_add]
  rfl

theorem coeff_zero (n : ℤ) : (0 : SkewLaurentSeries S σ).coeff n = 0 := by
  change (0 : HahnSeries ℤ (AddMonoid.End S)).coeff n 1 = 0
  rw [HahnSeries.coeff_zero]
  rfl

theorem coeff_one (n : ℤ) : (1 : SkewLaurentSeries S σ).coeff n = if n = 0 then 1 else 0 := by
  change (1 : HahnSeries ℤ (AddMonoid.End S)).coeff n 1 = _
  rw [HahnSeries.coeff_one]
  split_ifs
  · rfl
  · rfl

theorem support_coeff_subset (f : SkewLaurentSeries S σ) :
    Function.support f.coeff ⊆ f.toHahnSeries.support := fun n hn h0 =>
  hn (by rw [coeff, h0]; rfl)

theorem bddBelow_support (f : SkewLaurentSeries S σ) : BddBelow (Function.support f.coeff) :=
  ⟨f.toHahnSeries.order, fun n hn => le_of_not_gt fun h => hn (by
    rw [coeff, HahnSeries.coeff_eq_zero_of_lt_order h]; rfl)⟩

theorem coeff_mul (f g : SkewLaurentSeries S σ) (n : ℤ) :
    (f * g).coeff n = ∑ ij ∈ Finset.antidiagonal f.toHahnSeries.isPWO_support
      g.toHahnSeries.isPWO_support n, f.coeff ij.1 * (σ ^ ij.1) (g.coeff ij.2) := by
  change (f.toHahnSeries * g.toHahnSeries).coeff n 1 = _
  rw [HahnSeries.coeff_mul]
  have h : ∀ ij ∈ Finset.antidiagonal f.toHahnSeries.isPWO_support
      g.toHahnSeries.isPWO_support n, f.toHahnSeries.coeff ij.1 * g.toHahnSeries.coeff ij.2 =
        term σ (f.coeff ij.1 * (σ ^ ij.1) (g.coeff ij.2)) n := fun ij hij => by
    rw [coeff_toHahnSeries, coeff_toHahnSeries, term_mul_term,
      (Finset.mem_antidiagonal.1 hij).2.2]
  rw [Finset.sum_congr rfl h, ← term_sum, term_apply_one]

theorem support_term_subset (c : ℤ → S) :
    Function.support (fun n => term σ (c n) n) ⊆ Function.support c := fun n hn h0 =>
  hn (show term σ (c n) n = 0 by rw [h0, term_zero])

def mk (c : ℤ → S) (hc : BddBelow (Function.support c)) : SkewLaurentSeries S σ :=
  ⟨HahnSeries.ofSuppBddBelow (fun n => term σ (c n) n) (BddBelow.mono (support_term_subset c) hc),
    fun n => ⟨c n, rfl⟩⟩

theorem coeff_mk (c : ℤ → S) (hc : BddBelow (Function.support c)) (n : ℤ) :
    (mk c hc : SkewLaurentSeries S σ).coeff n = c n :=
  term_apply_one σ (c n) n

end SkewLaurentSeries

end

end B0192
