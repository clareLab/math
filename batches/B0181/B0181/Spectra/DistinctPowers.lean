module

public import B0181.Spectra.Frobenius
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

open B0178

namespace B0181

variable {p m k : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

theorem exists_distinct_frobenius_powers [Finite K] (τ : Fin k → K ≃+* K) :
    ∃ n : Fin k → ℕ, Function.Injective n ∧ (∀ i, 0 < n i) ∧
      ∀ i, τ i = frobeniusEquiv K p ^ n i := by
  choose d hd using fun i => exists_pow_frobenius_eq (p := p) (τ i)
  have : Finite (K ≃+* K) := Finite.of_injective (fun f : K ≃+* K => (f : K → K))
    (fun _ _ h => RingEquiv.ext (congrFun h))
  let F := frobeniusEquiv K p
  obtain ⟨b, hb⟩ := (Set.finite_range d).bddAbove
  let t := orderOf F * (b + 1)
  have ht : b < t := Nat.lt_of_succ_le (Nat.le_mul_of_pos_left _ (orderOf_pos F))
  have hd' (i : Fin k) : d i < t := lt_of_le_of_lt (hb (Set.mem_range_self i)) ht
  let n (i : Fin k) := d i + t * (i.val + 1)
  have hm : StrictMono n := by
    intro i j hij
    have H := Nat.mul_le_mul_left t (show i.val + 1 + 1 ≤ j.val + 1 by omega)
    rw [Nat.mul_succ] at H
    have := hd' i
    unfold n
    omega
  have hn (i : Fin k) : 0 < n i := by
    have H := Nat.mul_pos (show 0 < t by omega) (Nat.succ_pos i.val)
    exact lt_of_lt_of_le H (Nat.le_add_left _ _)
  refine ⟨n, hm.injective, hn, ?_⟩
  intro i
  have he : τ i = F ^ d i := by
    ext x
    exact (hd i x).trans (frobeniusEquiv_pow_apply _ _).symm
  change τ i = F ^ (d i + t * (i.val + 1))
  rw [pow_add, pow_mul, show F ^ t = 1 by rw [show t = _ * _ from rfl, pow_mul,
    pow_orderOf_eq_one, one_pow], one_pow, mul_one, he]

theorem DifferencePolynomial.eval_hom {L : Type} [Field L] (φ : K →+* L)
    {σ : Fin k → K ≃+* K} {τ : Fin k → L ≃+* L} (h : ∀ i z, τ i (φ z) = φ (σ i z))
    (x : Fin m → K) (f : DifferencePolynomial m k) :
    f.eval τ (φ ∘ x) = φ (f.eval σ x) := by
  induction f <;> simp_all [eval]

theorem exists_algebraicClosure_solution (E : List (DifferencePolynomial m k))
    (h : p ∈ (DifferenceSystem.mk m k E []).spectrum) :
    ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : CharP L p) (n : Fin k → ℕ)
      (τ : Fin k → L ≃+* L) (x : Fin m → L),
      Function.Injective n ∧ (∀ j, 0 < n j) ∧ (∀ j z, τ j z = z ^ p ^ n j) ∧
        ∀ f ∈ E, f.eval τ x = 0 := by
  rw [DifferenceSystem.mem_spectrum_mk] at h
  obtain ⟨-, F, _, _, _, σ, x, he, -⟩ := h
  obtain ⟨n, hn, hn', hσ⟩ := exists_distinct_frobenius_powers (p := p) σ
  let L := AlgebraicClosure F
  let φ := algebraMap F L
  have : CharP L p := charP_of_injective_algebraMap φ.injective p
  have : PerfectField L := IsAlgClosed.perfectField _
  have : PerfectRing L p := PerfectField.toPerfectRing p
  let τ := fun i => frobeniusEquiv L p ^ n i
  have ht (i : Fin k) (z : L) : τ i z = z ^ p ^ n i := by
    unfold τ
    rw [RingAut.coe_pow]
    exact congrFun (pow_iterate p (n i)) z
  have hm (i : Fin k) (z : F) : τ i (φ z) = φ (σ i z) := by
    rw [ht, hσ, frobeniusEquiv_pow_apply, map_pow]
  refine ⟨L, inferInstance, inferInstance, inferInstance, n, τ, φ ∘ x, hn, hn', ht, ?_⟩
  intro f hf
  rw [f.eval_hom φ hm, he f hf, map_zero]

end B0181
